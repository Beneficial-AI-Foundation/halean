/-
  Wire protocol between the I/O shell and the engine: JSON lines.
  One input object per line in; one `{"type":"batch","cmds":[...]}` line out.
  See `protocol/schema.json` for the authoritative description.
-/
import CODE.HALean.Automation.Engine
open Lean

namespace HALean.Automation

def getNat (j : Json) (k : String) : Except String Nat :=
  match field? j k with
  | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then pure n.mantissa.toNat
                     else pure (n.toFloat.floor.toUInt64.toNat)
  | _ => throw s!"missing or invalid '{k}'"

def getInt (j : Json) (k : String) (d : Int) : Int :=
  match field? j k with
  | some (.num n) => if n.exponent == 0 then n.mantissa else n.toFloat.round.toInt64.toInt
  | _ => d

def decodeInstant (j : Json) : Except String Instant := do
  return { utc := ← getNat j "now", tzOffsetSec := getInt j "tz" 0 }

def optInt (j : Json) (k : String) : Option Int :=
  match field? j k with
  | some (.num n) => if n.exponent == 0 then some n.mantissa else none
  | _ => none

def decodeEntityState (j : Json) : Except String EntityState := do
  let some eid := str? j "entity_id" | throw "state without entity_id"
  let some st := str? j "state" | throw "state without state"
  return { entityId := eid, state := st,
           attributes := (field? j "attributes").getD (Json.mkObj []),
           lastChanged := (getNat j "last_changed").toOption.getD 0,
           lastChangedUs := optInt j "last_changed_us",
           lastUpdatedUs := optInt j "last_updated_us" }

def decodeOptState (j : Json) (k : String) : Except String (Option EntityState) :=
  match field? j k with
  | none | some .null => pure none
  | some v => some <$> decodeEntityState v

def decodeErrKind : Option String → ErrKind
  | some "invalid" => .invalid
  | some "ha_error" => .haError
  | _ => .other

/-- A `[name, value]` pair of strings. -/
def decodePair (k : String) (p : Json) : Except String (String × String) :=
  match p with
  | .arr xs => match xs.toList with
    | [.str a, .str b] => pure (a, b)
    | _ => throw s!"webhook '{k}' must be a list of [name, value] string pairs"
  | _ => throw s!"webhook '{k}' must be a list of [name, value] string pairs"

/-- A list of `[name, value]` pairs (missing: none). -/
def decodePairs (j : Json) (k : String) : Except String (List (String × String)) :=
  (ensureList ((field? j k).getD (.arr #[]))).mapM (decodePair k)

/-- Decode an input. `init` also returns the automations that were rejected. -/
def decodeInput (j : Json) : Except String (Input × List (String × String)) := do
  let some ty := str? j "type" | throw "message without type"
  let now ← decodeInstant j
  match ty with
  | "init" =>
    let raw := ensureList ((field? j "automations").getD .null)
    let mut ok := []
    let mut bad := []
    let sts ← (ensureList ((field? j "states").getD .null)).mapM decodeEntityState
    let eids := automationEntityIds raw (sts.map (·.entityId))
    for (a, i) in raw.zipIdx do
      match decodeAutomation a i (eids.getD i none) with
      | .ok x => ok := ok ++ [x]
      | .error why => bad := bad ++ [((str? a "id").getD "?", why)]
    -- `hass.config` latitude / longitude / elevation, for the sun trigger
    let loc : Option Sun.Observer := match field? j "location" with
      | some l => do
        let lat ← (field? l "latitude").bind pyNumber?
        let lon ← (field? l "longitude").bind pyNumber?
        let el := ((field? l "elevation").bind pyNumber?).getD 0
        pure { latitude := lat, longitude := lon, elevation := el }
      | none => none
    return (.init ok sts now loc, bad)
  | "state_changed" =>
    let some eid := str? j "entity_id" | throw "state_changed without entity_id"
    return (.stateChanged eid (← decodeOptState j "old_state") (← decodeOptState j "new_state") now, [])
  | "event" =>
    let some et := str? j "event_type" | throw "event without event_type"
    return (.event et ((field? j "data").getD (Json.mkObj [])) now, [])
  | "tick" => return (.tick now, [])
  | "mqtt" =>
    let some topic := str? j "topic" | throw "mqtt without topic"
    let retain := match field? j "retain" with | some (.bool b) => b | _ => false
    let qos := (getNat j "qos").toOption.getD 0
    return (.mqtt topic ((str? j "payload").getD "") qos retain now, [])
  | "webhook" =>
    let some wid := str? j "webhook_id" | throw "webhook without webhook_id"
    let post ← decodePairs j "data"
    let query ← decodePairs j "query"
    let isLocal := match field? j "local" with | some (.bool b) => b | _ => true
    let method := (str? j "method").getD "POST"
    let contentType := str? j "content_type"
    let text := (str? j "body").getD ""
    let req : WebhookRequest := { webhookId := wid, method, contentType, text, post, query, isLocal }
    return (.webhook req now, [])
  | "service_result" =>
    let ok := match field? j "ok" with | some (.bool b) => b | _ => false
    return (.serviceResult (← getNat j "call_id") ok (decodeErrKind (str? j "error_kind"))
      ((str? j "message").getD "") now ((field? j "response").getD .null), [])
  | t => throw s!"unknown message type {t}"

def Cmd.toJson : Cmd → Json
  | .callService cid rid d s data tgt rr => Json.mkObj
      [("type", "call_service"), ("call_id", cid), ("run_id", rid), ("domain", d),
       ("service", s), ("data", data), ("target", tgt), ("return_response", rr)]
  | .fireEvent t data => Json.mkObj [("type", "fire_event"), ("event_type", t), ("data", data)]
  | .automationTriggered id name src => Json.mkObj
      [("type", "automation_triggered"), ("id", id), ("name", name), ("source", src)]
  | .log lvl msg => Json.mkObj [("type", "log"), ("level", lvl), ("message", msg)]
  | .setState eid st attrs => Json.mkObj
      [("type", "set_state"), ("entity_id", eid), ("state", st), ("attributes", attrs)]
  | .callDone id ok resp kind msg => Json.mkObj <|
      ([("type", Json.str "call_done"), ("call_id", (id : Json)), ("ok", (ok : Json))] : List (String × Json)) ++
      (if ok then [("response", resp)] else [("error_kind", Json.str kind), ("message", Json.str msg)])

/-- Process one input line. -/
def processLine (e : Engine) (line : String) : Engine × Json :=
  match Json.parse line >>= decodeInput with
  | .error err => (e, Json.mkObj [("type", "error"), ("message", err)])
  | .ok (i, rejected) =>
    let (e', cmds) := e.step i
    let rej := rejected.map fun (id, why) =>
      Json.mkObj [("type", "unsupported"), ("id", id), ("reason", why)]
    (e', Json.mkObj [("type", "batch"),
      ("cmds", Json.arr (rej ++ cmds.map Cmd.toJson).toArray)])

end HALean.Automation
