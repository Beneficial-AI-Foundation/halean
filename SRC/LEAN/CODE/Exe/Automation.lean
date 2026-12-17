import CODE.HALean.Automation
open HALean HALean.Automation
open Lean (Json)

/-- The version `--version` prints: `version` in `SRC/LEAN/lakefile.toml` (keep them equal). -/
def VERSION : String := "0.1.0-poc.7"

/-- One output line: `Json.compress`, except that a number whose fractional part is zero keeps
it (`43.0`, not `43`). Lean's printer drops it. The engine's numbers with a positive exponent
are floats: those it computes (`Value.toJson`, `floatToJson`) and those it passes on from its
input (a YAML `60.0`, an event's `5.0`). Home Assistant sends both as floats. -/
partial def render (acc : String) : Json → String
  | .num n =>
    let s := toString n
    acc ++ (if n.exponent > 0 && !s.any (fun c => c == '.' || c == 'e') then s ++ ".0" else s)
  | .arr xs =>
    let (acc, _) := xs.foldl (init := (acc ++ "[", true)) fun (acc, first) x =>
      (render (if first then acc else acc ++ ",") x, false)
    acc ++ "]"
  | .obj kvs =>
    let (acc, _) := kvs.foldl (init := (acc ++ "{", true)) fun (acc, first) k x =>
      (render (Json.renderString k (if first then acc else acc ++ ",") ++ ":") x, false)
    acc ++ "}"
  | j => acc ++ j.compress

/-- The reply to an empty line: every input line gets exactly one reply line. -/
def emptyLineError : Json :=
  Json.mkObj [("type", "error"), ("message", "empty input line: each line must be one JSON input")]

/-- `processLine` answers a line that is not JSON with the parser's message alone
(`offset 0: expected: null`): say what is wrong, and show the start of the line. -/
def explainNotJson (line : String) (out : Json) : Json :=
  match out.getObjValAs? String "type", Json.parse line with
  | .ok "error", .error err =>
    let shown := if line.length > 60 then (line.take 60).toString ++ "..." else line
    Json.mkObj [("type", "error"), ("message", s!"input line is not valid JSON ({err}): {shown}")]
  | _, _ => out

/-- JSON-lines service: reads inputs on stdin, writes one reply per input line on
stdout. All I/O lives here; everything it calls is pure. -/
partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (e : Engine) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return  -- EOF
  let line := line.trim
  let (e', out) := if line.isEmpty then (e, emptyLineError) else
    let (e', out) := processLine e line
    (e', explainNotJson line out)
  stdout.putStrLn (render "" out)
  stdout.flush
  loop stdin stdout e'

def usage : String :=
  "usage: halean-automation [--help | --version]\n" ++
  "The HALean automation engine (Home Assistant automations, translated to Lean).\n" ++
  "Reads one JSON input per line on standard input and writes one JSON reply per line on\n" ++
  "standard output. It is normally started by bridge/bridge.py (see README.txt)."

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => loop (← IO.getStdin) (← IO.getStdout) default; return 0
  | ["--version"] | ["-V"] => IO.println s!"halean-automation {VERSION}"; return 0
  | ["--help"] | ["-h"] => IO.println usage; return 0
  | _ => IO.eprintln s!"halean-automation: unknown arguments {args}\n{usage}"; return 2
