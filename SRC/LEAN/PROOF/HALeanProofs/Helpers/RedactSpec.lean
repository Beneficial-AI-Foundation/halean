/-
  What `async_redact_data` and `partial_redact` do, as properties of
  `HALean.Helpers.Redact`:

  * anything that is not a list or a mapping comes back unchanged
    (`redact_none`, `redact_str`, `redact_other`);
  * a list is redacted element by element (`redact_list`), a mapping keeps its
    keys and their order (`redact_map_keys`);
  * with a set of keys, a listed key's value becomes `REDACTED` unless it is
    `None` or `""` (`redactValue_keys_listed`, `redactValue_keys_none`,
    `redactValue_keys_empty`), and a key outside the set never has its value
    replaced, only walked into when it is a mapping or a list
    (`redactValue_unlisted_scalar`);
  * redacting twice is redacting once, for a set of keys (`redact_idem`);
    with functions it is not in general (the functions need not be idempotent);
  * `partial_redact` shows `unmasked_prefix` and `unmasked_suffix` characters
    around `***` of a string that is long enough, and `REDACTED` otherwise
    (`partialRedactStr_short`, `partialRedactStr_long`, `partialRedact_nonstr`).
-/
import CODE.HALean.Helpers.Redact

namespace HALean.Helpers.Redact

/-! ## `async_redact_data` -/

theorem redact_none (t : ToRedact) : redact t .none = .none := by simp [redact]
theorem redact_str (t : ToRedact) (s : String) : redact t (.str s) = .str s := by simp [redact]
theorem redact_other (t : ToRedact) (r : String) : redact t (.other r) = .other r := by simp [redact]

theorem redactList_eq_map (t : ToRedact) (xs : List Data) : redactList t xs = xs.map (redact t) := by
  induction xs with
  | nil => simp [redactList]
  | cons x xs ih => simp [redactList, ih]

/-- A list is redacted element by element. -/
theorem redact_list (t : ToRedact) (xs : List Data) :
    redact t (.list xs) = .list (xs.map (redact t)) := by
  simp [redact, redactList_eq_map]

/-- A mapping keeps its keys, in order: only values change. -/
theorem redactMap_keys (t : ToRedact) (kvs : List (String × Data)) :
    (redactMap t kvs).map (·.1) = kvs.map (·.1) := by
  induction kvs with
  | nil => simp [redactMap]
  | cons p kvs ih => obtain ⟨k, v⟩ := p; simp [redactMap, ih]

theorem redact_map_keys (t : ToRedact) (kvs : List (String × Data)) :
    ∃ kvs', redact t (.map kvs) = .map kvs' ∧ kvs'.map (·.1) = kvs.map (·.1) :=
  ⟨redactMap t kvs, by simp [redact], redactMap_keys t kvs⟩

/-- What one loop iteration does, by the kind of value. -/
theorem redactValue_str (t : ToRedact) (k s : String) :
    redactValue t k (.str s) =
      if s = "" then .str "" else if t.contains k = true then t.apply k (.str s) else .str s := by
  by_cases h : s = ""
  · subst h; simp [redactValue]
  · simp [redactValue, h]

theorem redactValue_list (t : ToRedact) (k : String) (xs : List Data) :
    redactValue t k (.list xs) =
      if t.contains k = true then t.apply k (.list xs) else .list (redactList t xs) := rfl

theorem redactValue_map (t : ToRedact) (k : String) (kvs : List (String × Data)) :
    redactValue t k (.map kvs) =
      if t.contains k = true then t.apply k (.map kvs) else .map (redactMap t kvs) := rfl

theorem redactValue_other (t : ToRedact) (k r : String) :
    redactValue t k (.other r) = if t.contains k = true then t.apply k (.other r) else .other r := rfl

/-- A listed key's value is replaced, whatever it is (a mapping or list is not
walked into), unless it is `None` or the empty string. -/
theorem redactValue_keys_listed (ks : List String) (k : String) (v : Data) (hk : k ∈ ks)
    (hn : v ≠ .none) (he : v ≠ .str "") : redactValue (.keys ks) k v = .str REDACTED := by
  have hc : (ToRedact.keys ks).contains k = true := by simp [ToRedact.contains, hk]
  cases v with
  | none => exact absurd rfl hn
  | str s =>
    have : s ≠ "" := fun h => he (by rw [h])
    simp [redactValue_str, this, hc, ToRedact.apply]
  | list xs => simp [redactValue_list, hc, ToRedact.apply]
  | map kvs => simp [redactValue_map, hc, ToRedact.apply]
  | other r => simp [redactValue_other, hc, ToRedact.apply]

theorem redactValue_keys_none (t : ToRedact) (k : String) : redactValue t k .none = .none := by
  simp [redactValue]

theorem redactValue_keys_empty (t : ToRedact) (k : String) : redactValue t k (.str "") = .str "" := by
  simp [redactValue_str]

/-- A key outside the redaction set never has a scalar value changed. -/
theorem redactValue_unlisted_scalar (t : ToRedact) (k : String) (v : Data) (hk : t.contains k = false)
    (hm : ∀ kvs, v ≠ .map kvs) (hl : ∀ xs, v ≠ .list xs) : redactValue t k v = v := by
  cases v with
  | none => simp [redactValue]
  | str s => simp [redactValue_str, hk]
  | list xs => exact absurd rfl (hl xs)
  | map kvs => exact absurd rfl (hm kvs)
  | other r => simp [redactValue_other, hk]

/-- A listed key whose `to_redact` value is a function gets that function's result. -/
theorem redactValue_fns_listed (fs : List (String × (Data → Data))) (k : String) (f : Data → Data)
    (hf : fs.find? (·.1 == k) = some (k, f)) (v : Data) (hn : v ≠ .none) (he : v ≠ .str "") :
    redactValue (.fns fs) k v = f v := by
  have hc : (ToRedact.fns fs).contains k = true := by
    unfold ToRedact.contains
    simp only [List.any_eq_true]
    exact ⟨(k, f), List.mem_of_find?_eq_some hf, by simp⟩
  have ha : ∀ w, (ToRedact.fns fs).apply k w = f w := by
    intro w; simp [ToRedact.apply, hf]
  cases v with
  | none => exact absurd rfl hn
  | str s =>
    have : s ≠ "" := fun h => he (by rw [h])
    simp [redactValue_str, this, hc, ha]
  | list xs => simp [redactValue_list, hc, ha]
  | map kvs => simp [redactValue_map, hc, ha]
  | other r => simp [redactValue_other, hc, ha]

theorem keys_listed_REDACTED (ks : List String) (k : String) (hk : k ∈ ks) (v : Data)
    (hn : v ≠ .none) (he : v ≠ .str "") :
    redactValue (.keys ks) k (redactValue (.keys ks) k v) = redactValue (.keys ks) k v := by
  rw [redactValue_keys_listed ks k v hk hn he,
    redactValue_keys_listed ks k (.str REDACTED) hk (by simp) (by simp [REDACTED])]

-- Redacting twice is redacting once, for a set of keys.
mutual
theorem redact_idem (ks : List String) : ∀ d : Data,
    redact (.keys ks) (redact (.keys ks) d) = redact (.keys ks) d
  | .none => by simp [redact]
  | .str s => by simp [redact]
  | .other r => by simp [redact]
  | .list xs => by simp only [redact]; rw [redactList_idem ks xs]
  | .map kvs => by simp only [redact]; rw [redactMap_idem ks kvs]

theorem redactList_idem (ks : List String) : ∀ xs : List Data,
    redactList (.keys ks) (redactList (.keys ks) xs) = redactList (.keys ks) xs
  | [] => by simp [redactList]
  | x :: xs => by simp only [redactList]; rw [redact_idem ks x, redactList_idem ks xs]

theorem redactMap_idem (ks : List String) : ∀ kvs : List (String × Data),
    redactMap (.keys ks) (redactMap (.keys ks) kvs) = redactMap (.keys ks) kvs
  | [] => by simp [redactMap]
  | (k, v) :: rest => by
    simp only [redactMap]; rw [redactValue_idem ks k v, redactMap_idem ks rest]

theorem redactValue_idem (ks : List String) (k : String) : ∀ v : Data,
    redactValue (.keys ks) k (redactValue (.keys ks) k v) = redactValue (.keys ks) k v
  | .none => by simp [redactValue]
  | .str s => by
    by_cases h : s = ""
    · subst h; simp [redactValue_str]
    · by_cases hc : k ∈ ks
      · exact keys_listed_REDACTED ks k hc _ (by simp) (by simp [h])
      · have : (ToRedact.keys ks).contains k = false := by simpa [ToRedact.contains] using hc
        simp [redactValue_str, h, this]
  | .other r => by
    by_cases hc : k ∈ ks
    · exact keys_listed_REDACTED ks k hc _ (by simp) (by simp)
    · have : (ToRedact.keys ks).contains k = false := by simpa [ToRedact.contains] using hc
      simp [redactValue_other, this]
  | .list xs => by
    by_cases hc : k ∈ ks
    · exact keys_listed_REDACTED ks k hc _ (by simp) (by simp)
    · have : (ToRedact.keys ks).contains k = false := by simpa [ToRedact.contains] using hc
      simp only [redactValue_list, this, Bool.false_eq_true, ite_false]
      rw [redactList_idem ks xs]
  | .map kvs => by
    by_cases hc : k ∈ ks
    · exact keys_listed_REDACTED ks k hc _ (by simp) (by simp)
    · have : (ToRedact.keys ks).contains k = false := by simpa [ToRedact.contains] using hc
      simp only [redactValue_map, this, Bool.false_eq_true, ite_false]
      rw [redactMap_idem ks kvs]
end

/-! ## `partial_redact` -/

theorem partialRedact_nonstr (x : Data) (pre suf : Int) (h : ∀ s, x ≠ .str s) :
    partialRedact x pre suf = REDACTED := by
  cases x <;> simp_all [partialRedact]

/-- A string shorter than twice the unmasked length is fully redacted. -/
theorem partialRedactStr_short (x : String) (pre suf : Int) (h : (x.toList.length : Int) < (pre + suf) * 2) :
    partialRedactStr x pre suf = REDACTED := by
  simp [partialRedactStr, h]

/-- Nothing to show: `REDACTED`, even for a long string. -/
theorem partialRedactStr_zero (x : String) : partialRedactStr x 0 0 = REDACTED := by
  simp [partialRedactStr]

/-- A long enough string keeps its first `pre` and last `suf` characters (for
non-negative lengths) around `***`. -/
theorem partialRedactStr_long (x : String) (pre suf : Nat) (h : (pre + suf) * 2 ≤ x.toList.length)
    (hp : pre ≠ 0 ∨ suf ≠ 0) :
    partialRedactStr x pre suf =
      String.ofList (x.toList.take pre) ++ "***" ++ String.ofList (x.toList.drop (x.toList.length - suf)) := by
  have h1 : ¬ ((x.toList.length : Int) < ((pre : Int) + (suf : Int)) * 2) := by omega
  have h2 : ¬ ((pre : Int) = 0 ∧ (suf : Int) = 0) := by omega
  unfold partialRedactStr
  simp only [h1, ite_false, beq_iff_eq, Bool.and_eq_true, h2]
  by_cases hs : suf = 0
  · subst hs; simp [pyTake]
  · have : ((suf : Int) != 0) = true := by simpa using hs
    simp [this, pyDrop, pyTake, hs]

end HALean.Helpers.Redact
