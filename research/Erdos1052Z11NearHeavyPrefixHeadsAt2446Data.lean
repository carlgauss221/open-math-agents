import Erdos1052Z11NearHeavyPrefixHeadsAt2446Data0
import Erdos1052Z11NearHeavyPrefixHeadsAt2446Data1
import Erdos1052Z11NearHeavyPrefixHeadsAt2446Data2
import Erdos1052Z11NearHeavyPrefixHeadsAt2446Data3
import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

private def nearHighHeadProfile (b c : ℕ) : Array ℕ × List (ℕ × List (ℕ × ℕ × List ℕ)) :=
  if b = 57541523965341613 ∧ c = 25364273089539473407 then
    (nearHighHeadValues0, nearHighHeadEntries0)
  else if b = 57541523965341613 ∧ c = 40509232342592651263 then
    (nearHighHeadValues1, nearHighHeadEntries1)
  else if b = 57541523968855453 ∧ c = 25364273089539473407 then
    (nearHighHeadValues2, nearHighHeadEntries2)
  else if b = 57541523968855453 ∧ c = 40509232342592651263 then
    (nearHighHeadValues3, nearHighHeadEntries3)
  else (#[], [])

/-- First primes with a nonempty list of high-weight heads. -/
def nearHighHeadKeys (b c : ℕ) : List ℕ :=
  (nearHighHeadProfile b c).2.map Prod.fst

/-- The high-weight heads for the fixed first prime, in lexicographic order. -/
def nearHighHeadRows (b c p : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let profile := nearHighHeadProfile b c
  profile.2.flatMap fun group =>
    if group.1 = p then
      group.2.flatMap fun row =>
        row.2.2.map fun s => (p, profile.1[row.1]!, profile.1[row.2.1]!, profile.1[s]!)
    else []

theorem near_high_head_key_mem {b c p : ℕ} {row : ℕ × ℕ × ℕ × ℕ}
    (h : row ∈ nearHighHeadRows b c p) : p ∈ nearHighHeadKeys b c := by
  unfold nearHighHeadRows at h
  obtain ⟨group, hGroup, hRow⟩ := List.mem_flatMap.mp h
  split at hRow
  · rename_i hKey
    exact List.mem_map.mpr ⟨group, hGroup, hKey⟩
  · exact (List.not_mem_nil hRow).elim

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
