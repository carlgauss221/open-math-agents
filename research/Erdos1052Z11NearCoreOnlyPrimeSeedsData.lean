import Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
import Erdos1052Z11NearPrimeSeedsCheck

namespace OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (nearLastSmallMultipliersAtPower)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlySmallDivisors)
open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheck prime_seed_not_dvd_of_checked_candidate)
open private coprime_core_only_wheel from Erdos1052Z11NearCoreOnlyCompositeElevenSoundness

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def profiles : List (ℕ × ℕ) :=
  [(57541523965341613, 25364273089539473407),
   (57541523965341613, 40509232342592651263),
   (57541523968855453, 25364273089539473407),
   (57541523968855453, 40509232342592651263)]

private theorem profile_mem {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (b, c) ∈ profiles :=
  (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes, (b, c) ∈ profiles) b hb c hc

def primeSeedMultipliers (j : ℕ) : List ℕ :=
  ((profiles.flatMap fun (b, c) => nearLastSmallMultipliersAtPower b c j).filter fun m =>
    let q := m - 1
    decide (25364273089539473407 ≤ q ∧ q ≤ 10 ^ 45 - 36) &&
      decide (Nat.gcd q coreOnlySmallDivisors.prod = 1)).eraseDups

/-- A last small exterior whose successor uses only core factors cannot divide
either seed at a prime half-index in the window. -/
theorem near_core_only_last_small_not_dvd_prime_seed_of_row {b c j x t a : ℕ}
    (hRow : (primeSeedMultipliers j).all (fun m => nearPrimeSeedsCheck (m - 1)) = true)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hx : x.Prime) (hxLo : 25364273089539473407 ≤ x) (hxHi : x ≤ 10 ^ 45 - 36)
    (ht : t.Prime) (htLo : 191 ≤ t) (htHi : t ≤ 245817) (ha : a = 2 ∨ a = 11)
    (hMul : x + 1 ∈ nearLastSmallMultipliersAtPower b c j) : ¬ x ∣ a ^ (2 * t) + 1 := by
  have hWheel := coprime_core_only_wheel hx hxLo
  have hIn : x + 1 ∈ primeSeedMultipliers j := by
    apply List.mem_eraseDups.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨(b, c), profile_mem hb hc, hMul⟩, ?_⟩
    change (decide (25364273089539473407 ≤ x + 1 - 1 ∧ x + 1 - 1 ≤ 10 ^ 45 - 36) &&
      decide (Nat.gcd (x + 1 - 1) coreOnlySmallDivisors.prod = 1)) = true
    rw [Nat.add_sub_cancel]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hxLo, hxHi⟩, decide_eq_true hWheel⟩
  have hChecked := List.all_eq_true.mp hRow (x + 1) hIn
  change nearPrimeSeedsCheck (x + 1 - 1) = true at hChecked
  rw [Nat.add_sub_cancel] at hChecked
  exact prime_seed_not_dvd_of_checked_candidate hx (by omega) ht htLo htHi ha hChecked

/-- Join verified prefixes to a verified suffix without recomputing the checks. -/
theorem all_of_take_and_drop {l : List ℕ} {f : ℕ → Bool} {k : ℕ}
    (hTake : (l.take k).all f = true) (hDrop : (l.drop k).all f = true) : l.all f = true := by
  rw [← List.take_append_drop k l, List.all_append, hTake, hDrop]
  rfl

#print axioms near_core_only_last_small_not_dvd_prime_seed_of_row

end OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData
