import Erdos1052Z11NearThirdData
import Erdos1052Z11NearMinimumCandidateData
import Erdos1052Z11NearSecondCandidates
import Erdos1052Z11PureSuccessorTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearThirdChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdData (closeThirdLimit)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open private B from Erdos1052Z11Without240283
open private seed_414_78_eq from Erdos1052Z11NearFourBounds

set_option maxRecDepth 25000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512

private def tailDenominator (L : ℕ) : ℕ := (L + 1) * (5 * 11 ^ 27)

private def tailNumerator (L : ℕ) : ℕ := 216 * (5 * 11 ^ 27) + 44 * (L + 1)

private theorem tail_delta_eq (L : ℕ) :
    tailDelta L 27 = (tailNumerator L : ℚ) / tailDenominator L := by
  unfold tailDelta tailNumerator tailDenominator
  push_cast
  field_simp
  ring

private def integerCap (R : ℕ × ℕ) (L : ℕ) : Prop :=
  ((2 ^ 414 + 1) * (11 ^ 78 + 1)) * R.1 * (L + 1) ^ 17 * tailDenominator L <
    2 * (2 ^ 414 * 11 ^ 78) * R.2 * (L - 1) ^ 17 * (tailDenominator L - tailNumerator L)

private instance (R : ℕ × ℕ) (L : ℕ) : Decidable (integerCap R L) := by
  unfold integerCap
  infer_instance

private def thirdChecked (b c p q : ℕ) : Prop :=
  let L := closeThirdLimit b c p q
  let R := extendProducts (extendProducts (nearProducts b c) p) q
  3 ≤ L ∧ L ≤ 302 * 10 ^ 22 ∧ 0 < R.2 ∧
    tailNumerator L < tailDenominator L ∧ integerCap R L

private instance (b c p q : ℕ) : Decidable (thirdChecked b c p q) := by
  unfold thirdChecked
  infer_instance

private theorem cap_of_integer {R : ℕ × ℕ} {L : ℕ} (hL : 3 ≤ L) (hR : 0 < R.2)
    (hTail : tailNumerator L < tailDenominator L) (hCap : integerCap R L) :
    tailDelta L 27 < 1 ∧
      seedRatio 414 78 * ((R.1 : ℚ) / R.2) * (B L ^ 17 * (1 / (1 - tailDelta L 27))) < 2 := by
  have hDen : (0 : ℚ) < tailDenominator L := by unfold tailDenominator; positivity
  have hDenSub : (0 : ℚ) < ((tailDenominator L - tailNumerator L : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt hTail
  have hWeightDen : (0 : ℚ) < ((L - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < L - 1 by omega)
  have hHalf : 1 - (tailNumerator L : ℚ) / tailDenominator L =
      ((tailDenominator L : ℚ) - tailNumerator L) / tailDenominator L := by
    rw [sub_div, div_self hDen.ne']
  have hTailEq : 1 / (1 - tailDelta L 27) =
      (tailDenominator L : ℚ) / ((tailDenominator L - tailNumerator L : ℕ) : ℚ) := by
    rw [tail_delta_eq, hHalf, one_div_div, Nat.cast_sub hTail.le]
  have hWeightEq : B L = ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ) := by
    simp only [B, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 1 ≤ L by omega)]
  constructor
  · rw [tail_delta_eq, div_lt_one hDen]
    exact_mod_cast hTail
  rw [seed_414_78_eq, hWeightEq, div_pow, hTailEq, div_mul_div_comm,
    div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by positivity)]
  have hCross :
      (((2 ^ 414 + 1) * (11 ^ 78 + 1) * R.1 * (L + 1) ^ 17 * tailDenominator L : ℕ) : ℚ) <
        ((2 * (2 ^ 414 * 11 ^ 78) * R.2 * (L - 1) ^ 17 *
          (tailDenominator L - tailNumerator L) : ℕ) : ℚ) := by
    exact_mod_cast hCap
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hCross

private theorem checked_first_near (i : Fin (nearMinimumCandidateList 57541523965341613 25364273089539473407).length) :
    let p := (nearMinimumCandidateList 57541523965341613 25364273089539473407).get i
    ∀ q ∈ nearSecondCandidates 57541523965341613 25364273089539473407 p, thirdChecked 57541523965341613 25364273089539473407 p q := by
  fin_cases i <;> decide +kernel

private theorem checked_first_farther (i : Fin (nearMinimumCandidateList 57541523965341613 40509232342592651263).length) :
    let p := (nearMinimumCandidateList 57541523965341613 40509232342592651263).get i
    ∀ q ∈ nearSecondCandidates 57541523965341613 40509232342592651263 p, thirdChecked 57541523965341613 40509232342592651263 p q := by
  fin_cases i <;> decide +kernel

private theorem checked_second_near (i : Fin (nearMinimumCandidateList 57541523968855453 25364273089539473407).length) :
    let p := (nearMinimumCandidateList 57541523968855453 25364273089539473407).get i
    ∀ q ∈ nearSecondCandidates 57541523968855453 25364273089539473407 p, thirdChecked 57541523968855453 25364273089539473407 p q := by
  fin_cases i <;> decide +kernel

private theorem checked_second_farther (i : Fin (nearMinimumCandidateList 57541523968855453 40509232342592651263).length) :
    let p := (nearMinimumCandidateList 57541523968855453 40509232342592651263).get i
    ∀ q ∈ nearSecondCandidates 57541523968855453 40509232342592651263 p, thirdChecked 57541523968855453 40509232342592651263 p q := by
  fin_cases i <;> decide +kernel

private theorem checked_pair {b c p q : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpList : p ∈ nearMinimumCandidates b c) (hqList : q ∈ nearSecondCandidates b c p) :
    thirdChecked b c p q := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hpList)
  rw [← hi] at hqList ⊢
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact checked_first_near i q hqList
  · exact checked_first_farther i q hqList
  · exact checked_second_near i q hqList
  · exact checked_second_farther i q hqList

/-- The integer checks certify the cutoff range and strict abundance bound
for the third minimum of each candidate pair. -/
theorem near_third_checks {b c p q : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpList : p ∈ nearMinimumCandidates b c) (hqList : q ∈ nearSecondCandidates b c p) :
    let L := closeThirdLimit b c p q
    let R := extendProducts (extendProducts (nearProducts b c) p) q
    3 ≤ L ∧ L ≤ 302 * 10 ^ 22 ∧ tailDelta L 27 < 1 ∧
      seedRatio 414 78 * ((R.1 : ℚ) / R.2) * (B L ^ 17 * (1 / (1 - tailDelta L 27))) < 2 := by
  obtain ⟨hL,hHi,hR,hTail,hCap⟩ := checked_pair hb hc hpList hqList
  exact ⟨hL,hHi,cap_of_integer hL hR hTail hCap⟩

end OMA.Erdos1052Z11NearThirdChecks
