import Erdos1052Z11SuccessorDivides
import Erdos1052Z11SeedGcdCancellation
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PrefixSuccessorCompatibility

open scoped BigOperators
open OMA.Erdos1052Z11SuccessorDivides (successor_dvd_pow_mul_prefix_of_size)
open OMA.Erdos1052Z11SeedGcdCancellation (div_gcd_dvd_of_dvd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private weight_le_of_size from Erdos1052Z11SuccessorDivides
open private supported_eleven from Erdos1052Z11UniqueSource862117

private theorem not_dvd_div_gcd_of_power_dvd {n K q : ℕ} (hn : n ≠ 0) (hq : q ≠ 1)
    (hPower : q ^ padicValNat q n ∣ K) : ¬ q ∣ n / n.gcd K := by
  intro hDiv
  have hGcd : q ^ padicValNat q n ∣ n.gcd K := Nat.dvd_gcd pow_padicValNat_dvd hPower
  have hExcess : q ^ (padicValNat q n + 1) ∣ n := calc
    _ = q ^ padicValNat q n * q := pow_succ _ _
    _ ∣ n.gcd K * (n / n.gcd K) := mul_dvd_mul hGcd hDiv
    _ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n K)
  have hImpossible := (padicValNat_dvd_iff_le_of_ne_one hq hn).mp hExcess
  omega

/-- After removing the powers of 2 and 11 by a bounded gcd, the remaining
part of the successor divides the prefix product and shares no factor with
any successor in the prefix. -/
theorem successor_quotient_compatible_with_prefix {P D : Finset ℕ} {m e p a b : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hD : D ⊆ P) (hp : p ∈ P \ D)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ D)
    (hTwo : p + 1 < 2 ^ (a + 1)) (hEleven : p + 1 < 11 ^ (b + 1)) :
    let K := 2 ^ a * 11 ^ b
    let u := (p + 1) / (p + 1).gcd K
    (u ∣ ∏ q ∈ D, q) ∧ u.Coprime (∏ q ∈ D, (q + 1)) := by
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨_, _, hUnique, _, _, hNoSquare, _, _⟩ := facts hP (supported_eleven (e := e)) E
  let K := 2 ^ a * 11 ^ b
  let u := (p + 1) / (p + 1).gcd K
  change (u ∣ ∏ q ∈ D, q) ∧ u.Coprime (∏ q ∈ D, (q + 1))
  have hSquare (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) : ¬ q ^ 2 ∣ p + 1 := by
    simpa only [pow_two] using hNoSquare q hq hq2 (by simpa using hq11) p hpP
  have hDvd : p + 1 ∣ K * ∏ q ∈ D, q :=
    successor_dvd_pow_mul_prefix_of_size hFactors hSquare hTwo hEleven
  refine ⟨div_gcd_dvd_of_dvd_mul (Nat.succ_pos p) hDvd, ?_⟩
  have hTwoPow : (2 : ℕ) ^ padicValNat 2 (p + 1) ∣ K :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (weight_le_of_size (by decide) hTwo)) _
  have hElevenPow : (11 : ℕ) ^ padicValNat 11 (p + 1) ∣ K :=
    dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ (weight_le_of_size (by decide) hEleven)) _
  have hNo2 : ¬ 2 ∣ u := not_dvd_div_gcd_of_power_dvd (Nat.succ_ne_zero p) (by decide) hTwoPow
  have hNo11 : ¬ 11 ∣ u := not_dvd_div_gcd_of_power_dvd (Nat.succ_ne_zero p) (by decide) hElevenPow
  by_contra hNotCoprime
  obtain ⟨q, hq, hqu, hqProd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hNotCoprime
  have hq2 : q ≠ 2 := fun heq => hNo2 (heq ▸ hqu)
  have hq11 : q ≠ 11 := fun heq => hNo11 (heq ▸ hqu)
  have hqDvd : q ∣ p + 1 := hqu.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (p + 1) K))
  obtain ⟨r, hrD, hqR⟩ := (hq.prime.dvd_finsetProd_iff (fun r : ℕ => r + 1)).mp hqProd
  have hEq := hUnique q hq hq2 (by simpa using hq11) p hpP r (hD hrD) hqDvd hqR
  subst r
  exact hpOut hrD

#print axioms successor_quotient_compatible_with_prefix

end OMA.Erdos1052Z11PrefixSuccessorCompatibility
