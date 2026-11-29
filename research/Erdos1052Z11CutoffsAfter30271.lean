import Erdos1052Z11TwoMinimaWithout240283
import Erdos1052Z11RequiredExponents
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CutoffsAfter30271

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)
open private W weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- The 12-prime core enlarged by the first extra prime 30271. -/
def coreWith30271 : Finset ℕ := insert 30271 core

private theorem cutoff {m e bound p : ℕ} {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hS : S ⊆ P) (hp : p ∈ P) (hout : p ∉ S)
    (hcrit : (2 : ℚ) ≤ W (bound - 1) * ∏ q ∈ S, W q) : bound ≤ p := by
  by_contra! hSmall
  apply lower_kill hP (by decide : Nat.Prime 11) E (Finset.insert_subset hp hS)
  change 2 ≤ ∏ q ∈ insert p S, W q
  rw [Finset.prod_insert hout]
  have hpPos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hP p hp).1.pos
  have hpLe : (p : ℚ) ≤ ((bound - 1 : ℕ) : ℚ) := by exact_mod_cast (show p ≤ bound - 1 by omega)
  have hW : W (bound - 1) ≤ W p := by
    unfold W
    exact add_le_add_right (one_div_le_one_div_of_le hpPos hpLe) 1
  exact hcrit.trans (mul_le_mul_of_nonneg_right hW
    (Finset.prod_nonneg fun q _ => zero_le_one.trans (weight_one q)))

/-- Every other extra simple prime is at least 93875. -/
theorem other_ge_93875 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : core ⊆ P) (h30271 : 30271 ∈ P) (hp : p ∈ P)
    (hout : p ∉ core) (hne : p ≠ 30271) : 93875 ≤ p :=
  cutoff hP E (Finset.insert_subset h30271 hC) hp (by simp [hne, hout])
    (by decide +kernel)

/-- Exact abundance bounds after inserting one more small simple prime.
They give, for example, the incompatibility of 117127 and 131071. -/
theorem further_cutoffs {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : coreWith30271 ⊆ P) (hp : p ∈ P) (hout : p ∉ coreWith30271) :
    (117127 ∈ P → p ≠ 117127 → 472864 ≤ p) ∧
      (131071 ∈ P → p ≠ 131071 → 330791 ≤ p) ∧
      (228223 ∈ P → p ≠ 228223 → 159469 ≤ p) := by
  have one {q bound : ℕ} (hcrit : 2 ≤ W (bound - 1) * ∏ x ∈ insert q coreWith30271, W x)
      (hq : q ∈ P) (hne : p ≠ q) : bound ≤ p :=
    cutoff hP E (Finset.insert_subset hq hC) hp (by simp [hne, hout]) hcrit
  exact ⟨one (by decide +kernel), one (by decide +kernel), one (by decide +kernel)⟩

/-- The stronger cutoffs with the small source 1331923 already present. -/
theorem further_cutoffs_with_1331923 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : coreWith30271 ⊆ P) (h1331923 : 1331923 ∈ P)
    (hp : p ∈ P) (hout : p ∉ coreWith30271) (hne1331923 : p ≠ 1331923) :
    (117127 ∈ P → p ≠ 117127 → 733148 ≤ p) ∧
      (131071 ∈ P → p ≠ 131071 → 440090 ≤ p) ∧
      (228223 ∈ P → p ≠ 228223 → 181159 ≤ p) := by
  have one {q bound : ℕ}
      (hcrit : 2 ≤ W (bound - 1) * ∏ x ∈ insert q (insert 1331923 coreWith30271), W x)
      (hq : q ∈ P) (hne : p ≠ q) : bound ≤ p :=
    cutoff hP E (Finset.insert_subset hq (Finset.insert_subset h1331923 hC))
      hp (by simp [hne, hne1331923, hout]) hcrit
  exact ⟨one (by decide +kernel), one (by decide +kernel), one (by decide +kernel)⟩

/-- The forced primes in the 30271 case contribute at least 40 to the
2-adic valuation of the successor product. -/
theorem binary_exponent_ge_42 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : coreWith30271 ⊆ P) (h11 : 11 ∉ P) (hm4 : m % 4 = 2) : 42 ≤ m := by
  have hm40 : 40 ≤ m := (valuation_lower_bounds_of_balance hP E h11
    ((by decide +kernel : 2 ^ 40 ∣ ∏ q ∈ coreWith30271, (q + 1)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q + 1) hC))
    (show 11 ^ 0 ∣ ∏ q ∈ P, (q + 1) by simp)).1
  omega

end OMA.Erdos1052Z11CutoffsAfter30271
