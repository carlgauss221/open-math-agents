import Erdos1052H2IndexRefinement6144
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2AdditionalIndexExclusions8192

open scoped BigOperators
open OMA.Erdos1052H2ExponentCongruence (exponent_congruences)
open OMA.Erdos1052H2IndexRefinement6144
  (candidatePrimeIndicesBelow6144 prime_index_eq_three_or_candidate_or_ge_6144)
open OMA.Erdos1052H2PrimeHalfBelowSquare (exponent_has_one_large_prime_2657)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private impossible_factor_residue pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- The 108 additional excluded prime indices in the interval from 6144 to 8192. -/
def excludedIndices : List ℕ :=
  [6163, 6203, 6211, 6217, 6257, 6299, 6323, 6329, 6337, 6353, 6361, 6379,
   6427, 6449, 6451, 6473, 6481, 6491, 6521, 6547, 6553, 6563, 6569, 6571,
   6577, 6619, 6659, 6673, 6689, 6691, 6737, 6761, 6763, 6779, 6793, 6803,
   6827, 6833, 6841, 6857, 6883, 6899, 6907, 6947, 6961, 6971, 6977, 7001,
   7019, 7027, 7043, 7057, 7121, 7129, 7177, 7187, 7193, 7219, 7283, 7297,
   7307, 7331, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7481, 7489,
   7499, 7507, 7523, 7529, 7537, 7547, 7577, 7603, 7643, 7649, 7673, 7681,
   7691, 7699, 7723, 7753, 7793, 7841, 7867, 7873, 7883, 7907, 7937, 7963,
   7993, 8009, 8011, 8017, 8059, 8081, 8089, 8123, 8147, 8161, 8171, 8179]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 13)
    (h : (squarePower p 4 13 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 13 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem prime_witness_91237 : (91237 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide)
    [2, 2, 3, 7603] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_94597 : (94597 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide)
    [2, 2, 3, 7883] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_172633 : (172633 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide)
    [2, 2, 2, 3, 7193] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_183577 : (183577 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide)
    [2, 2, 2, 3, 7649] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_230767 : (230767 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide)
    [2, 3, 38461] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_235231 : (235231 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide)
    [2, 3, 5, 7841] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_305329 : (305329 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide)
    [2, 2, 2, 2, 3, 6361] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_319237 : (319237 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 2, 3, 37, 719] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_410461 : (410461 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 2, 3, 5, 6841] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_411421 : (411421 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide)
    [2, 2, 3, 5, 6857] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_470461 : (470461 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 2, 3, 5, 7841] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_609233 : (609233 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide)
    [2, 2, 2, 2, 13, 29, 101] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_611977 : (611977 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 2, 3, 43, 593] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_684349 : (684349 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 20) (by decide)
    [2, 2, 3, 7, 8147] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_820921 : (820921 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 21) (fuel := 20) (by decide)
    [2, 2, 2, 3, 5, 6841] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_847741 : (847741 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 2, 3, 5, 71, 199] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_932983 : (932983 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide)
    [2, 3, 131, 1187] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1670827 : (1670827 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide)
    [2, 3, 281, 991] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_13061761 : (13061761 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 23) (fuel := 24) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 3, 5, 6803] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_17175853 : (17175853 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide)
    [2, 2, 3, 3, 67, 7121] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_39078901 : (39078901 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 26) (by decide)
    [2, 2, 3, 3, 5, 5, 7, 6203] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_58749793 : (58749793 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide)
    [2, 2, 2, 2, 2, 3, 611977] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_611977 | norm_num

private theorem prime_witness_89076061 : (89076061 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 27) (by decide)
    [2, 2, 3, 3, 5, 73, 6779] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_93821881 : (93821881 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 27) (by decide)
    [2, 2, 2, 3, 5, 107, 7307] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_93940729 : (93940729 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 29) (fuel := 27) (by decide)
    [2, 2, 2, 3, 7, 83, 6737] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_368264329 : (368264329 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 29) (by decide)
    [2, 2, 2, 3, 1889, 8123] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_613276789 : (613276789 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 30) (by decide)
    [2, 2, 3, 6761, 7559] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_736528657 : (736528657 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide)
    [2, 2, 2, 2, 3, 1889, 8123] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1997492963 : (1997492963 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide)
    [2, 17, 58749793] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_58749793 | norm_num

private theorem prime_witness_8116877567 : (8116877567 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 33) (by decide)
    [2, 7, 347, 1670827] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_1670827 | norm_num

private theorem prime_witness_50672240449 : (50672240449 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 36) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 6563, 40213] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_235704169633 : (235704169633 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 15) (fuel := 38) (by decide)
    [2, 2, 2, 2, 2, 3, 7691, 319237] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_319237 | norm_num

private theorem prime_witness_3305549687895349 : (3305549687895349 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 52) (by decide)
    [2, 2, 3, 33937, 8116877567] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_8116877567 | norm_num

private theorem prime_witness_26384897608780675717 : (26384897608780675717 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 65) (by decide)
    [2, 2, 3, 3, 5737, 7873, 19141, 847741] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_847741 | norm_num

end Arithmetic

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
theorem certificates_exclude {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ∀ d, d ∈ excludedIndices → ¬ d ∣ m / 2 := by
  have hz : z.Prime := by rcases hZ with rfl | rfl | rfl <;> norm_num
  have hz7 : 7 ≤ z := by rcases hZ with rfl | rfl | rfl <;> decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP hz hz7 E hm4
  have outside (p : ℕ) (hp : p ≠ 23 ∧ p ≠ 41 ∧ p ≠ 53) : p ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    rcases hZ with rfl | rfl | rfl
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2
  have root (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
      (hpo : p ≠ 23 ∧ p ≠ 41 ∧ p ≠ 53) (hpd : p ∣ 4 ^ d + 1) (hd : d ∣ m / 2) : p ∈ P :=
    F2 p hp hp2 (outside p hpo) (hpd.trans (pow_add_one_dvd_of_dvd_half hm4 hd))
  have next (q : ℕ) {p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
      (hqo : q ≠ 23 ∧ q ≠ 41 ∧ q ≠ 53) (hp : p ∈ P) (hqd : q ∣ p + 1) : q ∈ P :=
    F1 q hq hq2 (outside q hqo) p hp hqd
  have impossible {p : ℕ} (hp : p ∈ P) (hp5 : p ≠ 5) (hd : 3 ∣ p + 1 ∨ 5 ∣ p + 1) : False :=
    hd.elim (fun h => hp5 (h3source p hp h)) (h5no p hp)
  have forbidResidue (d a : ℕ) (ha : a ∣ 4 ^ d + 1) (ha3 : a % 3 = 2)
      (ha2 : ¬ 2 ∣ a) (ha5 : ¬ 5 ∣ a)
      (hao : (¬ 23 ∣ a) ∧ (¬ 41 ∣ a) ∧ (¬ 53 ∣ a)) : ¬ d ∣ m / 2 := by
    intro hd
    have haz : ¬ z ∣ a := by
      rcases hZ with rfl | rfl | rfl
      · exact hao.1
      · exact hao.2.1
      · exact hao.2.2
    have hak := ha.trans (pow_add_one_dvd_of_dvd_half hm4 hd)
    apply impossible_factor_residue h3source _ ha3 ha5
    intro p hp
    have hpa := Nat.dvd_of_mem_primeFactorsList hp
    have hp2 : p ≠ 2 := fun h => ha2 (h ▸ hpa)
    have hpz : p ∉ ({z} : Finset ℕ) := fun h => haz (Finset.mem_singleton.mp h ▸ hpa)
    exact F2 p (Nat.prime_of_mem_primeFactorsList hp) hp2 hpz (hpa.trans hak)
  intro d hd
  simp only [excludedIndices, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbidResidue 6163 19155215356088032779549613877 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 6203 39078901 prime_witness_39078901 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 947 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 6211 342201257 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6217 139534349 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6257 125141 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6299 55914816401368222339553488877 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6323 386877936774377 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6329 1949333 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6337 25349 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6353 80403569 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 6361 305329 prime_witness_305329 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 6379 178613 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6427 6272753 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6449 1986293 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6451 490277 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6473 129461 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6481 648101 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6491 51929 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6521 599933 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6547 26189 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6553 350464152806673692141440733 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 6563 50672240449 prime_witness_50672240449 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 6569 4854799135367501 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6571 34405757 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6577 26309 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6619 2326845242656768470101 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6659 788425601 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6673 26693 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6689 39187379703317 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6691 1472181094095077 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 6737 93940729 prime_witness_93940729 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 6761 613276789 prime_witness_613276789 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 6763 5139881 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 6779 89076061 prime_witness_89076061 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 230767 prime_witness_230767 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 14423 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · exact forbidResidue 6793 1086881 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 6803 13061761 prime_witness_13061761 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 932983 prime_witness_932983 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 8971 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 2243 (by norm_num) (by decide) (by decide) hp2 (by decide)
    exact impossible hp3 (by decide) (by decide)
  · exact forbidResidue 6827 54617 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6833 1940573 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 6841 820921 prime_witness_820921 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 410461 prime_witness_410461 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 15787 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 3947 (by norm_num) (by decide) (by decide) hp2 (by decide)
    exact impossible hp3 (by decide) (by decide)
  · intro hd
    have hp0 := root 6857 411421 prime_witness_411421 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 18701 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 6883 110129 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6899 634709 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6907 18423980453 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6947 3473501 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6961 79765242286463080253 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6971 453533261 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6977 55817 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7001 56009 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7019 148718573 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7027 28109 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7043 394409 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7057 28229 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 7121 17175853 prime_witness_17175853 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 967 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 11 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · exact forbidResidue 7129 28517 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7177 114833 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7187 919937 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 7193 172633 prime_witness_172633 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 59 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 7219 30508453768649054921382533 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7283 1893581 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7297 554573 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 7307 93821881 prime_witness_93821881 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 609233 prime_witness_609233 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 7331 2785781 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7369 1798037 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7393 29573 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7411 2875469 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7417 29669 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7433 190453621680508238107644869104230405617 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7451 685493 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7457 954497 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7459 29837 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7481 1316657 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7489 1325133617 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7499 20678616848602577135819715161 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7507 30029 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7523 46913429 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7529 573444838377941 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7537 1205921 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7547 603761 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7577 60617 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 7603 91237 prime_witness_91237 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 19 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 7643 611441 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 7649 183577 prime_witness_183577 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 4831 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 151 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 19 (by norm_num) (by decide) (by decide) hp2 (by decide)
    exact impossible hp3 (by decide) (by decide)
  · exact forbidResidue 7673 154933217 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7681 17359061 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 7691 235704169633 prime_witness_235704169633 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1997492963 prime_witness_1997492963 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 7699 83884512582722597909 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7723 30893 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7753 31013 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7793 155861 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 7841 470461 prime_witness_470461 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 235231 prime_witness_235231 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 7351 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 919 (by norm_num) (by decide) (by decide) hp2 (by decide)
    exact impossible hp3 (by decide) (by decide)
  · exact forbidResidue 7867 31469 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 7873 26384897608780675717 prime_witness_26384897608780675717 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 3305549687895349 prime_witness_3305549687895349 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 7883 94597 prime_witness_94597 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 233 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 7907 639012113 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7937 1301669 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7963 52014317 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 7993 31973 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 8009 544613 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 8011 2050817 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 8017 32069 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 8059 32237 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 8081 40695917 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 8089 47669303636627489145773 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 8123 736528657 prime_witness_736528657 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 368264329 prime_witness_368264329 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 8147 684349 prime_witness_684349 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 8161 326441 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 8171 32244044745288737 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 8179 32717 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)


end OMA.Erdos1052H2AdditionalIndexExclusions8192
