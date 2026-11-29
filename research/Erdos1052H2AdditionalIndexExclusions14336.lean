import Erdos1052H2IndexRefinement6144
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2AdditionalIndexExclusions14336

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private impossible_factor_residue pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- The excluded prime indices in the interval from 12288 to 14336. -/
def excludedPrimeIndices : List ℕ :=
  [12289, 12323, 12329, 12347, 12377, 12379, 12401, 12433, 12451, 12473, 12491, 12497,
   12547, 12577, 12601, 12611, 12619, 12641, 12659, 12689, 12697, 12721, 12739, 12809,
   12841, 12889, 12899, 12907, 12923, 12953, 13001, 13009, 13043, 13099, 13147, 13171,
   13177, 13187, 13217, 13219, 13241, 13249, 13267, 13291, 13297, 13313, 13331, 13337,
   13339, 13411, 13417, 13441, 13451, 13457, 13499, 13513, 13523, 13537, 13553, 13577,
   13627, 13649, 13681, 13691, 13697, 13721, 13729, 13859, 13883, 13913, 13921, 13931,
   13963, 14009, 14011, 14033, 14051, 14081, 14083, 14107, 14153, 14177, 14243, 14251,
   14281, 14321, 14323]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 14)
    (h : (squarePower p 4 14 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 14 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_145267 : (145267 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide)
    [2, 3, 11, 31, 71] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_148549 : (148549 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide)
    [2, 2, 3, 12379] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_157189 : (157189 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 18) (by decide)
    [2, 2, 3, 13099] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_226819 : (226819 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 18) (by decide)
    [2, 3, 3, 12601] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_285553 : (285553 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 2, 2, 3, 3, 3, 661] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_317209 : (317209 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 19) (by decide)
    [2, 2, 2, 3, 13217] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_453637 : (453637 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 3, 3, 12601] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_581069 : (581069 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 2, 145267] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_145267 | norm_num

private theorem prime_witness_790261 : (790261 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 2, 3, 5, 13171] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1203151 : (1203151 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 15) (fuel := 21) (by decide)
    [2, 3, 5, 5, 13, 617] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1580521 : (1580521 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 21) (by decide)
    [2, 2, 2, 3, 5, 13171] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2135797 : (2135797 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide)
    [2, 2, 3, 13, 13691] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2325833 : (2325833 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide)
    [2, 2, 2, 307, 947] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2326141 : (2326141 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide)
    [2, 2, 3, 3, 5, 12923] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2918809 : (2918809 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 22) (by decide)
    [2, 2, 2, 3, 3, 3, 13513] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7151561 : (7151561 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide)
    [2, 2, 2, 5, 13, 17, 809] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8363737 : (8363737 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 2, 2, 3, 3, 3, 3, 12907] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_10099633 : (10099633 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 24) (by decide)
    [2, 2, 2, 2, 3, 17, 12377] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_10945741 : (10945741 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 24) (by decide)
    [2, 2, 3, 5, 13, 14033] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_14303123 : (14303123 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide)
    [2, 7151561] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_7151561 | norm_num

private theorem prime_witness_26729173 : (26729173 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide)
    [2, 2, 3, 3, 53, 14009] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_30423049 : (30423049 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 25) (by decide)
    [2, 2, 2, 3, 89, 14243] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_37598893 : (37598893 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide)
    [2, 2, 3, 241, 13001] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_55829149 : (55829149 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 26) (by decide)
    [2, 2, 3, 373, 12473] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_64394557 : (64394557 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide)
    [2, 2, 3, 383, 14011] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_76509289 : (76509289 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 27) (by decide)
    [2, 2, 2, 3, 3, 79, 13451] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_395624149 : (395624149 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 29) (by decide)
    [2, 2, 3, 29, 83, 13697] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_554341927 : (554341927 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 30) (by decide)
    [2, 3, 7393, 12497] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_700713721 : (700713721 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 30) (by decide)
    [2, 2, 2, 3, 3, 3, 5, 7, 7, 13241] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1108683853 : (1108683853 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide)
    [2, 2, 3, 7393, 12497] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1195478161 : (1195478161 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 31) (by decide)
    [2, 2, 2, 2, 3, 5, 397, 12547] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1687768513 : (1687768513 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 631, 13931] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2211391537 : (2211391537 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide)
    [2, 2, 2, 2, 3, 3217, 14321] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8347856401 : (8347856401 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 33) (by decide)
    [2, 2, 2, 2, 3, 3, 5, 5, 13, 13, 13721] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

end Arithmetic

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
theorem certificates_exclude {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ∀ d, d ∈ excludedPrimeIndices → ¬ d ∣ m / 2 := by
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
  simp only [excludedPrimeIndices, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl
  · exact forbidResidue 12289 49157 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12323 23610869 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12329 394529 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12347 1580417 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 12377 10099633 prime_witness_10099633 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 11503 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 719 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 12379 148549 prime_witness_148549 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 12401 396833 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12433 198929 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12451 12152177 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 12473 55829149 prime_witness_55829149 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 12491 99929 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 12497 1108683853 prime_witness_1108683853 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 554341927 prime_witness_554341927 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 15443 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 12547 1195478161 prime_witness_1195478161 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 2325833 prime_witness_2325833 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 12577 3521561 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 12601 453637 prime_witness_453637 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 226819 prime_witness_226819 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 12611 971500997 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12619 1261901 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12641 404513 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12659 101273 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12689 5126357 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12697 50789 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12721 588676997 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12739 50957 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12809 409889 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12841 513641 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12889 26963789 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 12899 7378229 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 12907 8363737 prime_witness_8363737 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 277 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 139 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 12923 2326141 prime_witness_2326141 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 12781 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 83 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · exact forbidResidue 12953 187952693081 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 13001 37598893 prime_witness_37598893 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 19441 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 9721 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 4861 (by norm_num) (by decide) (by decide) hp2 (by decide)
    have hp4 := next 17 (by norm_num) (by decide) (by decide) hp3 (by decide)
    exact impossible hp4 (by decide) (by decide)
  · exact forbidResidue 13009 226981552361 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13043 8869241 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 13099 157189 prime_witness_157189 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 13147 17722157 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 13171 1580521 prime_witness_1580521 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 790261 prime_witness_790261 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 2113 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 151 (by norm_num) (by decide) (by decide) hp2 (by decide)
    have hp4 := next 19 (by norm_num) (by decide) (by decide) hp3 (by decide)
    exact impossible hp4 (by decide) (by decide)
  · exact forbidResidue 13177 52709 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13187 181294877 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 13217 317209 prime_witness_317209 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 13219 6239369 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 13241 700713721 prime_witness_700713721 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 83 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 13249 529961 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13267 53069 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13291 635469293 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13297 53189 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13313 266261 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13331 144881309 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13337 118615116857 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13339 23048244677 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13411 22101329 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13417 214673 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13441 19607354453 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 13451 76509289 prime_witness_76509289 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 13457 74304709481 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13499 269981 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 13513 2918809 prime_witness_2918809 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 13523 432737 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13537 5767790813 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13553 758969 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13577 951258929 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13627 190559969 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13649 4367681 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13681 46772985869 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 13691 2135797 prime_witness_2135797 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 409 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 13697 395624149 prime_witness_395624149 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 13721 8347856401 prime_witness_8347856401 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 285553 prime_witness_285553 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 67 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 17 (by norm_num) (by decide) (by decide) hp2 (by decide)
    exact impossible hp3 (by decide) (by decide)
  · exact forbidResidue 13729 54917 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13859 443489 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13883 7441289 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13913 29326433573 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 13921 40649321 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 13931 1687768513 prime_witness_1687768513 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 14303123 prime_witness_14303123 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 13963 558521 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 14009 26729173 prime_witness_26729173 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 581069 prime_witness_581069 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 14011 64394557 prime_witness_64394557 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 521 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 14033 10945741 prime_witness_10945741 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 23899 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 14051 6013829 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 14081 314019367169 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 14083 56333 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 14107 251612453 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 14153 2232947117 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 14177 113417 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 14243 30423049 prime_witness_30423049 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 14251 19381361 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 14281 843892853 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 14321 2211391537 prime_witness_2211391537 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1203151 prime_witness_1203151 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 2593 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 1297 (by norm_num) (by decide) (by decide) hp2 (by decide)
    have hp4 := next 59 (by norm_num) (by decide) (by decide) hp3 (by decide)
    exact impossible hp4 (by decide) (by decide)
  · exact forbidResidue 14323 518263433 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)

end OMA.Erdos1052H2AdditionalIndexExclusions14336
