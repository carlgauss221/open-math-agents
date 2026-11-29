import Erdos1052H2ValuationProducts28672
import Batteries.Tactic.OpenPrivate

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
namespace OMA.Erdos1052H2RefinedValuationProducts28672

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement28672 (candidatePrimeIndicesBelow28672)
open OMA.Erdos1052H2ValuationProducts28672
  (compositeCandidatesBelow2657Times28672 composite_candidates_count
    divisor_prime_or_in_finite_products)
open OMA.Erdos1052H2ValuationPrimeFactors (valuationIndexCoprimeToThree)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private impossible_factor_residue pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144
open private valuation_index_properties from Erdos1052H2ValuationPrimeFactors
open private nine_not_dvd_half from Erdos1052H2PrimeHalfBelowSquare

/-- Further products excluded after the extended geometric search. -/
def excludedProducts : List ℕ := [72493937, 73527161, 74825411, 75991561]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 27)
    (h : (squarePower p 4 27 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 27 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_282001 : (282001 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 19) (by decide)
    [2, 2, 2, 2, 3, 5, 5, 5, 47] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1676629 : (1676629 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 2, 3, 3, 46573] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4949827 : (4949827 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide)
    [2, 3, 7, 67, 1759] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7297057877 : (7297057877 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide)
    [2, 2, 6469, 282001] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_282001 | norm_num

private theorem prime_witness_17542186889 : (17542186889 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide)
    [2, 2, 2, 443, 4949827] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_4949827 | norm_num

private theorem prime_witness_715111671947 : (715111671947 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 40) (by decide)
    [2, 7, 7, 7297057877] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_7297057877 | norm_num

private theorem prime_witness_9425802943571257 : (9425802943571257 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 54) (by decide)
    [2, 2, 2, 3, 3, 11, 199, 787, 2659, 28579] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_16363185277491253 : (16363185277491253 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 22) (fuel := 54) (by decide)
    [2, 2, 3, 3, 349, 2657, 17713, 27673] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_21180765835537537 : (21180765835537537 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 55) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 3, 641, 1187, 5323, 13619] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

end Arithmetic

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
theorem certificates_exclude {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ∀ d, d ∈ excludedProducts → ¬ d ∣ m / 2 := by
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
  simp only [excludedProducts, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · intro hd
    have hp0 := root 72493937 21180765835537537 prime_witness_21180765835537537 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1676629 prime_witness_1676629 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 73527161 16363185277491253 prime_witness_16363185277491253 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 715111671947 prime_witness_715111671947 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 74825411 18541454604349709 (geometric_dvd (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 75991561 9425802943571257 prime_witness_9425802943571257 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 17542186889 prime_witness_17542186889 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)

private theorem excludedProducts_subset :
    excludedProducts.toFinset ⊆ compositeCandidatesBelow2657Times28672 := by
  intro k hk
  simp only [List.mem_toFinset, excludedProducts, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine Finset.mem_filter.mpr ⟨?_, by decide⟩
    exact Finset.mem_image.mpr ⟨(5323, 13619), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨by decide, by decide⟩, by decide⟩, by decide⟩
  · refine Finset.mem_filter.mpr ⟨?_, by decide⟩
    exact Finset.mem_image.mpr ⟨(2657, 27673), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨by decide, by decide⟩, by decide⟩, by decide⟩
  · refine Finset.mem_filter.mpr ⟨?_, by decide⟩
    exact Finset.mem_image.mpr ⟨(14057, 5323), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨by decide, by decide⟩, by decide⟩, by decide⟩
  · refine Finset.mem_filter.mpr ⟨?_, by decide⟩
    exact Finset.mem_image.mpr ⟨(2659, 28579), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨by decide, by decide⟩, by decide⟩, by decide⟩

/-- The remaining products after removing the further excluded values. -/
def refinedCompositeCandidatesBelow2657Times28672 : Finset ℕ :=
  compositeCandidatesBelow2657Times28672 \ excludedProducts.toFinset

theorem refined_composite_candidates_count :
    refinedCompositeCandidatesBelow2657Times28672.card = 129 := by
  unfold refinedCompositeCandidatesBelow2657Times28672
  rw [Finset.card_sdiff_of_subset excludedProducts_subset, composite_candidates_count]
  decide

theorem divisor_prime_or_in_refined_products {m e z k : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hk : 1 < k) (hkd : k ∣ m / 2) (hk3 : ¬ 3 ∣ k)
    (hlt : k < 2657 * 28672) : k.Prime ∨ k ∈ refinedCompositeCandidatesBelow2657Times28672 := by
  rcases divisor_prime_or_in_finite_products hZ hP E hm hk hkd hk3 hlt with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨h, fun he =>
      certificates_exclude hZ hP E hm k (List.mem_toFinset.mp he) hkd⟩)

/-- For the half-valuation with its factor three removed, the extended
product bound leaves 129 composite possibilities. -/
theorem valuation_prime_or_in_refined_products {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    let k := valuationIndexCoprimeToThree (padicValNat 2 n)
    k < 2657 * 28672 → (k.Prime ∨ k ∈ refinedCompositeCandidatesBelow2657Times28672) := by
  dsimp only
  intro hlt
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨hk, hkd, hk3⟩ := valuation_index_properties h4 hm (nine_not_dvd_half hZ hP E h4)
  exact divisor_prime_or_in_refined_products hZ hP E h4 hk hkd hk3 hlt

end OMA.Erdos1052H2RefinedValuationProducts28672
