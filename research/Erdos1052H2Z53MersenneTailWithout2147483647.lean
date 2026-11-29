import Erdos1052H2Z53After4194271
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (table_close kk_le)
open private small_mersenne_values from Erdos1052H2Z23BothExtensions
open private ratio shifted_fiber_bound split_product from Erdos1052H2Z53With6781
open private validLeafTailFor leaf_cap_for_weight from Erdos1052H2Z53After4194271

private def mersenneDivisors32Through60 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 23, 3, 7, 3, 179951, 3]

set_option maxRecDepth 12000 in
private theorem checked_mersenne_divisors : ∀ k : Fin 61, 32 ≤ (k : ℕ) →
    let p := 2 ^ (k : ℕ) - 1
    let d := mersenneDivisors32Through60.getD k 0
    1 < d ∧ d < p ∧ d ∣ p := by
  decide +kernel

private theorem mersenne_product_without_2147483647 (β : ℕ → ℚ) {T : Finset ℕ}
    (hTp : ∀ p ∈ T, p.Prime) (hM : ∀ p ∈ T, ∃ k, p + 1 = 2 ^ k)
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ratio p)
    (hD : ∀ p ∈ mersenneExceptions, 1 ≤ β p) (hNo : 2147483647 ∉ T) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ mersenneExceptions, β p) * (576460752303423488 / 576460752303423487) := by
  have hM' : ∀ p ∈ T.filter (fun p => p ∉ mersenneExceptions), ∃ k, 60 < k ∧ p + 1 = 2 ^ k * 1 := by
    intro p hp
    obtain ⟨hpT, hpD⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := hM p hpT
    refine ⟨k, ?_, by simpa using hk⟩
    by_contra! hle
    have hpEq : p = 2 ^ k - 1 := by clear * - hk; omega
    have hpPr := hpEq ▸ hTp p hpT
    by_cases hsmall : k ≤ 30
    · exact hpD (hpEq.symm ▸ small_mersenne_values hsmall hpPr)
    by_cases h31 : k = 31
    · subst k
      have hp31 : p = 2147483647 := hpEq
      exact hNo (hp31 ▸ hpT)
    have hk32 : 32 ≤ k := by omega
    have hd := checked_mersenne_divisors ⟨k, Nat.lt_succ_of_le hle⟩ hk32
    exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1 hpPr
  have hrest := shifted_fiber_bound (s := 60) (u := 1) (by decide) hM'
  norm_num at hrest
  exact (split_product β hβ hD).trans (mul_le_mul_of_nonneg_left hrest
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))

private theorem close_53887_weight_balance_without_2147483647 {m e : ℕ} {P exceptions : Finset ℕ} {tail : ℚ}
    (hTailNonneg : 0 ≤ tail) (hTail : validLeafTailFor exceptions tail)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm39 : 39 ≤ m) (he : 32 ≤ e) (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ratio p)
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ ratio c → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hMC : ∀ p ∈ mersenneExceptions, 1 ≤ β p)
    (hLD : ∀ p ∈ exceptions, 1 ≤ β p) (hNo : 2147483647 ∉ P)
    (hnum : (1 + 1 / (2 : ℚ) ^ 39) *
      (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, β p) * (576460752303423488 / 576460752303423487)) *
       ((∏ p ∈ exceptions, β p) * tail)) < 2) : False := by
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ β x ∧ β x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hpos : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (∏ p ∈ mersenneExceptions, β p) * (576460752303423488 / 576460752303423487)
  let D := (∏ p ∈ exceptions, β p) * tail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), β x ≤ C := by
    apply mersenne_product_without_2147483647
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact hMC
    · intro hx
      exact hNo (hLP (Finset.mem_filter.mp hx).1)
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), β x ≤ D := by
    apply leaf_cap_for_weight _ hTail
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact hLD
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hMC p hp)) (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hLD p hp)) hTailNonneg
  have hX : ∏ x ∈ L, β x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  exact table_close hm39 (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum

end OMA.Erdos1052Z53With421.Branch6781
