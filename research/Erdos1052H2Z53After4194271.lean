import Erdos1052H2Z53After176383
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions mersenne_product_sharp)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen two_pow_of_no_odd_prime
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step table_close kk_le)

open private ratio leafExceptions leafTailSharp close_53887_weight_balance shifted_fiber_bound split_product
  small_leaf_values_1 small_leaf_values_2 small_leaf_values_3 small_leaf_values_4 from Erdos1052H2Z53With6781

private theorem small_leaf_values_through_24 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 24)
    (hp : (2 ^ k * 53 ^ 1 - 1).Prime) : 2 ^ k * 53 ^ 1 - 1 ∈ leafExceptions := by
  by_cases h20 : k ≤ 20
  · exact small_leaf_values_1 hk h20 hp
  rcases (show k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 by omega) with rfl | rfl | rfl | rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 111149055) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 222298111) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 444596223) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 889192447) (by decide) (by decide) hp).elim

private def leafTailRefined : ℚ :=
  (889192448 / 889192446) * ((46022656 / 46022654) *
    ((76225024 / 76225022) * ((126247696 / 126247694) * (53 ^ 5 / (53 ^ 5 - 3)))))

/-- Bound leaves outside the named finite exceptions by separating their
first four 53-adic exponent fibers. -/
private theorem leaf_tail_refined_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ leafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTailRefined := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 5
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x = ∏ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL {j s : ℕ} (hj : j < 5)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 53 ^ j - 1).Prime →
        2 ^ k * 53 ^ j - 1 ∈ leafExceptions) (hpos : 3 ≤ 2 ^ s * 53 ^ j) :
      ∏ x ∈ D j, ratio x ≤ (((2 ^ s * 53 ^ j : ℕ) : ℚ) / (((2 ^ s * 53 ^ j : ℕ) : ℚ) - 2)) := by
    refine shifted_fiber_bound hpos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 5 = j at hgj
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hk'
    have hx' : x = 2 ^ K x * 53 ^ j - 1 := by omega
    apply hRex x hxR
    rw [hx']
    exact hsmall (K x) hk hk' (hx' ▸ hRp x hxR)
  have h1 := hL (j := 1) (s := 24) (by decide) (fun _ => small_leaf_values_through_24) (by decide)
  have h2 := hL (j := 2) (s := 14) (by decide) (fun _ => small_leaf_values_2) (by decide)
  have h3 := hL (j := 3) (s := 9) (by decide) (fun _ => small_leaf_values_3) (by decide)
  have h4 := hL (j := 4) (s := 4) (by decide) (fun _ => small_leaf_values_4) (by decide)
  have h5 : ∏ x ∈ D 5, ratio x ≤ (53 : ℚ) ^ 5 / ((53 : ℚ) ^ 5 - 3) := by
    apply zleaf_bound (z := 53) (by decide) 5 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 5 = 5 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le

  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4 h5
  have h45 := mul_le_mul h4 h5 (hn 5) (by norm_num)
  have h345 := mul_le_mul h3 h45 (mul_nonneg (hn 4) (hn 5)) (by norm_num)
  have h2345 := mul_le_mul h2 h345 (mul_nonneg (hn 3) (mul_nonneg (hn 4) (hn 5))) (by norm_num)
  have h := mul_le_mul h1 h2345 (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (hn 5)))) (by norm_num)
  norm_num [leafTailRefined] at h ⊢
  exact h

private def validLeafTailFor (exceptions : Finset ℕ) (tail : ℚ) : Prop :=
  ∀ R : Finset ℕ, (∀ x ∈ R, x.Prime) → (∀ x ∈ R, x ∉ exceptions) →
    (∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) →
    ∏ x ∈ R, ratio x ≤ tail

private abbrev validLeafTail := validLeafTailFor leafExceptions

private theorem leaf_cap_for_weight (β : ℕ → ℚ) {T exceptions : Finset ℕ} {tail : ℚ}
    (hTail : validLeafTailFor exceptions tail)
    (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hf : ∀ p ∈ T, 53 ∣ p + 1 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 53))
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ratio p)
    (hD : ∀ p ∈ exceptions, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ exceptions, β p) * tail := by
  have hr (p : ℕ) (hp : p ∈ T.filter (fun p => p ∉ exceptions)) : p ∈ T :=
    (Finset.mem_filter.mp hp).1
  have htail := hTail (T.filter (fun p => p ∉ exceptions))
    (fun p hp => (hTp p (hr p hp)).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => by
    obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq
      (M := p + 1) (z := 53) (by omega) (hf p (hr p hp)).2
    have hpodd := (hTp p (hr p hp)).1.odd_of_ne_two (hTp p (hr p hp)).2
    have hkp : 1 ≤ k := by
      by_contra! hk
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at he
      have hodd : Odd (53 ^ j) := Odd.pow (by decide : Odd (53 : ℕ))
      rw [← he] at hodd
      rcases hpodd with ⟨u, hu⟩
      rcases hodd with ⟨v, hv⟩
      omega
    have hjp : 1 ≤ j := by
      by_contra! hj
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at he
      have hd := (hf p (hr p hp)).1
      rw [he] at hd
      have h53 : Nat.Prime 53 := by norm_num
      exact (by decide : ¬ (53 : ℕ) = 2)
        ((Nat.prime_dvd_prime_iff_eq h53 Nat.prime_two).mp (h53.dvd_of_dvd_pow hd))
    exact ⟨k, j, hkp, hjp, he⟩)

  exact (split_product β hβ hD).trans
    (mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp)))


private theorem close_53887_weight_balance_with_tail {m e : ℕ} {P exceptions : Finset ℕ} {tail : ℚ}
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
    (hLD : ∀ p ∈ exceptions, 1 ≤ β p)
    (hnum : (1 + 1 / (2 : ℚ) ^ 39) *
      (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)) *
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
  let C := (∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)
  let D := (∏ p ∈ exceptions, β p) * tail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), β x ≤ C := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact hMC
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


private abbrev core := coreWith4194271Without1048573

/-- The core chains follow the known divisibility relations between simple primes. -/
private def coreChain : ℕ → List ℕ
  | 3 => [3, 5]
  | 5 => [5]
  | 7 => [7, 13, 176383]
  | 13 => [13, 176383]
  | 127 => [127, 430783]
  | 211 => [211, 421, 53887]
  | 421 => [421, 53887]
  | 3391 => [3391, 6781, 216991, 433981, 3471847]
  | 6781 => [6781, 216991, 433981, 3471847]
  | 131071 => [131071, 4194271]
  | 216991 => [216991, 433981, 3471847]
  | 433981 => [433981, 3471847]
  | p => [p]

private def chainWeight (chain : ℕ → List ℕ) (sourceFloor : ℕ → ℕ) (p : ℕ) : ℚ :=
  ((chain p).map (fun q => 1 + 1 / (q : ℚ))).prod *
    (if p = 3 ∨ p = 5 then 1 else ratio (sourceFloor ((chain p).getLastD p)))

private def weightFor (Q : Finset ℕ) (chain : ℕ → List ℕ) (sourceFloor : ℕ → ℕ) (p : ℕ) : ℚ :=
  if p ∈ Q then chainWeight chain sourceFloor p else
  if p = 31 ∨ p = 8191 then 1 else ratio p

private def weight : ℕ → ℚ := weightFor core coreChain (fun _ => 1073741824)

private def weightProductForExceptions (exceptions : Finset ℕ) (leafTail : ℚ) (β : ℕ → ℚ) : ℚ :=
  (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
    (((∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)) *
     ((∏ p ∈ exceptions, β p) * leafTail))

private abbrev weightProductWithTail := weightProductForExceptions leafExceptions

private abbrev weightProduct := weightProductWithTail leafTailSharp

private def openSources : Finset ℕ :=
  {13567, 53887, 176383, 430783, 524287, 1438207, 3471847, 4194271}

private theorem core_weights :
    ∀ p ∈ core, 1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ratio p := by decide +kernel

set_option maxRecDepth 12000 in
private theorem core_edges : ∀ c ∈ core, ∀ p ∈ core, c ∣ p + 1 →
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by decide +kernel

private theorem boundary_weights : ∀ c ∈ openSources,
    (1 + 1 / (c : ℚ)) * ratio 1073741824 ≤ weight c := by decide +kernel

private theorem known_or_open : ∀ c ∈ core,
    c = 5 ∨ c ∈ openSources ∨ ∃ p ∈ core, c ∣ p + 1 := by decide +kernel

private theorem mersenne_weights : ∀ p ∈ mersenneExceptions, 1 ≤ weight p := by decide +kernel
private theorem leaf_weights : ∀ p ∈ leafExceptions, 1 ≤ weight p := by decide +kernel

private theorem weight_product_lt_two : weightProduct weight < 2 := by decide +kernel

private theorem core_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    core ⊆ P :=
  Finset.insert_subset
    (mem_4194271_of_no_1048573 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)
    (Finset.insert_subset
      (mem_3471847_of_no_1048573 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)
      (core_with_1438207_without_1048573_subset hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573))

private theorem contradiction_from_core_weights_with_exceptions {m e : ℕ} {P Q O : Finset ℕ}
    {chain : ℕ → List ℕ} {sourceFloor : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm39 : 39 ≤ m) (he : 32 ≤ e)
    (hfar : ∀ p ∈ P, p ∉ Q → 1073741824 ≤ p)
    (hNo31 : 31 ∉ Q) (hNo8191 : 8191 ∉ Q)
    (hFloorGe : ∀ c ∈ O, 2 ≤ sourceFloor c)
    (hFloor : ∀ c ∈ O, ∀ p ∈ P, p ∉ Q → c ∣ p + 1 → sourceFloor c ≤ p)
    (hCoreWeights : ∀ p ∈ Q,
      1 + 1 / (p : ℚ) ≤ weightFor Q chain sourceFloor p ∧ weightFor Q chain sourceFloor p ≤ ratio p)
    (hCoreEdges : ∀ c ∈ Q, ∀ p ∈ Q, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weightFor Q chain sourceFloor p ≤ weightFor Q chain sourceFloor c)
    (hBoundaryWeights : ∀ c ∈ O,
      (1 + 1 / (c : ℚ)) * ratio (sourceFloor c) ≤ weightFor Q chain sourceFloor c)
    (hKnown : ∀ c ∈ Q, c = 5 ∨ c ∈ O ∨ ∃ p ∈ Q, p ∈ P ∧ c ∣ p + 1)
    (hMersenneWeights : ∀ p ∈ mersenneExceptions, 1 ≤ weightFor Q chain sourceFloor p)
    (hLeafWeights : ∀ p ∈ leafExceptions, 1 ≤ weightFor Q chain sourceFloor p)
    (hProduct : weightProduct (weightFor Q chain sourceFloor) < 2 ∨
      ∃ (exceptions : Finset ℕ) (tail : ℚ), 0 ≤ tail ∧ validLeafTailFor exceptions tail ∧
        (∀ p ∈ exceptions, 1 ≤ weightFor Q chain sourceFloor p) ∧
        weightProductForExceptions exceptions tail (weightFor Q chain sourceFloor) < 2) : False := by
  classical
  have hMissing : ∀ p ∈ P, ¬ (p = 31 ∨ p = 8191) := by
    intro p hp
    rintro (rfl | rfl)
    · exact (by decide : ¬ 1073741824 ≤ 31) (hfar 31 hp hNo31)
    · exact (by decide : ¬ 1073741824 ≤ 8191) (hfar 8191 hp hNo8191)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightFor Q chain sourceFloor p ∧ weightFor Q chain sourceFloor p ≤ ratio p := by
    intro p hp
    by_cases hc : p ∈ Q
    · exact hCoreWeights p hc
    · rw [weightFor, if_neg hc, if_neg (hMissing p hp)]
      exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (hP p hp).1.two_le,
        le_rfl⟩
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hWeightStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightFor Q chain sourceFloor c ≠ ratio c → (1 + 1 / (c : ℚ)) * weightFor Q chain sourceFloor p ≤ weightFor Q chain sourceFloor c := by
    intro p hp c hc hd _ hne
    by_cases hcC : c ∈ Q
    · by_cases hpC : p ∈ Q
      · exact hCoreEdges c hcC p hpC hd
      rcases hKnown c hcC with rfl | hOpen | ⟨q, hqC, hqP, hqd⟩
      · exact (h5no p hp hd).elim
      · exact far_step (hFloorGe c hOpen) (hFloor c hOpen p hp hpC hd) (hBd p hp).2
          (hBoundaryWeights c hOpen)
      · have heq := F3 c (hP c hc).1 (hP c hc).2
          (Finset.notMem_singleton.mpr (fun heq => hzP (heq ▸ hc))) p hp q hqP hd hqd
        exact (hpC (heq.symm ▸ hqC)).elim
    · exact (hne (by rw [weightFor, if_neg hcC, if_neg (hMissing c hc)])).elim
  rcases hProduct with hStandard | ⟨exceptions, tail, hTailNonneg, hTail, hExceptions, hRefined⟩
  · exact close_53887_weight_balance hP hK E hm39 he (weightFor Q chain sourceFloor)
      hBd hWeightStep hMersenneWeights hLeafWeights hStandard
  · exact close_53887_weight_balance_with_tail hTailNonneg hTail hP hK E hm39 he
      (weightFor Q chain sourceFloor) hBd hWeightStep hMersenneWeights hExceptions hRefined

private theorem contradiction_from_core_weights {m e : ℕ} {P Q O : Finset ℕ}
    {chain : ℕ → List ℕ} {sourceFloor : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm39 : 39 ≤ m) (he : 32 ≤ e)
    (hfar : ∀ p ∈ P, p ∉ Q → 1073741824 ≤ p)
    (hNo31 : 31 ∉ Q) (hNo8191 : 8191 ∉ Q)
    (hFloorGe : ∀ c ∈ O, 2 ≤ sourceFloor c)
    (hFloor : ∀ c ∈ O, ∀ p ∈ P, p ∉ Q → c ∣ p + 1 → sourceFloor c ≤ p)
    (hCoreWeights : ∀ p ∈ Q,
      1 + 1 / (p : ℚ) ≤ weightFor Q chain sourceFloor p ∧ weightFor Q chain sourceFloor p ≤ ratio p)
    (hCoreEdges : ∀ c ∈ Q, ∀ p ∈ Q, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weightFor Q chain sourceFloor p ≤ weightFor Q chain sourceFloor c)
    (hBoundaryWeights : ∀ c ∈ O,
      (1 + 1 / (c : ℚ)) * ratio (sourceFloor c) ≤ weightFor Q chain sourceFloor c)
    (hKnown : ∀ c ∈ Q, c = 5 ∨ c ∈ O ∨ ∃ p ∈ Q, p ∈ P ∧ c ∣ p + 1)
    (hMersenneWeights : ∀ p ∈ mersenneExceptions, 1 ≤ weightFor Q chain sourceFloor p)
    (hLeafWeights : ∀ p ∈ leafExceptions, 1 ≤ weightFor Q chain sourceFloor p)
    (hProduct : weightProduct (weightFor Q chain sourceFloor) < 2 ∨
      ∃ tail : ℚ, 0 ≤ tail ∧ validLeafTail tail ∧
        weightProductWithTail tail (weightFor Q chain sourceFloor) < 2) : False := by
  refine contradiction_from_core_weights_with_exceptions hP hzP E hm4 hm39 he
    hfar hNo31 hNo8191 hFloorGe hFloor hCoreWeights hCoreEdges hBoundaryWeights
    hKnown hMersenneWeights hLeafWeights ?_
  rcases hProduct with hStandard | ⟨tail, hn, hTail, hLt⟩
  · exact Or.inl hStandard
  · exact Or.inr ⟨leafExceptions, tail, hn, hTail, hLeafWeights, hLt⟩

private theorem known_suppliers_in_P {P Q O : Finset ℕ} (hCore : Q ⊆ P)
    (hKnown : ∀ c ∈ Q, c = 5 ∨ c ∈ O ∨ ∃ p ∈ Q, c ∣ p + 1) :
    ∀ c ∈ Q, c = 5 ∨ c ∈ O ∨ ∃ p ∈ Q, p ∈ P ∧ c ∣ p + 1 := by
  intro c hc
  rcases hKnown c hc with h5 | hOpen | ⟨p, hp, hd⟩
  · exact Or.inl h5
  · exact Or.inr (Or.inl hOpen)
  · exact Or.inr (Or.inr ⟨p, hp, hCore hp, hd⟩)

/-- The enlarged core forces a further simple prime below 2^30. -/
theorem exists_additional_simple_prime_below_2_pow_30 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith4194271Without1048573 ∧ p < 1073741824 := by
  classical
  by_contra hn
  have hfar : ∀ p ∈ P, p ∉ core → 1073741824 ≤ p :=
    fun p hp hnc => not_lt.mp fun h => hn ⟨p, hp, hnc, h⟩
  have hCore := core_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact contradiction_from_core_weights (O := openSources) (chain := coreChain)
    (sourceFloor := fun _ => 1073741824) hP hzP E hm4 ((by decide : 39 ≤ 42).trans hm42) he
    hfar (by decide) (by decide) (fun _ _ => by decide)
    (fun _ _ p hp hn _ => hfar p hp hn)
    core_weights core_edges boundary_weights (known_suppliers_in_P hCore known_or_open)
    mersenne_weights leaf_weights
    (Or.inl weight_product_lt_two)

private def cofactorChoice : Fin 9 → ℕ := ![1, 13567, 53887, 176383, 430783, 524287, 1438207, 3471847, 4194271]

private def candidates : Finset ℕ :=
  {16777183, 33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883}

-- Proper divisors for the composite candidates, indexed by the exponent of 2.
private def candidateDivisors (j c : ℕ) : Array ℕ :=
  match j, c with
  | 0, 0 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 3, 31, 3, 7, 3, 233, 3]
  | 1, 0 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 163, 3, 29, 3, 7, 3, 11]
  | 2, 0 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2999, 3, 0, 3, 7, 3]
  | 3, 0 => #[0, 0, 0, 0, 0, 0, 7, 3, 3061, 3, 0, 3, 7]
  | 4, 0 => #[0, 7, 3, 4481, 3, 0, 3, 7]
  | 5, 0 => #[0, 3]
  | 0, 1 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 5, 3, 331, 3, 5, 3]
  | 1, 1 => #[0, 0, 0, 0, 5, 3, 0, 3, 5, 3, 7]
  | 2, 1 => #[0, 5, 3, 11527, 3]
  | 0, 2 => #[0, 0, 0, 0, 0, 0, 0, 5, 3, 7, 3, 5, 3, 107, 3]
  | 1, 2 => #[0, 0, 1223, 3, 5, 3, 23, 3, 5]
  | 2, 2 => #[0, 5, 3]
  | 0, 3 => #[0, 0, 0, 0, 0, 0, 3, 7, 3, 5, 3, 991, 3]
  | 1, 3 => #[0, 3, 5, 3, 17, 3, 5]
  | 2, 3 => #[0, 41]
  | 0, 4 => #[0, 0, 0, 0, 3, 5, 3, 19, 3, 5, 3, 13]
  | 1, 4 => #[0, 3, 5, 3, 11, 3]
  | 0, 5 => #[0, 0, 0, 0, 3, 0, 3, 5, 3, 7, 3, 5]
  | 1, 5 => #[0, 3, 13, 3, 5, 3]
  | 0, 6 => #[0, 0, 0, 5, 3, 29, 3, 5, 3, 7]
  | 1, 6 => #[0, 3, 0, 3]
  | 0, 7 => #[0, 167, 3, 5, 3, 0, 3, 5, 3]
  | 1, 7 => #[0, 3, 463]
  | 0, 8 => #[0, 7, 3, 0, 3, 229, 3, 7, 3]
  | 1, 8 => #[0, 3, 7]
  | _, _ => #[]

private def checkedCandidate (i : Fin 31) (j : Fin 6) (c : Fin 9) : Bool :=
  let p := 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c - 1
  let d := (candidateDivisors j c).getD i 0
  if 0 < (i : ℕ) ∧ 6759549 ≤ p ∧ p < 1073741824 ∧ p ∉ candidates then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedCandidateRow (i : Fin 31) : Bool :=
  (List.finRange 6).all fun j => (List.finRange 9).all fun c => checkedCandidate i j c

set_option maxRecDepth 16384 in
private theorem candidate_rows (i : Fin 31) : checkedCandidateRow i = true := by
  fin_cases i <;> rfl

private theorem checked_cofactors : ∀ D ∈ openSources.powerset,
    ∏ r ∈ D, r ≤ 536870912 → ∃ c : Fin 9, cofactorChoice c = ∏ r ∈ D, r := by decide +kernel

private theorem checked_prime_candidate (i : Fin 31) (j : Fin 6) (c : Fin 9) (hi : 0 < (i : ℕ))
    {p : ℕ} (hshape : 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c = p + 1)
    (hlo : 6759549 ≤ p) (hhi : p < 1073741824) (hp : p.Prime) : p ∈ candidates := by
  by_contra hn
  have hr := candidate_rows i
  simp only [checkedCandidateRow, List.all_eq_true] at hr
  have hc := hr j (by simp) c (by simp)
  have hguard : 0 < (i : ℕ) ∧ 6759549 ≤ p ∧ p < 1073741824 ∧ p ∉ candidates :=
    ⟨hi, hlo, hhi, hn⟩
  simp only [checkedCandidate, hshape, Nat.add_sub_cancel, if_pos hguard, decide_eq_true_eq] at hc
  exact Nat.not_prime_of_dvd_of_lt hc.2.2 hc.1 hc.2.1 hp

private theorem core_bounded : ∀ p ∈ core, p ≤ 4194271 := by decide +kernel

private theorem prime_candidate_from_core_factors {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hCore : core ⊆ P)
    (hp : p ∈ P) (hlo : 6759549 ≤ p) (hhi : p < 1073741824)
    (hCoreFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 53 → r ∣ p + 1 → r ∈ core) :
    p ∈ candidates := by
  classical
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  let D := (p + 1).primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 53)
  have hD : D ⊆ openSources := by
    intro r hrD
    obtain ⟨hrF, hr2, hr53⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hrPr, hrDiv, _⟩ := Nat.mem_primeFactors.mp hrF
    have hrCore := hCoreFactors r hrPr hr2 hr53 hrDiv
    rcases known_or_open r hrCore with rfl | hOpen | ⟨q, hq, hqd⟩
    · exact (h5no p hp hrDiv).elim
    · exact hOpen
    · have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp q (hCore hq) hrDiv hqd
      have hqBound := core_bounded q hq
      clear * - heq hqBound hlo
      omega
  have hsub : (p + 1).primeFactors ⊆ insert 2 (insert 53 D) := by
    intro r hr
    by_cases hr2 : r = 2
    · simp [hr2]
    by_cases hr53 : r = 53
    · simp [hr53]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_filter.mpr ⟨hr, hr2, hr53⟩))))
  have hp0 : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have heach : ∀ r ∈ D, (p + 1).factorization r = 1 := by
    intro r hrD
    obtain ⟨hrF, hr2, hr53⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hrDiv, _⟩ := Nat.mem_primeFactors.mp hrF
    have hge := (hr.dvd_iff_one_le_factorization hp0).mp hrDiv
    have hlt : (p + 1).factorization r < 2 := by
      by_contra! h
      have hdiv := (hr.pow_dvd_iff_le_factorization hp0).mpr h
      exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp (by simpa only [pow_two] using hdiv)
    clear * - hge hlt
    omega
  have h2D : 2 ∉ insert 53 D := by simp [D]
  have h53D : 53 ∉ D := by simp [D]
  have hprod : ∏ r ∈ D, r ^ (p + 1).factorization r = ∏ r ∈ D, r :=
    Finset.prod_congr rfl (fun r hr => by rw [heach r hr, pow_one])
  have hform :
      2 ^ (p + 1).factorization 2 * 53 ^ (p + 1).factorization 53 * ∏ r ∈ D, r = p + 1 := by
    calc
      _ = ∏ r ∈ insert 2 (insert 53 D), r ^ (p + 1).factorization r := by
        rw [Finset.prod_insert h2D, Finset.prod_insert h53D, ← mul_assoc, hprod]
      _ = ∏ r ∈ (p + 1).primeFactors, r ^ (p + 1).factorization r := by
        symm
        apply Finset.prod_subset hsub
        intro r _ hr
        have hzero : (p + 1).factorization r = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hr
        rw [hzero, pow_zero]
      _ = p + 1 := (Nat.prod_primeFactors_pow_factorization hp0).symm
  have hi1 : 1 ≤ (p + 1).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hp0).mp htwo
  have h2i : 2 ≤ 2 ^ (p + 1).factorization 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hi1
  have h53j : 1 ≤ 53 ^ (p + 1).factorization 53 := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hbound : 2 * (∏ r ∈ D, r) ≤ p + 1 := by
    rw [← hform]
    exact Nat.mul_le_mul (by simpa only [Nat.mul_one] using Nat.mul_le_mul h2i h53j) le_rfl
  have hDsmall : ∏ r ∈ D, r ≤ 536870912 := by clear * - hbound hhi; omega
  obtain ⟨c, hc⟩ := checked_cofactors D (Finset.mem_powerset.mpr hD) hDsmall
  have factor_exp_lt {q b : ℕ} (hq : q.Prime) (hb : 1073741824 < q ^ b) :
      (p + 1).factorization q < b := by
    by_contra! h
    have hdv := (hq.pow_dvd_iff_le_factorization hp0).mpr h
    have hle := Nat.le_of_dvd (Nat.succ_pos p) hdv
    clear * - hle hb hhi
    omega
  let i : Fin 31 := ⟨(p + 1).factorization 2, factor_exp_lt Nat.prime_two (by decide)⟩
  let j : Fin 6 := ⟨(p + 1).factorization 53, factor_exp_lt hz (by decide)⟩
  have hshape : 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c = p + 1 := by
    simpa only [i, j, hc] using hform
  exact checked_prime_candidate i j c hi1 hshape hlo hhi (hP p hp).1

/-- The least simple prime outside the forced core has one of eight values. -/
theorem least_additional_simple_prime_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith4194271Without1048573 ∧
      p ∈ ({16777183, 33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} : Finset ℕ) ∧
      ∀ q ∈ P, q ∉ coreWith4194271Without1048573 → p ≤ q := by
  classical
  obtain ⟨s, hs, hsCore, hsSmall⟩ := exists_additional_simple_prime_below_2_pow_30
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  let T := P \ core
  have hT : T.Nonempty := ⟨s, Finset.mem_sdiff.mpr ⟨hs, hsCore⟩⟩
  let p := T.min' hT
  have hpT : p ∈ T := T.min'_mem hT
  obtain ⟨hp, hpCore⟩ := Finset.mem_sdiff.mp hpT
  have hpMin : ∀ q ∈ P, q ∉ core → p ≤ q :=
    fun q hq hqCore => T.min'_le q (Finset.mem_sdiff.mpr ⟨hq, hqCore⟩)
  have hhi : p < 1073741824 := (hpMin s hs hsCore).trans_lt hsSmall
  have hlo := additional_simple_prime_bound_after_4194271 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 p hp hpCore
  refine ⟨p, hp, hpCore, ?_, hpMin⟩
  change p ∈ candidates
  have hCore := core_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  refine prime_candidate_from_core_factors hP E hm4 hCore hp hlo hhi ?_
  intro r hrPr hr2 hr53 hrDiv
  have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrDiv
  have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hrDiv
  have hrBound := Nat.le_of_dvd (Nat.succ_pos p) h2r
  have hrlt : r < p := by clear * - hrBound hlo; omega
  by_contra hn
  exact (not_le_of_gt hrlt) (hpMin r hrP hn)

private theorem no_small_supplier_of_304899883 {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hsmall : p < 1073741824) : ¬ 304899883 ∣ p + 1 := by
  rintro ⟨k, hk⟩
  have hkpos : 0 < k := by clear * - hk; omega
  have hklt : k < 4 := by clear * - hk hsmall; omega
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hk2 : k = 2 := by clear * - hkpos hklt hEven; omega
  have hpEq : p = 609799765 := by clear * - hk hk2; omega
  exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 609799765) (by decide) (by decide) (hpEq ▸ hp)

private theorem additional_prime_cutoff_outside_candidates {m e A : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : core ⊆ P) (hA : 6759549 ≤ A)
    (hAmong : ∀ p ∈ candidates, A ≤ p → p ∈ S)
    (hNoSupply : ∀ r ∈ S, ∀ p ∈ P, p.Prime → p ≠ 2 → p < 1073741824 → ¬ r ∣ p + 1)
    (hmin : ∀ q ∈ P, q ∉ core ∪ S → A ≤ q) :
    ∀ q ∈ P, q ∉ core ∪ S → 1073741824 ≤ q := by
  classical
  intro q hq hqCore
  by_contra! hqSmall
  let U := P \ (core ∪ S)
  have hU : U.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqCore⟩⟩
  let p := U.min' hU
  obtain ⟨hp, hpBeyond⟩ := Finset.mem_sdiff.mp (U.min'_mem hU)
  have hpMin : ∀ r ∈ P, r ∉ (core ∪ S) → p ≤ r :=
    fun r hr hrBeyond => U.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrBeyond⟩)
  have hpLarge := hmin p hp hpBeyond
  have hpLo : 6759549 ≤ p := hA.trans hpLarge
  have hpSmall := (hpMin q hq hqCore).trans_lt hqSmall
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have hCandidate := prime_candidate_from_core_factors hP E hm4 hCore hp hpLo hpSmall (by
    intro r hrPr hr2 hr53 hrDiv
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrDiv
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hrDiv
    have hrBound := Nat.le_of_dvd (Nat.succ_pos p) h2r
    have hrlt : r < p := by clear * - hrBound hpLo; omega
    by_contra hrCore
    have hrBeyond : r ∉ (core ∪ S) := by
      intro hr
      rcases Finset.mem_union.mp hr with hr | hr
      · exact hrCore hr
      · exact hNoSupply r hr p hp (hP p hp).1 (hP p hp).2 hpSmall hrDiv
    exact (not_le_of_gt hrlt) (hpMin r hrP hrBeyond))
  exact hpBeyond (Finset.mem_union_right core (hAmong p hCandidate hpLarge))

private theorem additional_prime_cutoff_after_candidates {m e A : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : core ⊆ P) (hA : 6759549 ≤ A)
    (hAmong : ∀ p ∈ candidates, A ≤ p → p ∈ S)
    (hNoSupply : ∀ r ∈ S, ∀ p ∈ P, p.Prime → p ≠ 2 → p < 1073741824 → ¬ r ∣ p + 1)
    (hmin : ∀ q ∈ P, q ∉ core → A ≤ q) :
    ∀ q ∈ P, q ∉ core ∪ S → 1073741824 ≤ q :=
  additional_prime_cutoff_outside_candidates hP E hm4 hCore hA hAmong hNoSupply
    (fun q hq hqOut => hmin q hq (fun hc => hqOut (Finset.mem_union_left S hc)))

/-- If 304899883 is the least additional simple prime, every other additional prime is at least 2^30. -/
theorem additional_simple_prime_cutoff_if_304899883_is_least {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith4194271Without1048573 ⊆ P)
    (hmin : ∀ q ∈ P, q ∉ coreWith4194271Without1048573 → 304899883 ≤ q) :
    ∀ q ∈ P, q ∉ insert 304899883 coreWith4194271Without1048573 → 1073741824 ≤ q := by
  have h := additional_prime_cutoff_after_candidates (S := ({304899883} : Finset ℕ))
    hP E hm4 hCore (by decide : 6759549 ≤ 304899883) (by decide +kernel)
    (fun r hr p _ hp hp2 hl => by
      rw [Finset.mem_singleton] at hr
      exact hr.symm ▸ no_small_supplier_of_304899883 hp hp2 hl) hmin
  simpa only [Finset.union_singleton] using h

private abbrev coreWith304899883 := insert 304899883 core

private def chainWith304899883 (p : ℕ) : List ℕ :=
  if p = 1438207 then [1438207, 304899883] else coreChain p

private def floorWith304899883 (p : ℕ) : ℕ :=
  if p = 176383 then 5779718143 else if p = 430783 then 4748951791 else
  if p = 53887 then 1210948663 else 1073741824

private def weightWith304899883 : ℕ → ℚ :=
  weightFor coreWith304899883 chainWith304899883 floorWith304899883

private def openSourcesWith304899883 : Finset ℕ :=
  insert 304899883 (openSources.erase 1438207)

private theorem core_weights_with_304899883 :
    ∀ p ∈ coreWith304899883,
      1 + 1 / (p : ℚ) ≤ weightWith304899883 p ∧ weightWith304899883 p ≤ ratio p := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem core_edges_with_304899883 : ∀ c ∈ coreWith304899883,
    ∀ p ∈ coreWith304899883, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weightWith304899883 p ≤ weightWith304899883 c := by
  decide +kernel

private theorem boundary_weights_with_304899883 : ∀ c ∈ openSourcesWith304899883,
    (1 + 1 / (c : ℚ)) * ratio (floorWith304899883 c) ≤ weightWith304899883 c := by
  decide +kernel

private theorem known_or_open_with_304899883 : ∀ c ∈ coreWith304899883,
    c = 5 ∨ c ∈ openSourcesWith304899883 ∨ ∃ p ∈ coreWith304899883, c ∣ p + 1 := by
  decide +kernel

private theorem mersenne_weights_with_304899883 :
    ∀ p ∈ mersenneExceptions, 1 ≤ weightWith304899883 p := by decide +kernel

private theorem leaf_weights_with_304899883 :
    ∀ p ∈ leafExceptions, 1 ≤ weightWith304899883 p := by decide +kernel

private theorem product_with_304899883_lt_two : weightProduct weightWith304899883 < 2 := by
  decide +kernel

private theorem remote_source_lower_bound {m e c p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hCore : core ⊆ P) (hp : p ∈ P) (hd : c ∣ p + 1) (hfar : 1073741824 ≤ p) :
    floorWith304899883 c ≤ p := by
  have he4 : 4 ≤ e := (by decide : 4 ≤ 32).trans he
  by_cases h176383 : c = 176383
  · subst c
    change 5779718143 ≤ p
    rcases supplier_176383_eq_or_ge_of_mem_430783 hP hzP E hm4 hm he4
      h127 h421 h3391 h6781 h53887 (hCore (by decide : 216991 ∈ core))
      (hCore (by decide : 430783 ∈ core)) (hCore (by decide : 176383 ∈ core)) hp hd with rfl | hlarge
    · rfl
    · exact (by decide : 5779718143 ≤ 7950992873).trans hlarge
  by_cases h430783 : c = 430783
  · subst c
    exact supplier_430783_lower_of_mem_53887 hP hzP E hm4 hm he4
      h127 h421 h3391 h6781 h53887 (hCore (by decide : 430783 ∈ core)) hp hd
  by_cases hc53887 : c = 53887
  · subst c
    change 1210948663 ≤ p
    rcases supplier_53887_cases_of_no_1048573 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with rfl | hlarge
    · rfl
    · exact (by decide : 1210948663 ≤ 1462169857).trans hlarge
  simpa only [floorWith304899883, if_neg h176383, if_neg h430783, if_neg hc53887]
    using hfar

/-- The least additional simple prime cannot be 304899883. -/
theorem not_least_additional_simple_prime_304899883 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hq : 304899883 ∈ P)
    (hmin : ∀ q ∈ P, q ∉ coreWith4194271Without1048573 → 304899883 ≤ q) : False := by
  have hCore := core_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hfar := additional_simple_prime_cutoff_if_304899883_is_least hP E hm4 hCore hmin
  have hQ : coreWith304899883 ⊆ P := Finset.insert_subset hq hCore
  have he4 : 4 ≤ e := (by decide : 4 ≤ 32).trans he
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm he4
    h127 h421 h3391 h6781 h53887
  have hFloor : ∀ c ∈ openSourcesWith304899883, ∀ p ∈ P, p ∉ coreWith304899883 →
      c ∣ p + 1 → floorWith304899883 c ≤ p :=
    fun _ _ p hp hpCore hd => remote_source_lower_bound hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hCore hp hd (hfar p hp hpCore)
  exact contradiction_from_core_weights (O := openSourcesWith304899883)
    (chain := chainWith304899883) (sourceFloor := floorWith304899883)
    hP hzP E hm4 ((by decide : 39 ≤ 42).trans hm42) he
    hfar (by decide) (by decide) (by decide +kernel) hFloor
    core_weights_with_304899883 core_edges_with_304899883 boundary_weights_with_304899883
    (known_suppliers_in_P hQ known_or_open_with_304899883)
    mersenne_weights_with_304899883 leaf_weights_with_304899883
    (Or.inl product_with_304899883_lt_two)

/-- The least additional simple prime is among seven values. -/
theorem least_additional_simple_prime_seven_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith4194271Without1048573 ∧
      p ∈ ({16777183, 33554167, 46019263, 92045311, 111099103, 152450047, 252495391} :
        Finset ℕ) ∧
      ∀ q ∈ P, q ∉ coreWith4194271Without1048573 → p ≤ q := by
  obtain ⟨p, hp, hpCore, hpCases, hpMin⟩ := least_additional_simple_prime_cases
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hpNe : p ≠ 304899883 := by
    rintro rfl
    exact not_least_additional_simple_prime_304899883 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hpMin
  have hPrune : ∀ q ∈ candidates, q ≠ 304899883 →
      q ∈ ({16777183, 33554167, 46019263, 92045311, 111099103, 152450047, 252495391} :
        Finset ℕ) := by decide +kernel
  exact ⟨p, hp, hpCore, hPrune p hpCases hpNe, hpMin⟩

private def largestCandidates : Finset ℕ := {152450047, 252495391, 304899883}

private theorem no_small_supplier_of_largest_candidates :
    ∀ r ∈ largestCandidates, ∀ p : ℕ, p.Prime → p ≠ 2 → p < 1073741824 → ¬ r ∣ p + 1 := by
  intro r hr p hp hp2 hpLt
  simp only [largestCandidates, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · rintro ⟨k, hk⟩
    have hkpos : 0 < k := by clear * - hk; omega
    have hklt : k < 8 := by clear * - hk hpLt; omega
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
    have hEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
    rcases (show k = 2 ∨ k = 4 ∨ k = 6 by clear * - hkpos hklt hEven; omega) with h | h | h
    · have hEq : p = 304900093 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 409 ∣ 304900093) (by decide) (by decide) (hEq ▸ hp)
    · have hEq : p = 609800187 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 609800187) (by decide) (by decide) (hEq ▸ hp)
    · have hEq : p = 914700281 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 914700281) (by decide) (by decide) (hEq ▸ hp)
  · rintro ⟨k, hk⟩
    have hkpos : 0 < k := by clear * - hk; omega
    have hklt : k < 5 := by clear * - hk hpLt; omega
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
    have hEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
    rcases (show k = 2 ∨ k = 4 by clear * - hkpos hklt hEven; omega) with h | h
    · have hEq : p = 504990781 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 2053 ∣ 504990781) (by decide) (by decide) (hEq ▸ hp)
    · have hEq : p = 1009981563 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1009981563) (by decide) (by decide) (hEq ▸ hp)
  · exact no_small_supplier_of_304899883 hp hp2 hpLt

private abbrev coreWithLargestCandidates := core ∪ largestCandidates
private def openSourcesWithLargestCandidates : Finset ℕ := openSources ∪ largestCandidates
private def weightWithLargestCandidates : ℕ → ℚ :=
  weightFor coreWithLargestCandidates chainWith304899883 floorWith304899883

private theorem core_weights_with_largest_candidates :
    ∀ p ∈ coreWithLargestCandidates,
      1 + 1 / (p : ℚ) ≤ weightWithLargestCandidates p ∧ weightWithLargestCandidates p ≤ ratio p := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem core_edges_with_largest_candidates : ∀ c ∈ coreWithLargestCandidates,
    ∀ p ∈ coreWithLargestCandidates, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weightWithLargestCandidates p ≤ weightWithLargestCandidates c := by
  decide +kernel

private theorem boundary_weights_with_largest_candidates : ∀ c ∈ openSourcesWithLargestCandidates,
    (1 + 1 / (c : ℚ)) * ratio (floorWith304899883 c) ≤ weightWithLargestCandidates c := by
  decide +kernel

private theorem known_or_open_with_largest_candidates {P : Finset ℕ} (hCore : core ⊆ P) :
    ∀ c ∈ coreWithLargestCandidates,
      c = 5 ∨ c ∈ openSourcesWithLargestCandidates ∨ ∃ p ∈ coreWithLargestCandidates, p ∈ P ∧ c ∣ p + 1 := by
  intro c hc
  rcases Finset.mem_union.mp hc with hc | hc
  · rcases known_or_open c hc with h5 | hOpen | ⟨q, hq, hd⟩
    · exact Or.inl h5
    · exact Or.inr (Or.inl (Finset.mem_union_left _ hOpen))
    · exact Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hCore hq, hd⟩)
  · exact Or.inr (Or.inl (Finset.mem_union_right _ hc))

/-- The least additional simple prime is below 152450047. -/
theorem exists_additional_simple_prime_below_152450047 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith4194271Without1048573 ∧ p < 152450047 := by
  by_contra hn
  have hmin : ∀ p ∈ P, p ∉ core → 152450047 ≤ p :=
    fun p hp hpCore => not_lt.mp (fun hlt => hn ⟨p, hp, hpCore, hlt⟩)
  have hCore := core_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hfar := additional_prime_cutoff_after_candidates (S := largestCandidates) hP E hm4 hCore
    (by decide : 6759549 ≤ 152450047) (by decide +kernel)
    (fun r hr p _ => no_small_supplier_of_largest_candidates r hr p) hmin
  have hFloor : ∀ c ∈ openSourcesWithLargestCandidates, ∀ p ∈ P, p ∉ coreWithLargestCandidates →
      c ∣ p + 1 → floorWith304899883 c ≤ p :=
    fun _ _ p hp hpCore hd => remote_source_lower_bound hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hCore hp hd (hfar p hp hpCore)
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact contradiction_from_core_weights (O := openSourcesWithLargestCandidates)
    (chain := chainWith304899883) (sourceFloor := floorWith304899883)
    hP hzP E hm4 ((by decide : 39 ≤ 42).trans hm42) he
    hfar (by decide) (by decide) (by decide +kernel) hFloor
    core_weights_with_largest_candidates core_edges_with_largest_candidates
    boundary_weights_with_largest_candidates (known_or_open_with_largest_candidates hCore)
    (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

/-- The least additional simple prime has one of five values. -/
theorem least_additional_simple_prime_five_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith4194271Without1048573 ∧
      p ∈ ({16777183, 33554167, 46019263, 92045311, 111099103} : Finset ℕ) ∧
      ∀ q ∈ P, q ∉ coreWith4194271Without1048573 → p ≤ q := by
  obtain ⟨p, hp, hpCore, hpCases, hpMin⟩ := least_additional_simple_prime_cases
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  obtain ⟨q, hq, hqCore, hqLt⟩ := exists_additional_simple_prime_below_152450047
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hpLt := (hpMin q hq hqCore).trans_lt hqLt
  have hPrune : ∀ p ∈ candidates, p < 152450047 →
      p ∈ ({16777183, 33554167, 46019263, 92045311, 111099103} : Finset ℕ) := by decide +kernel
  exact ⟨p, hp, hpCore, hPrune p hpCases hpLt, hpMin⟩

private def fiveLargestCandidates : Finset ℕ := insert 92045311 (insert 111099103 largestCandidates)

private theorem no_small_supplier_of_five_largest_candidates :
    ∀ r ∈ fiveLargestCandidates, ∀ p : ℕ, p.Prime → p ≠ 2 → p < 1073741824 → ¬ r ∣ p + 1 := by
  intro r hr p hp hp2 hpLt
  simp only [fiveLargestCandidates, Finset.mem_insert] at hr
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  rcases hr with rfl | rfl | hr
  · rintro ⟨k, hk⟩
    have hkpos : 0 < k := by clear * - hk; omega
    have hklt : k < 12 := by clear * - hk hpLt; omega
    have hEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
    rcases (show k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 by clear * - hkpos hklt hEven; omega) with h | h | h | h | h
    · have hpEq : p = 184090621 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 184090621) (by decide) (by decide) (hpEq ▸ hp)
    · have hpEq : p = 368181243 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 368181243) (by decide) (by decide) (hpEq ▸ hp)
    · have hpEq : p = 552271865 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 552271865) (by decide) (by decide) (hpEq ▸ hp)
    · have hpEq : p = 736362487 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 736362487) (by decide) (by decide) (hpEq ▸ hp)
    · have hpEq : p = 920453109 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 920453109) (by decide) (by decide) (hpEq ▸ hp)
  · rintro ⟨k, hk⟩
    have hkpos : 0 < k := by clear * - hk; omega
    have hklt : k < 10 := by clear * - hk hpLt; omega
    have hEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
    rcases (show k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 by clear * - hkpos hklt hEven; omega) with h | h | h | h
    · have hpEq : p = 222198205 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 222198205) (by decide) (by decide) (hpEq ▸ hp)
    · have hpEq : p = 444396411 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 444396411) (by decide) (by decide) (hpEq ▸ hp)
    · have hpEq : p = 666594617 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 666594617) (by decide) (by decide) (hpEq ▸ hp)
    · have hpEq : p = 888792823 := by clear * - hk h; omega
      exact Nat.not_prime_of_dvd_of_lt (by decide : 1291 ∣ 888792823) (by decide) (by decide) (hpEq ▸ hp)
  · exact no_small_supplier_of_largest_candidates r hr p hp hp2 hpLt

private def chainWithFiveLargestCandidates (p : ℕ) : List ℕ :=
  let chain := chainWith304899883 p
  if chain.getLastD p = 3471847 then chain ++ [111099103] else chain

private abbrev coreWithFiveLargestCandidates := core ∪ fiveLargestCandidates
private def openSourcesWithFiveLargestCandidates : Finset ℕ := openSources ∪ fiveLargestCandidates
private def weightWithFiveLargestCandidates : ℕ → ℚ :=
  weightFor coreWithFiveLargestCandidates chainWithFiveLargestCandidates floorWith304899883

private theorem core_weights_with_five_largest_candidates :
    ∀ p ∈ coreWithFiveLargestCandidates,
      1 + 1 / (p : ℚ) ≤ weightWithFiveLargestCandidates p ∧ weightWithFiveLargestCandidates p ≤ ratio p := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem core_edges_with_five_largest_candidates : ∀ c ∈ coreWithFiveLargestCandidates,
    ∀ p ∈ coreWithFiveLargestCandidates, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weightWithFiveLargestCandidates p ≤ weightWithFiveLargestCandidates c := by
  decide +kernel

private theorem boundary_weights_with_five_largest_candidates : ∀ c ∈ openSourcesWithFiveLargestCandidates,
    (1 + 1 / (c : ℚ)) * ratio (floorWith304899883 c) ≤ weightWithFiveLargestCandidates c := by
  decide +kernel

private theorem known_or_open_with_five_largest_candidates {P : Finset ℕ} (hCore : core ⊆ P) :
    ∀ c ∈ coreWithFiveLargestCandidates,
      c = 5 ∨ c ∈ openSourcesWithFiveLargestCandidates ∨ ∃ p ∈ coreWithFiveLargestCandidates, p ∈ P ∧ c ∣ p + 1 := by
  intro c hc
  rcases Finset.mem_union.mp hc with hc | hc
  · rcases known_or_open c hc with h5 | hOpen | ⟨q, hq, hd⟩
    · exact Or.inl h5
    · exact Or.inr (Or.inl (Finset.mem_union_left _ hOpen))
    · exact Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hCore hq, hd⟩)
  · exact Or.inr (Or.inl (Finset.mem_union_right _ hc))

/-- The least additional simple prime is below 92045311. -/
theorem exists_additional_simple_prime_below_92045311 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith4194271Without1048573 ∧ p < 92045311 := by
  by_contra hn
  have hmin : ∀ p ∈ P, p ∉ core → 92045311 ≤ p :=
    fun p hp hpCore => not_lt.mp (fun hlt => hn ⟨p, hp, hpCore, hlt⟩)
  have hCore := core_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hfar := additional_prime_cutoff_after_candidates (S := fiveLargestCandidates) hP E hm4 hCore
    (by decide : 6759549 ≤ 92045311) (by decide +kernel)
    (fun r hr p _ => no_small_supplier_of_five_largest_candidates r hr p) hmin
  have hFloor : ∀ c ∈ openSourcesWithFiveLargestCandidates, ∀ p ∈ P, p ∉ coreWithFiveLargestCandidates →
      c ∣ p + 1 → floorWith304899883 c ≤ p :=
    fun _ _ p hp hpCore hd => remote_source_lower_bound hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hCore hp hd (hfar p hp hpCore)
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact contradiction_from_core_weights (O := openSourcesWithFiveLargestCandidates)
    (chain := chainWithFiveLargestCandidates) (sourceFloor := floorWith304899883)
    hP hzP E hm4 ((by decide : 39 ≤ 42).trans hm42) he
    hfar (by decide) (by decide) (by decide +kernel) hFloor
    core_weights_with_five_largest_candidates core_edges_with_five_largest_candidates
    boundary_weights_with_five_largest_candidates (known_or_open_with_five_largest_candidates hCore)
    (by decide +kernel) (by decide +kernel)
    (Or.inr ⟨leafTailRefined, by decide +kernel, fun _ => leaf_tail_refined_bound, by decide +kernel⟩)

/-- The least additional simple prime has one of three values. -/
theorem least_additional_simple_prime_three_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith4194271Without1048573 ∧
      p ∈ ({16777183, 33554167, 46019263} : Finset ℕ) ∧
      ∀ q ∈ P, q ∉ coreWith4194271Without1048573 → p ≤ q := by
  obtain ⟨p, hp, hpCore, hpCases, hpMin⟩ := least_additional_simple_prime_cases
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  obtain ⟨q, hq, hqCore, hqLt⟩ := exists_additional_simple_prime_below_92045311
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hpLt := (hpMin q hq hqCore).trans_lt hqLt
  have hPrune : ∀ p ∈ candidates, p < 92045311 →
      p ∈ ({16777183, 33554167, 46019263} : Finset ℕ) := by decide +kernel
  exact ⟨p, hp, hpCore, hPrune p hpCases hpLt, hpMin⟩

-- Proper divisors for the candidate successors that survive the parity and modulo-5 checks.
private def successorDivisors46019263 : Array ℕ := #[0, 0, 5, 0, 3, 0, 139, 0, 2459, 0, 0, 0, 5, 0, 11, 0, 3, 0, 1487, 0, 0, 0, 3, 0]

private theorem successor_divisor_46019263 (k : Fin 24) (hpos : 0 < (k : ℕ))
    (heven : 2 ∣ (k : ℕ)) (hn5 : ¬ 5 ∣ (k : ℕ)) :
    let p := 46019263 * (k : ℕ) - 1
    let d := successorDivisors46019263.getD k 0
    1 < d ∧ d < p ∧ d ∣ p := by
  have htable : ∀ t : Fin 24, 0 < (t : ℕ) → 2 ∣ (t : ℕ) → (¬ 5 ∣ (t : ℕ)) →
      let p := 46019263 * (t : ℕ) - 1
      let d := successorDivisors46019263.getD t 0
      1 < d ∧ d < p ∧ d ∣ p := by decide +kernel
  exact htable k hpos heven hn5

private theorem no_small_supplier_of_46019263 {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hsmall : p < 1073741824)
    (hn5 : ¬ 5 ∣ p + 1) : ¬ 46019263 ∣ p + 1 := by
  rintro ⟨k, hk⟩
  have hkpos : 0 < k := by clear * - hk; omega
  have hklt : k < 24 := by clear * - hk hsmall; omega
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have heven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hk5 : ¬ 5 ∣ k := fun hd => hn5 (hk.symm ▸ hd.mul_left 46019263)
  have h := successor_divisor_46019263 ⟨k, hklt⟩ hkpos heven hk5
  have hpEq : p = 46019263 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  exact Nat.not_prime_of_dvd_of_lt h.2.2 h.1 h.2.1 (hpEq ▸ hp)

private def sixLargestCandidates : Finset ℕ := insert 46019263 fiveLargestCandidates

private def chainWithSixLargestCandidates (p : ℕ) : List ℕ :=
  if p = 13567 then [13567, 46019263] else chainWithFiveLargestCandidates p

/-- If the least additional simple prime is at least 46019263, every additional prime
    outside the six remaining candidates is at least 2^30. -/
theorem additional_simple_prime_cutoff_if_min_ge_46019263 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith4194271Without1048573 ⊆ P)
    (hmin : ∀ q ∈ P, q ∉ coreWith4194271Without1048573 → 46019263 ≤ q) :
    ∀ q ∈ P, q ∉ coreWith4194271Without1048573 ∪
      ({46019263, 92045311, 111099103, 152450047, 252495391, 304899883} : Finset ℕ) →
      1073741824 ≤ q := by
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by norm_num : Nat.Prime 53) (by decide) E hm4
  refine additional_prime_cutoff_after_candidates (S := sixLargestCandidates)
    hP E hm4 hCore (by decide : 6759549 ≤ 46019263) (by decide +kernel) ?_ hmin
  intro r hr p hp hpPrime hp2 hpLt
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact no_small_supplier_of_46019263 hpPrime hp2 hpLt (h5no p hp)
  · exact no_small_supplier_of_five_largest_candidates r hr p hpPrime hp2 hpLt

private abbrev coreWithSixLargestCandidates := core ∪ sixLargestCandidates
private def openSourcesWithSixLargestCandidates : Finset ℕ := openSources ∪ sixLargestCandidates
private def weightWithSixLargestCandidates : ℕ → ℚ :=
  weightFor coreWithSixLargestCandidates chainWithSixLargestCandidates floorWith304899883

private theorem core_weights_with_six_largest_candidates :
    ∀ p ∈ coreWithSixLargestCandidates,
      1 + 1 / (p : ℚ) ≤ weightWithSixLargestCandidates p ∧ weightWithSixLargestCandidates p ≤ ratio p := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem core_edges_with_six_largest_candidates : ∀ c ∈ coreWithSixLargestCandidates,
    ∀ p ∈ coreWithSixLargestCandidates, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weightWithSixLargestCandidates p ≤ weightWithSixLargestCandidates c := by
  decide +kernel

private theorem boundary_weights_with_six_largest_candidates : ∀ c ∈ openSourcesWithSixLargestCandidates,
    (1 + 1 / (c : ℚ)) * ratio (floorWith304899883 c) ≤ weightWithSixLargestCandidates c := by
  decide +kernel

private theorem known_or_open_with_six_largest_candidates {P : Finset ℕ} (hCore : core ⊆ P) :
    ∀ c ∈ coreWithSixLargestCandidates,
      c = 5 ∨ c ∈ openSourcesWithSixLargestCandidates ∨ ∃ p ∈ coreWithSixLargestCandidates, p ∈ P ∧ c ∣ p + 1 := by
  intro c hc
  rcases Finset.mem_union.mp hc with hc | hc
  · rcases known_or_open c hc with h5 | hOpen | ⟨q, hq, hd⟩
    · exact Or.inl h5
    · exact Or.inr (Or.inl (Finset.mem_union_left _ hOpen))
    · exact Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hCore hq, hd⟩)
  · exact Or.inr (Or.inl (Finset.mem_union_right _ hc))

/-- The least additional simple prime is below 46019263. -/
theorem exists_additional_simple_prime_below_46019263 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith4194271Without1048573 ∧ p < 46019263 := by
  by_contra hn
  have hmin : ∀ p ∈ P, p ∉ core → 46019263 ≤ p :=
    fun p hp hpCore => not_lt.mp (fun hlt => hn ⟨p, hp, hpCore, hlt⟩)
  have hCore := core_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hfar := additional_simple_prime_cutoff_if_min_ge_46019263 hP E hm4 hCore hmin
  have hFloor : ∀ c ∈ openSourcesWithSixLargestCandidates, ∀ p ∈ P, p ∉ coreWithSixLargestCandidates →
      c ∣ p + 1 → floorWith304899883 c ≤ p :=
    fun _ _ p hp hpCore hd => remote_source_lower_bound hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hCore hp hd (hfar p hp hpCore)
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact contradiction_from_core_weights (O := openSourcesWithSixLargestCandidates)
    (chain := chainWithSixLargestCandidates) (sourceFloor := floorWith304899883)
    hP hzP E hm4 ((by decide : 39 ≤ 42).trans hm42) he
    hfar (by decide) (by decide) (by decide +kernel) hFloor
    core_weights_with_six_largest_candidates core_edges_with_six_largest_candidates
    boundary_weights_with_six_largest_candidates (known_or_open_with_six_largest_candidates hCore)
    (by decide +kernel) (by decide +kernel)
    (Or.inr ⟨leafTailRefined, by decide +kernel, fun _ => leaf_tail_refined_bound, by decide +kernel⟩)

/-- The least additional simple prime has one of two values. -/
theorem least_additional_simple_prime_two_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith4194271Without1048573 ∧
      p ∈ ({16777183, 33554167} : Finset ℕ) ∧
      ∀ q ∈ P, q ∉ coreWith4194271Without1048573 → p ≤ q := by
  obtain ⟨p, hp, hpCore, hpCases, hpMin⟩ := least_additional_simple_prime_cases
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  obtain ⟨q, hq, hqCore, hqLt⟩ := exists_additional_simple_prime_below_46019263
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hpLt := (hpMin q hq hqCore).trans_lt hqLt
  have hPrune : ∀ p ∈ candidates, p < 46019263 →
      p ∈ ({16777183, 33554167} : Finset ℕ) := by decide +kernel
  exact ⟨p, hp, hpCore, hPrune p hpCases hpLt, hpMin⟩

/-- The least additional odd simple prime divisor of the original integer is one of two values. -/
theorem large_h2_least_additional_simple_prime_two_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ coreWith4194271Without1048573 ∧
      p ∈ ({16777183, 33554167} :
        Finset ℕ) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 →
        q ∉ coreWith4194271Without1048573 → p ≤ q := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 53)
  have dvd_of_mem {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53With421.divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd (by norm_num) (by decide) (by decide) hd6781
  have h53887 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (large_h2_divisor_53887_of_mem_6781 h hS he h4 ha hd3391 hd6781)
  have hePos : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le hePos) (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨p, hp, hpCore, hpOptions, hpMin⟩ := least_additional_simple_prime_two_cases hP hzP E
    h4 (Nat.succ_le_of_lt ha) he32 h127 h421 h3391 h6781 h53887
    (fun hp => hn107773 (dvd_of_mem hp)) (fun hp => hn1048573 (dvd_of_mem hp))
  have hpSimple : ¬ p ^ 2 ∣ n := by
    intro ht
    exact hzP (((hS p).mp ⟨(hP p hp).1, (hP p hp).2, ht⟩) ▸ hp)
  exact ⟨p, (hP p hp).1, dvd_of_mem hp, hpSimple, hpCore, hpOptions,
    fun _ hq hd hq2 hq53 hqCore => hpMin _ (mem_of_dvd hq hq2 hq53 hd) hqCore⟩

/-- The three-value bound follows from the two-value refinement. -/
theorem large_h2_least_additional_simple_prime_three_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ coreWith4194271Without1048573 ∧
      p ∈ ({16777183, 33554167, 46019263} :
        Finset ℕ) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 →
        q ∉ coreWith4194271Without1048573 → p ≤ q := by
  obtain ⟨p, hp, hd, hs, hCore, hCases, hMin⟩ := large_h2_least_additional_simple_prime_two_cases
    h hS he h4 ha hd3391 hd6781 hn107773 hn1048573
  have hSub : ({16777183, 33554167} : Finset ℕ) ⊆
      ({16777183, 33554167, 46019263} : Finset ℕ) := by decide +kernel
  exact ⟨p, hp, hd, hs, hCore, hSub hCases, hMin⟩

/-- The five-value bound follows from the three-value refinement. -/
theorem large_h2_least_additional_simple_prime_five_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ coreWith4194271Without1048573 ∧
      p ∈ ({16777183, 33554167, 46019263, 92045311, 111099103} :
        Finset ℕ) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 →
        q ∉ coreWith4194271Without1048573 → p ≤ q := by
  obtain ⟨p, hp, hd, hs, hCore, hCases, hMin⟩ := large_h2_least_additional_simple_prime_three_cases
    h hS he h4 ha hd3391 hd6781 hn107773 hn1048573
  have hSub : ({16777183, 33554167, 46019263} : Finset ℕ) ⊆
      ({16777183, 33554167, 46019263, 92045311, 111099103} : Finset ℕ) := by decide +kernel
  exact ⟨p, hp, hd, hs, hCore, hSub hCases, hMin⟩

/-- The original eight-value bound follows from the five-value refinement. -/
theorem large_h2_least_additional_simple_prime_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ coreWith4194271Without1048573 ∧
      p ∈ ({16777183, 33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} :
        Finset ℕ) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 →
        q ∉ coreWith4194271Without1048573 → p ≤ q := by
  obtain ⟨p, hp, hd, hs, hCore, hCases, hMin⟩ := large_h2_least_additional_simple_prime_five_cases
    h hS he h4 ha hd3391 hd6781 hn107773 hn1048573
  have hSub : ({16777183, 33554167, 46019263, 92045311, 111099103} : Finset ℕ) ⊆ candidates := by
    decide +kernel
  exact ⟨p, hp, hd, hs, hCore, hSub hCases, hMin⟩

end OMA.Erdos1052Z53With421.Branch6781
