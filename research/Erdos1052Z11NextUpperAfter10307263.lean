import Erdos1052Z11DivisorsAt10307263
import Erdos1052Z11FineLeavesExtended77948683
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NextUpperAfter10307263

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

private def remainingSources : Finset ℕ :=
  {1933, 228223, 493567, 1048573, 1331923, 2704591, 7496191, 10307263}

private def fixedSupplier : ℕ → ℕ
  | 3 => 5
  | 31 => 61
  | 7 => 223
  | 223 => 1783
  | 1783 => 228223
  | 43 => 30271
  | 30271 => 1331923
  | 127 => 2704591
  | 241 => 493567
  | 967 => 1933
  | 524287 => 1048573
  | _ => 0

private def chain : ℕ → List ℕ
  | 3 => [3, 5]
  | 31 => [31, 61]
  | 7 => [7, 223, 1783, 228223]
  | 223 => [223, 1783, 228223]
  | 1783 => [1783, 228223]
  | 43 => [43, 30271, 1331923]
  | 30271 => [30271, 1331923]
  | 127 => [127, 2704591]
  | 241 => [241, 493567]
  | 967 => [967, 1933]
  | 524287 => [524287, 1048573]
  | p => [p]

private def weight (N p : ℕ) : ℚ :=
  if p ∈ coreWith103 then
    ((chain p).map W).prod *
      if (chain p).getLastD 0 ∈ remainingSources then B N else 1
  else B p

private def CheckedWeights (N : ℕ) : Prop :=
  (∀ c ∈ coreWith103, W c ≤ weight N c ∧ weight N c ≤ B c) ∧
  (∀ c ∈ coreWith103,
    c = 5 ∨ c = 61 ∨
    (c ∈ remainingSources ∧ W c * B N ≤ weight N c) ∨
    (fixedSupplier c ∈ coreWith103 ∧ c ∣ fixedSupplier c + 1 ∧
      W c * weight N (fixedSupplier c) ≤ weight N c))

private theorem no_fixed_source : ∀ c ∈ remainingSources, ∀ p ∈ coreWith103, ¬ c ∣ p + 1 := by
  decide +kernel

private theorem weight_bounds {N p : ℕ} (hChecked : CheckedWeights N) (hp : 2 ≤ p) :
    W p ≤ weight N p ∧ weight N p ≤ B p := by
  by_cases hcore : p ∈ coreWith103
  · exact hChecked.1 p hcore
  · rw [weight, if_neg hcore]
    exact ⟨one_add_le_B hp, le_rfl⟩

private def omitted : Finset ℕ := {8191, 5323, 117127, 131071, 77948683}

private def leafWeight (N p : ℕ) : ℚ := if p ∈ omitted then 1 else weight N p

private theorem leafWeight_one {N p : ℕ} (hChecked : CheckedWeights N) (hp : 2 ≤ p) :
    1 ≤ leafWeight N p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds hChecked hp).1

private def zBudget (T : ℚ) (β : ℕ → ℚ) : ℚ :=
  ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * T) * β 7496191 * β 77948683

private def leafCap (N : ℕ) (T : ℚ) : ℚ :=
  let β := leafWeight N
  ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
    (1073741824 / 1073741822)) * zBudget T β

private def CheckedLeaves (N : ℕ) (T : ℚ) : Prop :=
  ∀ (β : ℕ → ℚ) (L : Finset ℕ),
    (∀ p ∈ L, p.Prime ∧ p ≠ 2) →
    (∀ p ∈ L, 11 ∣ p + 1 ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q = 11) →
    (∀ p ∈ L, 1 ≤ β p ∧ β p ≤ B p) →
    (∀ p ∈ L, p ∉ coreWith103 → N ≤ p) →
    1 ≤ β 43 → 1 ≤ β 241 → 1 ≤ β 967 → 1 ≤ β 5323 → 1 ≤ β 117127 →
    1 ≤ β 10307263 → 1 ≤ β 7496191 → 1 ≤ β 77948683 →
    ∏ p ∈ L, β p ≤ zBudget T β

private theorem impossible_all_further_far {N m e : ℕ} {T : ℚ} {P : Finset ℕ}
    (hN : 77948683 < N) (hChecked : CheckedWeights N) (hLeaves : CheckedLeaves N T)
    (hCap : (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) * leafCap N T < 2)
    (hZPos : 0 ≤ zBudget T (leafWeight N))
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith103 → N ≤ p) : False := by
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, F4, _, _, _, F8⟩ := facts hP hK E
  have h5d : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h61d := sixty_one_dvd_eleven_pow_add_one he4
  have h11 : 11 ∉ P := by
    intro hp
    have h3 := (setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4).2.2.2
    exact (by decide : (11 : ℕ) ≠ 5) (h3 11 hp (by decide))
  have hsubset := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q + 1) hC
  have hTwo : 2 ^ 99 ∣ ∏ q ∈ coreWith103, (q + 1) := by decide +kernel
  have hEleven : 11 ^ 19 ∣ ∏ q ∈ coreWith103, (q + 1) := by decide +kernel
  obtain ⟨hm, he⟩ := valuation_lower_bounds_of_balance hP E h11
    (hTwo.trans hsubset) (hEleven.trans hsubset)
  have hN2 : 2 ≤ N := (by decide : 2 ≤ 77948683).trans (Nat.le_of_lt hN)
  have hBound (p : ℕ) (hp : p ∈ P) : W p ≤ weight N p ∧ weight N p ≤ B p :=
    weight_bounds hChecked (hP p hp).1.two_le
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight N c ≠ B c → W c * weight N p ≤ weight N c := by
    intro p hp c hc hd _ hne
    have hcCore : c ∈ coreWith103 := by
      by_contra hout
      exact hne (by simp only [weight, if_neg hout])
    have hc11 : c ∉ ({11} : Finset ℕ) := by
      intro hh
      exact h11 (Finset.mem_singleton.mp hh ▸ hc)
    rcases hChecked.2 c hcCore with rfl | rfl | ⟨hremain, hcap⟩ | ⟨hs, hsd, hcap⟩
    · exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    · have hpOut : p ∉ coreWith103 := fun h => no_fixed_source c hremain p h hd
      have hpN := hFar p hp hpOut
      have hpBound := (hBound p hp).2.trans (B_anti hN2 hpN)
      exact (mul_le_mul_of_nonneg_left hpBound (zero_le_one.trans (weight_one c))).trans hcap
    · have eq := F3 c (hP c hc).1 (hP c hc).2 hc11 p hp (fixedSupplier c) (hC hs) hd hsd
      exact eq.symm ▸ hcap
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight N) hBound hStep
  have hOmit : ∀ p ∈ omitted, p ≤ 77948683 ∧ p ∉ coreWith103 := by decide
  have hNotOmitted (p : ℕ) (hp : p ∈ P) : p ∉ omitted := by
    intro hh
    obtain ⟨hle, hout⟩ := hOmit p hh
    exact (not_le_of_gt (hle.trans_lt hN)) (hFar p hp hout)
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight N p = weight N p := by
    simp only [leafWeight, if_neg (hNotOmitted p (hLP hp))]
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hβ (p : ℕ) (hp : p ∈ L) : 1 ≤ leafWeight N p ∧ leafWeight N p ≤ B p :=
    ⟨leafWeight_one hChecked (hLp p hp).1.two_le, by
      rw [hLeafEq p hp]
      exact (hBound p (hLP hp)).2⟩
  have hM := mersenne_product_with524287 (leafWeight N) (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have eq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (eq ▸ hqd)))
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => leafWeight_one hChecked (p := p) hp)
  have hZ := hLeaves (leafWeight N) Z
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => hFar p (hLP (Finset.mem_filter.mp hp).1))
    (leafWeight_one hChecked (by decide)) (leafWeight_one hChecked (by decide))
    (leafWeight_one hChecked (by decide)) (leafWeight_one hChecked (by decide))
    (leafWeight_one hChecked (by decide)) (leafWeight_one hChecked (by decide))
    (leafWeight_one hChecked (by decide)) (leafWeight_one hChecked (by decide))
  have hsplit : ∏ p ∈ L, leafWeight N p =
      (∏ p ∈ M, leafWeight N p) * ∏ p ∈ Z, leafWeight N p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) (leafWeight N)
  have hconvert : ∏ p ∈ L, weight N p = ∏ p ∈ L, leafWeight N p :=
    Finset.prod_congr rfl (fun p hp => (hLeafEq p hp).symm)
  have htot : ∏ p ∈ L, weight N p ≤ leafCap N T := by
    rw [hconvert, hsplit]
    have hNonnegM : 0 ≤ ∏ p ∈ M, leafWeight N p :=
      Finset.prod_nonneg fun p hp => zero_le_one.trans (hβ p (Finset.mem_filter.mp hp).1).1
    exact (mul_le_mul_of_nonneg_left hZ hNonnegM).trans (mul_le_mul_of_nonneg_right hM hZPos)
  have hratio : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    rw [add_div, div_self (by positivity : (11 : ℚ) ^ e ≠ 0)]
    exact add_comm _ _
  rw [hratio] at hmain
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 99 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 19 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans ((weight_one p).trans (hBound p (hLP hp)).1))
    (by positivity)
  exact (not_lt_of_ge (hmain.trans hcap)) hCap

private theorem checked_weights_wide : CheckedWeights 2100000000 := by
  unfold CheckedWeights
  decide +kernel

private theorem checked_leaves_wide :
    CheckedLeaves 2100000000 OMA.Erdos1052Z11FineLeavesExtended77948683.tailBound := by
  intro β L hLp hform hβ _ h43 h241 h967 h5323 h117127 h10307263 h7496191 h77948683
  exact OMA.Erdos1052Z11FineLeavesExtended77948683.leaf_product β hLp hform hβ
    h43 h241 h967 h5323 h117127 h10307263 h7496191 h77948683

/-- The 21-prime core requires a further simple prime strictly below 2100000000. -/
theorem further_prime_lt_2100000000_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P) :
    ∃ p ∈ P, p ∉ coreWith103 ∧ p < 2100000000 := by
  by_contra! hFar
  exact impossible_all_further_far (by decide) checked_weights_wide checked_leaves_wide
    (by decide +kernel) (by decide +kernel) hP E hm4 he4 hC hFar

end OMA.Erdos1052Z11NextUpperAfter10307263
