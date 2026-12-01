import Erdos1052Z11FarThreeNonseedElevenCap
import Erdos1052Z11FarThreeNonseedWeightBudget
import Erdos1052Z11FiveLargeBinarySupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoNonseedOneElevenCap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreeNonseedWeightBudget
  (core45_far_eleven_weight_with_one_large_eleven core45_far_binary_weight_after_large_nonseeds)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open OMA.Erdos1052Z11FarMiddleBinaryCatalog (core45_far_m_le_48358_at_eighteen)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)
open private eleven_cap_of_joint_weight_and_terminal prime_half_le_9439 from
  Erdos1052Z11FarThreeNonseedElevenCap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

private theorem eleven_weight_pow_le_of_binary_support {B : Finset ℕ} {m : ℕ}
    (hPrime : ∀ p ∈ B, p.Prime) (hProd : (∏ p ∈ B, p) ≤ 2 ^ m) :
    (11 : ℕ) ^ (∑ p ∈ B, padicValNat 11 (p + 1)) ≤ 2 ^ (m + B.card) := by
  have hDvd : (∏ p ∈ B, (11 : ℕ) ^ padicValNat 11 (p + 1)) ∣ ∏ p ∈ B, (p + 1) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  rw [Finset.prod_pow_eq_pow_sum] at hDvd
  calc
    _ ≤ ∏ p ∈ B, (p + 1) :=
      Nat.le_of_dvd (Finset.prod_pos fun p _ => Nat.succ_pos p) hDvd
    _ ≤ ∏ p ∈ B, 2 * p := Finset.prod_le_prod' fun p hp => by
      have := (hPrime p hp).pos
      omega
    _ = (2 : ℕ) ^ B.card * ∏ p ∈ B, p := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ 2 ^ B.card * 2 ^ m := Nat.mul_le_mul_left _ hProd
    _ = _ := by rw [← pow_add, Nat.add_comm B.card m]

/-- The eleven exponent is bounded when its single large factor supplies a
large prime outside the seeds and any second such prime is below the
three-term prefix threshold. -/
theorem core45_far_eleven_le_18878_of_two_nonseed_eleven_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → B.card ≤ 5 → E.card = 1 →
      (∃ r ∈ N, ∃ y ∈ E, r < y ∧ r ∣ y + 1 ∧ (N.erase r).card ≤ 1 ∧
        ∀ s ∈ N.erase r, s < 10 ^ 1928) →
      e ≤ 18878 ∧ (e / 2).Prime := by
  intro P T G m e Y B E N hCount hm hB hE hSupplier
  obtain ⟨r, hrN, y, hyE, hrBefore, hrSupplier, hRest, hSmall⟩ := hSupplier
  obtain ⟨s, hsBound, hSums⟩ :
      ∃ s : ℕ, s < 10 ^ 1928 ∧
        ∀ (f : ℕ → ℕ), f 0 = 0 → (∑ p ∈ N, f p) = f r + f s := by
    have hCases : (N.erase r).card = 0 ∨ (N.erase r).card = 1 := by omega
    rcases hCases with hEmpty | hSingle
    · refine ⟨0, by positivity, ?_⟩
      intro f hf
      rw [← Finset.sum_erase_add N f hrN, Finset.card_eq_zero.mp hEmpty, Finset.sum_empty, hf,
        zero_add, add_zero]
    · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hSingle
      refine ⟨s, hSmall s (hs.symm ▸ Finset.mem_singleton_self s), ?_⟩
      intro f _
      rw [← Finset.sum_erase_add N f hrN, hs, Finset.sum_singleton, Nat.add_comm]
  let X := (2 ^ m + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  let W (p : ℕ) := padicValNat 11 (p + 1)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let A := ∑ p ∈ B, W p
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans hTP
  have hNP : N ⊆ P := (Finset.filter_subset _ _).trans hGP
  have hrP := hNP hrN
  have hrPrime := (hP r hrP).1
  have hPrimeB (p : ℕ) (hp : p ∈ B) : p.Prime := (hP p (hGP (Finset.mem_of_mem_filter _ hp))).1
  have hBQ : B ⊆ Q := fun p hp => Finset.mem_filter.mpr
    ⟨Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp), (Finset.mem_filter.mp hp).2⟩
  have hQProd : (∏ p ∈ Q, p) = X :=
    (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hXBound : X ≤ 2 ^ (m - 1) := by
    dsimp only [X]
    apply Nat.div_le_of_le_mul
    have hPos : 0 < (2 : ℕ) ^ (m - 1) := Nat.pow_pos Nat.zero_lt_two
    have hPow : (2 : ℕ) ^ m = 2 ^ (m - 1) * 2 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    omega
  have hBProd : (∏ p ∈ B, p) ≤ 2 ^ (m - 1) := calc
    _ ≤ ∏ p ∈ Q, p := Finset.prod_le_prod_of_subset_of_one_le' hBQ fun p hp _ =>
      (hP p (hTP (Finset.mem_of_mem_filter _ hp))).1.pos
    _ = X := hQProd
    _ ≤ _ := hXBound
  have hJoint : (2 : ℕ) ^ padicValNat 2 (0 + 1) * 11 ^ A ≤ 2 ^ (m + 4) := by
    simpa [A, W] using (eleven_weight_pow_le_of_binary_support hPrimeB hBProd).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (show (m - 1) + B.card ≤ m + 4 by omega))
  have heBudget := core45_far_eleven_weight_with_one_large_eleven
    h hS hm4 he4 hb hCore hAbsent hCount hE
  change e ≤ 422 + A + ∑ p ∈ N, W p at heBudget
  rw [hSums W (by simp [W])] at heBudget
  have heBudget' : e ≤ 422 + A + W r + W s := by omega
  have hmBudget := core45_far_binary_weight_after_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount
  change m ≤ 1304 + ∑ p ∈ N, w p at hmBudget
  rw [hSums w (by simp [w])] at hmBudget
  have hmBudget' : m ≤ 1304 + padicValNat 2 (0 + 1) + w r + w s := by omega
  have heEq : e = ∑ p ∈ P, W p := core45_eleven_weight_eq hP hBalance hm4 he4
  have hrEleven : W r ≤ e := by
    rw [heEq]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hrP
  have hyY : y ∣ Y := (Finset.mem_filter.mp hyE).2
  obtain ⟨_, _, hYProd, hRaw, _⟩ :=
    core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent hCount hE hyE
  have hSeed : 122 * Y = 1 + 11 ^ e := by
    have hScaled := congrArg (fun v : ℕ => 122 * v) hYProd
    rw [← mul_assoc] at hScaled
    exact hScaled.trans hRaw.symm
  have hmHi := core45_far_m_le_48358_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  have heHi : e ≤ 18904 :=
    eleven_cap_of_joint_weight_and_terminal hmHi hrPrime.pos hsBound hrBefore hrSupplier
      hSeed hyY heBudget' hrEleven hmBudget' hJoint
  have htPrime : (e / 2).Prime := by
    by_contra hComposite
    have heLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (show e < 122779 by omega) hComposite).1
    change 72962 ≤ e at heLarge
    omega
  have htHi := prime_half_le_9439 htPrime (by omega) (by omega)
  exact ⟨by omega, htPrime⟩

#print axioms core45_far_eleven_le_18878_of_two_nonseed_eleven_supplier

end OMA.Erdos1052Z11FarTwoNonseedOneElevenCap
