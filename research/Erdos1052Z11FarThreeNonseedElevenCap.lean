import Erdos1052Z11FarThreeQuarterElevenClosure
import Erdos1052Z11FarThreePrefixSupplier
import Erdos1052Z11FarThreeNonseedWeightBudget
import Erdos1052Z11TwoLargeNonseedElevenBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeNonseedElevenCap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreePrefixSupplier (core45_far_three_prefix_eleven_supplier)
open OMA.Erdos1052Z11FarThreeNonseedWeightBudget
  (core45_far_eleven_weight_with_one_large_eleven core45_far_binary_weight_after_large_nonseeds)
open OMA.Erdos1052Z11FarThreeBinarySuccessor (core45_far_three_large_binary_has_nonseed_successor_divisor)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (binary_successor_weight_le_of_binary_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open OMA.Erdos1052Z11TwoLargeNonseedElevenBound (binary_supplier_joint_weight_pow_le)
open OMA.Erdos1052Z11FarMiddleBinaryCatalog (core45_far_m_le_48358_at_eighteen)
open OMA.Erdos1052Z11FarThreeQuarterElevenClosure (core45_far_e_ge_5414_of_26530_le)
open OMA.Erdos1052Z11ElevenTerminalCorrection (terminal_eleven_correction_bound)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open private successor_two_eleven_power_le from Erdos1052Z11TwoLargeNonseedElevenBound
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 50000

private theorem eleven_cap_of_joint_weight_and_terminal {m e A q r s y Y : ℕ}
    (hmHi : m ≤ 48358) (hr : 0 < r) (hs : s < 10 ^ 1928)
    (hrBefore : r < y) (hrSupplier : r ∣ y + 1)
    (hSeed : 122 * Y = 1 + 11 ^ e) (hy : y ∣ Y)
    (heBudget : e ≤ 422 + A + padicValNat 11 (r + 1) + padicValNat 11 (s + 1))
    (hrEleven : padicValNat 11 (r + 1) ≤ e)
    (hmBudget : m ≤ 1304 + padicValNat 2 (q + 1) + padicValNat 2 (r + 1) + padicValNat 2 (s + 1))
    (hJoint : (2 : ℕ) ^ padicValNat 2 (q + 1) * 11 ^ A ≤ 2 ^ (m + 4)) :
    e ≤ 18904 := by
  let a := padicValNat 2 (q + 1)
  let b := padicValNat 2 (r + 1)
  let c := padicValNat 2 (s + 1)
  let j := padicValNat 11 (r + 1)
  let l := padicValNat 11 (s + 1)
  change m ≤ 1304 + a + b + c at hmBudget
  change 2 ^ a * 11 ^ A ≤ 2 ^ (m + 4) at hJoint
  change e ≤ 422 + A + j + l at heBudget
  have haPos : 0 < (2 : ℕ) ^ a := Nat.pow_pos Nat.zero_lt_two
  have hAPow : (11 : ℕ) ^ A ≤ 2 ^ 48362 := calc
    _ ≤ 2 ^ a * 11 ^ A := Nat.le_mul_of_pos_left _ haPos
    _ ≤ 2 ^ (m + 4) := hJoint
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hA : A ≤ 13979 := by
    by_contra! hBig
    exact (by decide +kernel : (2 : ℕ) ^ 48362 < 11 ^ 13980).not_ge
      ((Nat.pow_le_pow_right (by decide) hBig).trans hAPow)
  have hSSize : s + 1 ≤ 10 ^ 1928 := hs
  have hSPow : (11 : ℕ) ^ l ≤ 10 ^ 1928 :=
    (Nat.le_of_dvd (Nat.succ_pos s) pow_padicValNat_dvd).trans hSSize
  have hL : l ≤ 1851 := by
    by_contra! hBig
    exact (by decide +kernel : (10 : ℕ) ^ 1928 < 11 ^ 1852).not_ge
      ((Nat.pow_le_pow_right (by decide) hBig).trans hSPow)
  have hACoupled : (11 : ℕ) ^ A ≤ 2 ^ (1308 + b + c) := by
    apply Nat.le_of_mul_le_mul_left _ haPos
    calc
      _ ≤ 2 ^ (m + 4) := hJoint
      _ ≤ 2 ^ (a + (1308 + b + c)) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      _ = _ := pow_add _ _ _
  let K : ℕ := 11 ^ 422 * 2 ^ 1308 * 10 ^ 1928
  have hMagnitude : (11 : ℕ) ^ e ≤ K * (r + 1) := calc
    _ ≤ 11 ^ (422 + A + j + l) := Nat.pow_le_pow_right (by decide) heBudget
    _ = 11 ^ 422 * 11 ^ A * 11 ^ j * 11 ^ l := by rw [pow_add, pow_add, pow_add]
    _ ≤ 11 ^ 422 * 2 ^ (1308 + b + c) * 11 ^ j * 11 ^ l :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hACoupled))
    _ = (11 ^ 422 * 2 ^ 1308) * ((2 ^ b * 11 ^ j) * (2 ^ c * 11 ^ l)) := by
      rw [pow_add, pow_add]
      ac_rfl
    _ ≤ (11 ^ 422 * 2 ^ 1308) * ((r + 1) * (s + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (successor_two_eleven_power_le r)
        (successor_two_eleven_power_le s))
    _ ≤ (11 ^ 422 * 2 ^ 1308) * ((r + 1) * 10 ^ 1928) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSSize)
    _ = _ := by dsimp only [K]; ac_rfl
  have hTerminal : r * (11 ^ j - 1) ≤ r * (8 * K) := calc
    _ ≤ 244 * Y :=
      terminal_eleven_correction_bound (show 11 ^ j ∣ r + 1 from pow_padicValNat_dvd)
        hrEleven hSeed hy hrBefore hrSupplier
    _ = 2 * (122 * Y) := by ring
    _ = 2 * (1 + (11 : ℕ) ^ e) := by rw [hSeed]
    _ ≤ 4 * 11 ^ e := by have hPos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide); omega
    _ ≤ 4 * (K * (r + 1)) := Nat.mul_le_mul_left _ hMagnitude
    _ ≤ 4 * (K * (2 * r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring
  have hjTerm := Nat.le_of_mul_le_mul_left hTerminal hr
  have hJ : j ≤ 2652 := by
    by_contra! hBig
    have hLower : (11 : ℕ) ^ 2653 - 1 ≤ 11 ^ j - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hBig) _
    exact (by decide +kernel : 8 * (11 ^ 422 * 2 ^ 1308 * 10 ^ 1928) < (11 : ℕ) ^ 2653 - 1).not_ge
      (hLower.trans hjTerm)
  omega

private theorem prime_half_le_9439 {t : ℕ}
    (ht : t.Prime) (hOdd : t % 2 = 1) (hHi : t ≤ 9451) : t ≤ 9439 := by
  by_contra! hLo
  have hCases : t = 9441 ∨ t = 9443 ∨ t = 9445 ∨ t = 9447 ∨ t = 9449 ∨ t = 9451 := by
    omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at ht

/-- The three-denominator prefix and the successor correction bound the
eleven valuation when there are three large nonseeds and one eleven factor. -/
theorem core45_far_eleven_le_18878_of_three_large_nonseeds {n b : ℕ}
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
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → B.card = 3 → E.card = 1 → N.card = 3 →
      5414 ≤ e ∧ e ≤ 18878 ∧ (e / 2).Prime := by
  intro P T G m e X Y B E N hCount hm hB hE hN
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let W (p : ℕ) := padicValNat 11 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨r, hrN, y, hyE, hrBefore, hrSupplier, hrWeight, hSmall⟩ :=
    core45_far_three_prefix_eleven_supplier h hS hm4 he4 hb hCore hAbsent hCount hm hB hE hN
  change r ∈ N at hrN
  change y ∈ E at hyE
  change m - 12364 ≤ w r at hrWeight
  change ∀ p ∈ N.erase r, p < 10 ^ 1928 at hSmall
  obtain ⟨p, hpB, q, hqN, hqSupplier⟩ :=
    core45_far_three_large_binary_has_nonseed_successor_divisor h hS hm4 he4 hb hCore hAbsent
      hCount hm hB
  change p ∈ B at hpB
  change q ∈ N at hqN
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (v : ℕ) (hv : v ∈ G) : v.Prime := (hP v (hGP hv)).1
  have hBig (v : ℕ) (hv : v ∈ G) : 122 < v :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hv).2
  have hPrimeB (v : ℕ) (hv : v ∈ B) : v.Prime := hPrimeG v (Finset.mem_filter.mp hv).1
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hqPrime := hPrimeG q (hNG hqN)
  have hrPrime := hPrimeG r (hNG hrN)
  have hqNe11 : q ≠ 11 := by have := hBig q (hNG hqN); omega
  have hpG := (Finset.mem_filter.mp hpB).1
  have hpRaw : p ∣ 2 ^ m + 1 :=
    (binary_normalized_dvd_iff hm4 (hPrimeG p hpG)
      ((by decide : (5 : ℕ) ≤ 122).trans_lt (hBig p hpG))).mp (Finset.mem_filter.mp hpB).2
  have hqWeight : w q ≤ m / 4 + 5 :=
    binary_successor_weight_le_of_binary_supplier hm4 (by omega) (hPrimeG p hpG)
      hqPrime.pos hpRaw hqSupplier
  have hqNeR : q ≠ r := by
    intro hEq
    rw [hEq] at hqWeight
    omega
  have hqErase : q ∈ N.erase r := Finset.mem_erase.mpr ⟨hqNeR, hqN⟩
  have hRemain : ((N.erase r).erase q).card = 1 := by
    rw [Finset.card_erase_of_mem hqErase, Finset.card_erase_of_mem hrN, hN]
  obtain ⟨s, hSingle⟩ := Finset.card_eq_one.mp hRemain
  have hsMem : s ∈ (N.erase r).erase q := hSingle ▸ Finset.mem_singleton_self s
  have hsErase := (Finset.mem_erase.mp hsMem).2
  have hsNeQ := (Finset.mem_erase.mp hsMem).1
  have hsNeR := (Finset.mem_erase.mp hsErase).1
  have hsBound := hSmall s hsErase
  have hNSet : N = {r, q, s} := calc
    _ = insert r (N.erase r) := (Finset.insert_erase hrN).symm
    _ = insert r (insert q ((N.erase r).erase q)) := by rw [Finset.insert_erase hqErase]
    _ = _ := by rw [hSingle]
  have hSum (f : ℕ → ℕ) : (∑ v ∈ N, f v) = f r + f q + f s := by
    rw [hNSet,
      Finset.sum_insert (by simp [hqNeR.symm, hsNeR.symm] : r ∉ ({q, s} : Finset ℕ)),
      Finset.sum_pair hsNeQ.symm, Nat.add_assoc]
  let Q := T.filter (fun v => v ∣ X)
  have hBQ : B ⊆ Q := fun v hv => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1, (Finset.mem_filter.mp hv).2⟩
  have hQProd : (∏ v ∈ Q, v) = X :=
    (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hXBound : X ≤ 2 ^ m := by
    dsimp only [X]
    apply Nat.div_le_of_le_mul
    have hPos : 0 < (2 : ℕ) ^ m := Nat.pow_pos Nat.zero_lt_two
    omega
  have hBProd : (∏ v ∈ B, v) ≤ 2 ^ m := calc
    _ ≤ ∏ v ∈ Q, v := Finset.prod_le_prod_of_subset_of_one_le' hBQ fun v hv _ =>
      (hP v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1.pos
    _ = X := hQProd
    _ ≤ _ := hXBound
  let A := W q + ∑ v ∈ B, W v
  have hJoint : (2 : ℕ) ^ w q * 11 ^ A ≤ 2 ^ (m + 4) := by
    simpa only [w, W, A, hB, Nat.add_assoc] using
      binary_supplier_joint_weight_pow_le hPrimeB hBProd hpB hqPrime hqNe11 hqSupplier
  have heBudget := core45_far_eleven_weight_with_one_large_eleven
    h hS hm4 he4 hb hCore hAbsent hCount hE
  change e ≤ 422 + (∑ v ∈ B, W v) + ∑ v ∈ N, W v at heBudget
  rw [hSum W] at heBudget
  have heBudget' : e ≤ 422 + A + W r + W s := by dsimp only [A]; omega
  have hmBudget := core45_far_binary_weight_after_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount
  change m ≤ 1304 + ∑ v ∈ N, w v at hmBudget
  rw [hSum w] at hmBudget
  have hmBudget' : m ≤ 1304 + w q + w r + w s := by omega
  have heEq : e = ∑ v ∈ P, W v := core45_eleven_weight_eq hP hBalance hm4 he4
  have hrEleven : W r ≤ e := by
    rw [heEq]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hGP (hNG hrN))
  have hyY : y ∣ Y := (Finset.mem_filter.mp hyE).2
  obtain ⟨_, _, hYProd, hRaw, _⟩ :=
    core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent hCount hE hyE
  have hSeed : 122 * Y = 1 + 11 ^ e := by
    have hScaled := congrArg (fun v : ℕ => 122 * v) hYProd
    rw [← mul_assoc] at hScaled
    exact hScaled.trans hRaw.symm
  have hmHi := core45_far_m_le_48358_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  have heHi : e ≤ 18904 :=
    eleven_cap_of_joint_weight_and_terminal hmHi hrPrime.pos hsBound (by omega) hrSupplier
      hSeed hyY heBudget' hrEleven hmBudget' hJoint
  have htPrime : (e / 2).Prime := by
    by_contra hComposite
    have heLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (show e < 122779 by omega) hComposite).1
    change 72962 ≤ e at heLarge
    omega
  have htHi := prime_half_le_9439 htPrime (by omega) (by omega)
  exact ⟨core45_far_e_ge_5414_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm,
    by omega, htPrime⟩

#print axioms core45_far_eleven_le_18878_of_three_large_nonseeds

end OMA.Erdos1052Z11FarThreeNonseedElevenCap
