import Erdos1052Z11FarTwoNonseedTwoElevenSupplier
import Erdos1052Z11FarTwoElevenSupportBudget
import Erdos1052Z11FarTwoElevenTerminalWeights
import Erdos1052Z11FarTwoElevenResidueClosure
import Erdos1052Z11TwoLargeNonseedElevenBound
import Erdos1052Z11FarMiddleBinaryCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoNonseedTwoElevenExclusion

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarMiddleBinaryCatalog (core45_far_m_le_48358_at_eighteen)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (large_seed_support_partition binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FarTwoNonseedTwoElevenSupplier (core45_far_two_nonseed_two_eleven_supplier)
open OMA.Erdos1052Z11FarTwoElevenSupportBudget
  (core45_far_eleven_pair_cofactor core45_far_eleven_weight_over_large)
open OMA.Erdos1052Z11FarTwoElevenTerminalWeights
  (eleven_two_factor_terminal_weight_sum_le_2719 far_two_eleven_magnitude_of_joint_weight
    far_two_eleven_bounds_of_terminal_weights)
open OMA.Erdos1052Z11FarTwoElevenResidueClosure (core45_far_two_eleven_supplier_impossible)
open OMA.Erdos1052Z11TwoLargeNonseedElevenBound (binary_supplier_joint_weight_pow_le)
open private successor_two_eleven_power_le from Erdos1052Z11TwoLargeNonseedElevenBound
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 50000

/-- In the far profiles two large nonseeds and two large eleven factors are impossible in the upper binary window. -/
theorem core45_far_exclude_two_large_eleven_of_two_large_nonseeds {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → E.card = 2 → N.card = 2 → False := by
  intro P T G m e E N hCount hm hE hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let Q := T.filter (fun p => p ∣ X)
  let B := G.filter (fun p => p ∣ X)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let W (p : ℕ) := padicValNat 11 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨r, hrN, y, hyE, z, hzE, hyz, hESet, hrBefore, hrDvd, hrWeight, hzSmall,
      U, _, _, _, _, _, s, hsNU, hNPair, hrOut, _, _, p, hpB, _, hsDvd⟩ :=
    core45_far_two_nonseed_two_eleven_supplier h hS hm4 he4 hb hCore hAbsent hCount hm hN hE
  change r ∈ N at hrN
  change y ∈ E at hyE
  change z ∈ E at hzE
  change E = {y, z} at hESet
  change p ∈ B at hpB
  change N = {r, s} at hNPair
  change s ∈ N ∩ U at hsNU
  change m - 7706 ≤ w r at hrWeight
  obtain ⟨hsN, hsU⟩ := Finset.mem_inter.mp hsNU
  have hrs : r ≠ s := fun heq => hrOut (heq.symm ▸ hsU)
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeT (q : ℕ) (hq : q ∈ T) : q.Prime := (hP q (Finset.mem_sdiff.mp hq).1).1
  have hPrimeG (q : ℕ) (hq : q ∈ G) : q.Prime := (hP q (hGP hq)).1
  have hGSize (q : ℕ) (hq : q ∈ G) : 122 < q :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hq).2
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hsG : s ∈ G := Finset.mem_of_mem_filter _ hsN
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hzG : z ∈ G := Finset.mem_of_mem_filter _ hzE
  have hr11 : r ≠ 11 := by have := hGSize r hrG; omega
  have hs11 : s ≠ 11 := by have := hGSize s hsG; omega
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hGSize hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  obtain ⟨_, hGCard, _, _, hSmallWeight⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change G.card = 7 at hGCard
  change (∑ q ∈ S, w q) ≤ 918 at hSmallWeight
  have hBCard : B.card = 3 := by
    have hCards := congrArg Finset.card hPart
    rw [Finset.card_union_of_disjoint hBEN, Finset.card_union_of_disjoint hBE] at hCards
    omega
  have hSeedWeight (q : ℕ) (hq : q ∈ B ∪ E) : w q = 1 := by
    rcases Finset.mem_union.mp hq with hqB | hqE
    · have hqG : q ∈ G := Finset.mem_of_mem_filter _ hqB
      have hRaw := (binary_normalized_dvd_iff hm4 (hPrimeG q hqG)
        ((by decide : (5 : ℕ) ≤ 122).trans_lt (hGSize q hqG))).mp (Finset.mem_filter.mp hqB).2
      exact binary_weight_of_even_seed (hPrimeG q hqG) (hP q (hGP hqG)).2 (by omega) hRaw
    · have hqG : q ∈ G := Finset.mem_of_mem_filter _ hqE
      have hRaw := (eleven_normalized_dvd_iff he4 (hPrimeG q hqG) (hGSize q hqG)).mp
        (Finset.mem_filter.mp hqE).2
      exact binary_weight_of_even_seed (a := 11) (j := e) (hPrimeG q hqG) (hP q (hGP hqG)).2
        (by omega) (by simpa only [Nat.add_comm] using hRaw)
  have hSeedSum : (∑ q ∈ B ∪ E, w q) = 5 := calc
    _ = ∑ _q ∈ B ∪ E, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = (B ∪ E).card := by simp
    _ = 5 := by rw [Finset.card_union_of_disjoint hBE, hBCard, hE]
  have hTSum : (∑ q ∈ T, w q) = (∑ q ∈ S, w q) + ∑ q ∈ G, w q := by
    symm
    simpa only [S, G, not_le] using Finset.sum_filter_add_sum_filter_not T (fun q => q ≤ (10 : ℕ) ^ 45) w
  have hGBinary : (∑ q ∈ G, w q) = 5 + (w r + w s) := by
    rw [hPart, Finset.sum_union hBEN, hSeedSum, hNPair, Finset.sum_pair hrs]
  have hmEq : m = (∑ q ∈ T, w q) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  rw [hTSum, hGBinary] at hmEq
  have hmBudget : m ≤ 1302 + w r + w s := by omega
  let A := W s + ∑ q ∈ B, W q
  let a := W y
  let β := W z
  let j := W r
  have heLarge := core45_far_eleven_weight_over_large h hS hm4 he4 hb hCore hAbsent hCount
  change e ≤ 355 + ∑ q ∈ G, W q at heLarge
  rw [hPart, Finset.sum_union hBEN, Finset.sum_union hBE, hESet, hNPair,
    Finset.sum_pair hyz, Finset.sum_pair hrs] at heLarge
  have heBudget : e ≤ 355 + A + (a + β) + j := by dsimp only [A, a, β, j]; omega
  have heEq : e = ∑ q ∈ P, W q := core45_eleven_weight_eq hP hBalance hm4 he4
  have hWeightLe (q : ℕ) (hq : q ∈ G) : W q ≤ e := by
    rw [heEq]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hGP hq)
  have hBQ : B ⊆ Q := fun q hq => Finset.mem_filter.mpr
    ⟨Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hq), (Finset.mem_filter.mp hq).2⟩
  have hQProd : (∏ q ∈ Q, q) = X := (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hXBound : X ≤ 2 ^ (m - 1) := by
    have hPower : (2 : ℕ) ^ m = 2 ^ (m - 1) * 2 := calc
      _ = 2 ^ (m - 1 + 1) := congrArg (fun k : ℕ => (2 : ℕ) ^ k) (by omega)
      _ = _ := pow_succ _ _
    dsimp only [X]
    apply Nat.div_le_of_le_mul
    rw [hPower]
    have hPos : 0 < (2 : ℕ) ^ (m - 1) := Nat.pow_pos Nat.zero_lt_two
    omega
  have hBProd : (∏ q ∈ B, q) ≤ 2 ^ (m - 1) :=
    ((Finset.prod_le_prod_of_subset_of_one_le' hBQ fun q hq _ =>
      (hPrimeT q (Finset.mem_of_mem_filter _ hq)).pos).trans_eq hQProd).trans hXBound
  have hPrimeB (q : ℕ) (hq : q ∈ B) : q.Prime := hPrimeG q (Finset.mem_of_mem_filter _ hq)
  have hJoint : (2 : ℕ) ^ w s * 11 ^ A ≤ 2 ^ (m + 3) := by
    have hBound := binary_supplier_joint_weight_pow_le hPrimeB hBProd hpB (hPrimeG s hsG) hs11 hsDvd
    change 2 ^ w s * 11 ^ A ≤ 2 ^ (m - 1 + B.card + 1) at hBound
    rwa [hBCard, show m - 1 + 3 + 1 = m + 3 by omega] at hBound
  have hMagnitude : (11 : ℕ) ^ e ≤ (11 ^ 355 * 2 ^ 1306) * 11 ^ (a + β) * (r + 1) :=
    (far_two_eleven_magnitude_of_joint_weight hmBudget heBudget hJoint
      (show 2 ^ w r * 11 ^ j ≤ r + 1 from successor_two_eleven_power_le r)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 1305 ≤ 1306)))))
  have hA : (11 : ℕ) ^ A ≤ 2 ^ (m + 4) := calc
    _ ≤ 2 ^ w s * 11 ^ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos Nat.zero_lt_two)
    _ ≤ 2 ^ (m + 3) := hJoint
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  obtain ⟨c, hc, hcCap, hSeed, hRaw⟩ :=
    core45_far_eleven_pair_cofactor h hS hm4 he4 hb hCore hAbsent hCount hESet hyz
  have hyY : y ∣ Y := (Finset.mem_filter.mp hyE).2
  have hTerminal := eleven_two_factor_terminal_weight_sum_le_2719 hc hcCap (hPrimeG z hzG).pos hzSmall
    (hPrimeG r hrG) hr11 (by omega) hrDvd hRaw (hWeightLe y hyG) (hWeightLe z hzG) (hWeightLe r hrG)
    (show (11 : ℕ) ^ a ∣ y + 1 from pow_padicValNat_dvd)
    (show (11 : ℕ) ^ β ∣ z + 1 from pow_padicValNat_dvd)
    (show (11 : ℕ) ^ j ∣ r + 1 from pow_padicValNat_dvd) hSeed hyY hMagnitude
  have hmHi := core45_far_m_le_48358_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  obtain ⟨heHi, hPow⟩ := far_two_eleven_bounds_of_terminal_weights hmHi heBudget hA hTerminal
  have hWeightDvd : (2 : ℕ) ^ (m - 7706) ∣ r + 1 :=
    (pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd
  have hyRaw : y ∣ 1 + 11 ^ e := by
    rw [← hSeed]
    exact hyY.trans (dvd_mul_left Y 122)
  exact core45_far_two_eleven_supplier_impossible h hS hm4 he4 hb hCore hm heHi hPow
    hWeightDvd hrBefore hrDvd hyRaw

#print axioms core45_far_exclude_two_large_eleven_of_two_large_nonseeds

end OMA.Erdos1052Z11FarTwoNonseedTwoElevenExclusion
