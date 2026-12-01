import Erdos1052Z11ThirdLargeNonseedSupplier
import Erdos1052Z11TwoBinaryNonseedWeight
import Erdos1052Z11SingleElevenTerminalPair
import Erdos1052Z11TwoLargeNonseedElevenCap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeLargeNonseedElevenCap

open scoped BigOperators
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11SixLargeBinaryBound (core45_m_lt_28406_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenWeightBounds
  (core45_small_eleven_successor_weight_le_350 core45_single_large_eleven_seed_successor_bounds)
open OMA.Erdos1052Z11SixLargeSeedCountCases (core45_six_large_seed_count_cases)
open OMA.Erdos1052Z11ThirdLargeNonseedSupplier (core45_third_large_nonseed_supplier_cases)
open OMA.Erdos1052Z11SingleElevenTerminalPair (eleven_two_nonseed_terminal_weight_sum_le)
open OMA.Erdos1052Z11TwoLargeNonseedDistinctSuppliers
  (core45_two_large_nonseeds_have_binary_and_eleven_suppliers)
open OMA.Erdos1052Z11TwoLargeNonseedElevenBound
  (binary_supplier_joint_weight_pow_le core45_eleven_le_10179_of_two_large_nonseeds_one_large_eleven)
open OMA.Erdos1052Z11TwoBinaryNonseedWeight (binary_two_nonseed_joint_weight_pow_le)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11TwoLargeNonseedElevenCap (core45_eleven_le_20360_of_two_large_nonseeds)
open private successor_two_eleven_power_le eleven_exponent_le_8214_of_binary_cap
  terminal_eleven_weight_le_1187_of_seed_magnitude from Erdos1052Z11TwoLargeNonseedElevenBound
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 5000

/-- When both binary seed primes supply a nonseed, the binary prime distinct
from the chosen supplier supplies a nonseed distinct from both chosen ones. -/
private theorem further_binary_supplied_of_cover {n b r s p y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun q => 10 ^ 45 < q)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun q => q ∣ X)
    let E := G.filter (fun q => q ∣ Y)
    let N := G.filter (fun q => ¬ q ∣ 2 ^ m + 1 ∧ ¬ q ∣ 1 + 11 ^ e)
    B.card = 2 → p ∈ B → y ∈ E → r ∈ N → s ∈ N → r ∣ p + 1 → s ∣ y + 1 →
      (∀ q ∈ B, ∃ u ∈ N, u ∣ q + 1) →
      ∃ t ∈ N, t ≠ r ∧ t ≠ s ∧ ∃ q ∈ B, t ∣ q + 1 := by
  intro P T G m e X Y B E N hBCard hpB hyE hrN hsN hrDvd hsDvd hCover
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hGPrime (q : ℕ) (hq : q ∈ G) : q.Prime := (hP q (hGP hq)).1
  have hGSize (q : ℕ) (hq : q ∈ G) : 122 < q :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hq).2
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hBE : Disjoint B E := (large_seed_support_partition hGPrime hGSize hm4 he4 hCoprime).2.1
  have hyOut : y ∉ B := fun hyB => Finset.disjoint_left.mp hBE hyB hyE
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hSource {u v w : ℕ} (hu : u ∈ N) (hv : v ∈ G) (hw : w ∈ G)
      (hvDvd : u ∣ v + 1) (hwDvd : u ∣ w + 1) : v = w := by
    have huP : u ∈ P := hGP (Finset.mem_of_mem_filter _ hu)
    exact hUnique u (hP u huP).1 (hP u huP).2 (Finset.mem_filter.mp huP).2
      v (hGP hv) w (hGP hw) hvDvd hwDvd
  have hOther : 0 < (B.erase p).card := by
    simpa only [Finset.card_erase_of_mem hpB, hBCard] using (by decide : 0 < (2 : ℕ) - 1)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hOther
  obtain ⟨hqp, hqB⟩ := Finset.mem_erase.mp hq
  obtain ⟨t, htN, htDvd⟩ := hCover q hqB
  have hqG : q ∈ G := Finset.mem_of_mem_filter _ hqB
  refine ⟨t, htN, ?_, ?_, q, hqB, htDvd⟩
  · rintro rfl
    exact hqp (hSource hrN hqG (Finset.mem_of_mem_filter _ hpB) htDvd hrDvd)
  · rintro rfl
    have hqy := hSource hsN hqG (Finset.mem_of_mem_filter _ hyE) htDvd hsDvd
    exact hyOut (hqy ▸ hqB)

private theorem core45_eleven_bounds_of_three_large_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 3 →
      e ≤ 20358 ∧ ((B.card = 2 → ∀ p ∈ B, ∃ r ∈ N, r ∣ p + 1) → e ≤ 10179) := by
  intro P T G m e B N hCount hG hN
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let Q := T.filter (fun p => p ∣ X)
  let W (p : ℕ) := padicValNat 11 (p + 1)
  let w (q : ℕ) := padicValNat 2 (q + 1)
  obtain ⟨r, s, t, p, y, hrs, hrt, hst, hNSet, hESet, hpB, _, _, hsBefore,
    hrDvd, hsDvd, htSources⟩ :=
    core45_third_large_nonseed_supplier_cases h hS hm4 he4 hb hCore hCount hG hN
  change N = {r, s, t} at hNSet
  change E = {y} at hESet
  change p ∈ B at hpB
  have hyE : y ∈ E := by rw [hESet]; exact Finset.mem_singleton_self _
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyE
  have hE : E.card = 1 := by rw [hESet, Finset.card_singleton]
  have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨ (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hBCard : B.card = 2 := by omega
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (q : ℕ) (hq : q ∈ T) : q.Prime := (hP q (Finset.mem_sdiff.mp hq).1).1
  have hPrimeG (q : ℕ) (hq : q ∈ G) : q.Prime := hPrimeT q (Finset.mem_of_mem_filter _ hq)
  have hGSize (q : ℕ) (hq : q ∈ G) : 122 < q :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hq).2
  have hrN : r ∈ N := by rw [hNSet]; exact Finset.mem_insert_self _ _
  have hsN : s ∈ N := by rw [hNSet]; simp
  have hrP : r ∈ P := (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _
    (show r ∈ G from Finset.mem_of_mem_filter _ hrN))).1
  have htN : t ∈ N := by rw [hNSet]; simp
  have hNPrime (q : ℕ) (hq : q ∈ N) : q.Prime := hPrimeG q (Finset.mem_of_mem_filter _ hq)
  have hNSize (q : ℕ) (hq : q ∈ N) : 122 < q := hGSize q (Finset.mem_of_mem_filter _ hq)
  have hr11 : r ≠ 11 := fun hEq => (Finset.mem_filter.mp hrP).2 (Finset.mem_singleton.mpr hEq)
  have hPrimeB (q : ℕ) (hq : q ∈ B) : q.Prime := hPrimeG q (Finset.mem_of_mem_filter _ hq)
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPartition, hBE, hBN, hEN⟩ :=
    large_seed_support_partition hPrimeG hGSize hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hNInsert : r ∉ ({s, t} : Finset ℕ) := by simp [hrs, hrt]
  have hGSum : (∑ q ∈ G, W q) = ((∑ q ∈ B, W q) + W y) + (W r + (W s + W t)) := by
    rw [hPartition, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
      Finset.sum_union hBE, hESet, hNSet, Finset.sum_singleton, Finset.sum_insert hNInsert, Finset.sum_pair hst]
  have hTSum : (∑ q ∈ T, W q) = (∑ q ∈ S, W q) + ∑ q ∈ G, W q := by
    symm
    simpa only [S, G, not_le] using
      Finset.sum_filter_add_sum_filter_not T (fun q => q ≤ (10 : ℕ) ^ 45) W
  have heEq : e = ∑ q ∈ P, W q := core45_eleven_weight_eq hP hBalance hm4 he4
  rw [← Finset.sum_sdiff (f := W) hCP] at heEq
  change e = (∑ q ∈ T, W q) + ∑ q ∈ C, W q at heEq
  rw [hTSum, hGSum] at heEq
  have hCoreW : (∑ q ∈ C, W q) ≤ 80 := core45_eleven_successor_weight_le hb
  have hSmallW : (∑ q ∈ S, W q) ≤ 350 :=
    core45_small_eleven_successor_weight_le_350 h hS hm4 he4 hb hCore hCount
  obtain ⟨_, _, _, _, _, hyWeight⟩ :=
    core45_single_large_eleven_seed_successor_bounds h hS hm4 he4 hb hCore hCount hE hyG hyY
  change W y ≤ 348 at hyWeight
  have hBQ : B ⊆ Q := fun q hq => Finset.mem_filter.mpr
    ⟨Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hq), (Finset.mem_filter.mp hq).2⟩
  have hQProd : (∏ q ∈ Q, q) = X :=
    (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hXCap : X ≤ 2 ^ m := by
    dsimp only [X]
    apply Nat.div_le_of_le_mul
    have hPos : 0 < (2 : ℕ) ^ m := Nat.pow_pos (by decide)
    omega
  have hBProd : (∏ q ∈ B, q) ≤ 2 ^ m := calc
    _ ≤ ∏ q ∈ Q, q := Finset.prod_le_prod_of_subset_of_one_le' hBQ fun q hq _ =>
      (hPrimeT q (Finset.mem_of_mem_filter _ hq)).pos
    _ = X := hQProd
    _ ≤ _ := hXCap
  obtain ⟨_, _, _, _, _, hmBudget⟩ :=
    core45_six_large_nonseed_weight_budget_1408 h hS hm4 he4 hb hCore hCount hG
  change m ≤ 1408 + ∑ q ∈ N, w q at hmBudget
  rw [hNSet, Finset.sum_insert hNInsert, Finset.sum_pair hst] at hmBudget
  have hmHi : m < 28406 := core45_m_lt_28406_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hsWeight : W s ≤ e := by omega
  have htWeight : W t ≤ e := by omega
  have hSeed : 122 * Y = 1 + 11 ^ e := by
    apply Nat.mul_div_cancel'
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hTransport {A J wBinary wEleven : ℕ}
      (hJoint : (2 : ℕ) ^ wBinary * 11 ^ A ≤ 2 ^ (m + 4))
      (hmSplit : m ≤ 1408 + wBinary + wEleven) (heSplit : e ≤ 778 + A + J) :
      e ≤ 8992 + J ∧
        (11 : ℕ) ^ e ≤ (11 ^ 778 * 2 ^ 1412) * (2 ^ wEleven * 11 ^ J) := by
    have hPos : 0 < (2 : ℕ) ^ wBinary := Nat.pow_pos (by decide)
    have hACap : A ≤ 8214 := eleven_exponent_le_8214_of_binary_cap hmHi
      ((Nat.le_mul_of_pos_left _ hPos).trans hJoint)
    refine ⟨by omega, ?_⟩
    have hAUpper : (11 : ℕ) ^ A ≤ 2 ^ (1412 + wEleven) := by
      apply Nat.le_of_mul_le_mul_left _ hPos
      calc
        _ ≤ 2 ^ (m + 4) := hJoint
        _ ≤ 2 ^ (wBinary + (1412 + wEleven)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = _ := pow_add _ _ _
    calc
      _ ≤ 11 ^ (778 + A + J) := Nat.pow_le_pow_right (by decide) heSplit
      _ = 11 ^ 778 * 11 ^ A * 11 ^ J := by rw [pow_add, pow_add]
      _ ≤ 11 ^ 778 * 2 ^ (1412 + wEleven) * 11 ^ J :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAUpper)
      _ = _ := by rw [pow_add (2 : ℕ) 1412 wEleven]; ac_rfl
  have hCapBinary (htBinary : (∃ q ∈ B, t ∣ q + 1) ∨ t ∣ r + 1) : e ≤ 10179 := by
    have hJoint : 2 ^ (w r + w t) * 11 ^ (W r + W t + ∑ q ∈ B, W q) ≤ 2 ^ (m + 4) := by
      simpa only [w, W, hBCard, Nat.add_assoc] using
        binary_two_nonseed_joint_weight_pow_le hPrimeB hBProd hpB (hNPrime r hrN) (hNPrime t htN)
          (by have := hNSize r hrN; omega) (by have := hNSize t htN; omega) hr11
          (by have := hNSize t htN; omega) hrt hrDvd htBinary
    obtain ⟨hCap, hPower⟩ := hTransport (J := W s) (wEleven := w s) hJoint (by omega) (by omega)
    have hMagnitude := hPower.trans
      (Nat.mul_le_mul_left (11 ^ 778 * 2 ^ 1412) (successor_two_eleven_power_le s))
    have hsCap := terminal_eleven_weight_le_1187_of_seed_magnitude (hNPrime s hsN).pos hsWeight
      (pow_padicValNat_dvd : (11 : ℕ) ^ W s ∣ s + 1) hSeed hyY (by omega) hsDvd hMagnitude
    omega
  refine ⟨?_, ?_⟩
  · by_cases htBinary : (∃ q ∈ B, t ∣ q + 1) ∨ t ∣ r + 1
    · exact (hCapBinary htBinary).trans (by decide)
    have htEleven : (t < s ∧ t ∣ s + 1) ∨ (t < y ∧ t ∣ y + 1) := by
      rcases htSources with ⟨q, hq, _, hDvd⟩ | ⟨_, hDvd⟩ | ⟨hBefore, hDvd⟩ | ⟨hBefore, hDvd⟩
      · exact (htBinary (Or.inl ⟨q, hq, hDvd⟩)).elim
      · exact (htBinary (Or.inr hDvd)).elim
      · exact Or.inr ⟨by omega, hDvd⟩
      · exact Or.inl ⟨by omega, hDvd⟩
    have hJoint : 2 ^ w r * 11 ^ (W r + ∑ q ∈ B, W q) ≤ 2 ^ (m + 4) := by
      have hOne : 2 ^ w r * 11 ^ (W r + ∑ q ∈ B, W q) ≤ 2 ^ (m + 3) := by
        simpa only [w, W, hBCard, Nat.add_assoc] using
          binary_supplier_joint_weight_pow_le hPrimeB hBProd hpB (hNPrime r hrN) hr11 hrDvd
      exact hOne.trans (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨hCap, hPower⟩ := hTransport (J := W s + W t) (wEleven := w s + w t)
      hJoint (by omega) (by omega)
    have hDvd (q : ℕ) : (2 : ℕ) ^ w q * 11 ^ W q ∣ q + 1 :=
      ((by decide : Nat.Coprime 2 11).pow _ _).mul_dvd_of_dvd_of_dvd
        pow_padicValNat_dvd pow_padicValNat_dvd
    have hWeights := eleven_two_nonseed_terminal_weight_sum_le
      (e := e) (y := y) (Y := Y) (s := s) (t := t) (a := w s) (b := w t) (j := W s) (k := W t)
      (by change e % 4 = 2 at he4; omega)
      (hNPrime s hsN) (hNPrime t htN) (by have := hNSize t htN; omega)
      (by have := hNSize t htN; omega) hst (by omega) hsDvd htEleven
      hsWeight htWeight (hDvd s) (hDvd t) hSeed hyY hPower
    omega

  · intro hAllB
    obtain ⟨u, huN, hur, hus, q, hqB, huDvd⟩ :=
      further_binary_supplied_of_cover h hS hm4 he4 hb hCore hBCard hpB hyE hrN hsN
        hrDvd hsDvd (hAllB hBCard)
    have huEq : u = t := by
      change u ∈ N at huN
      rw [hNSet] at huN
      simp only [Finset.mem_insert, Finset.mem_singleton] at huN
      exact (huN.resolve_left hur).resolve_left hus
    exact hCapBinary (Or.inl ⟨q, hqB, huEq ▸ huDvd⟩)

/-- Bound the eleven exponent in the two 45-prime cores when the six large
exterior primes include three primes outside both seed supports. -/
theorem core45_eleven_le_20358_of_three_large_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 3 → e ≤ 20358 := by
  intro P T G m e N hCount hG hN
  exact (core45_eleven_bounds_of_three_large_nonseeds h hS hm4 he4 hb hCore hCount hG hN).1

/-- The eleven exponent has a uniform upper bound within the six-large
exterior window of either core. -/
theorem core45_eleven_le_20358_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → n.factorization 11 ≤ 20358 := by
  intro P T G hCount hG
  have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
  rcases hCases with ⟨_, _, hN⟩ | ⟨_, _, hN⟩ | ⟨_, _, hN⟩
  · have hCap := core45_eleven_le_20360_of_two_large_nonseeds h hS hm4 he4 hb hCore hCount hG hN
    omega
  · have hCap := core45_eleven_le_20360_of_two_large_nonseeds h hS hm4 he4 hb hCore hCount hG hN
    omega
  · exact core45_eleven_le_20358_of_three_large_nonseeds h hS hm4 he4 hb hCore hCount hG hN

/-- If each of the two large binary seed factors supplies a nonseed, the
eleven exponent is at most 10179 in the six-large exterior window. -/
theorem core45_eleven_le_10179_at_most_six_large_of_all_binary_suppliers {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 →
      (B.card = 2 → ∀ p ∈ B, ∃ r ∈ N, r ∣ p + 1) → e ≤ 10179 := by
  intro P T G m e B N hCount hG hAllB
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  rcases hCases with ⟨hBCard, _, hNCard⟩ | ⟨_, hECard, hNCard⟩ | ⟨_, _, hNCard⟩
  · obtain ⟨r, s, p, y, _, hNSet, hpB, hyE, _, _, _, hrDvd, hsDvd, _, _, _⟩ :=
      core45_two_large_nonseeds_have_binary_and_eleven_suppliers
        h hS hm4 he4 hb hCore hCount hG hNCard
    change N = {r, s} at hNSet
    change p ∈ B at hpB
    change y ∈ E at hyE
    have hrN : r ∈ N := by rw [hNSet]; exact Finset.mem_insert_self _ _
    have hsN : s ∈ N := by rw [hNSet]; simp
    obtain ⟨t, htN, htr, hts, _⟩ :=
      further_binary_supplied_of_cover h hS hm4 he4 hb hCore hBCard hpB hyE hrN hsN
        hrDvd hsDvd (hAllB hBCard)
    change t ∈ N at htN
    rw [hNSet] at htN
    simp only [Finset.mem_insert, Finset.mem_singleton] at htN
    exact (hts (htN.resolve_left htr)).elim
  · exact core45_eleven_le_10179_of_two_large_nonseeds_one_large_eleven
      h hS hm4 he4 hb hCore hCount hG hNCard hECard
  · exact (core45_eleven_bounds_of_three_large_nonseeds h hS hm4 he4 hb hCore hCount hG hNCard).2 hAllB

#print axioms core45_eleven_le_20358_of_three_large_nonseeds
#print axioms core45_eleven_le_20358_at_most_six_large
#print axioms core45_eleven_le_10179_at_most_six_large_of_all_binary_suppliers

end OMA.Erdos1052Z11ThreeLargeNonseedElevenCap
