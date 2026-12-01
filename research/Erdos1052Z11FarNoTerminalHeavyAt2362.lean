import Erdos1052Z11FarThreeHeavySourcesAt2362
import Erdos1052Z11ExactOddSuccessorSupport
import Erdos1052Z11ExteriorSuccessorOddSupport
import Erdos1052Z11FarTerminalHeavySupportShapesAt2362
import Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362
import Erdos1052Z11TerminalHeavyWeightsAt2362
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNoTerminalHeavyAt2362

open scoped BigOperators
open private free from Erdos1052Z11Core45FarSieveData
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreeHeavySourcesAt2362 (core45_far_three_heavy_sources_at_2362)
open OMA.Erdos1052Z11FarThreeHeavySmallExteriorsAt2362 (core45_far_two_small_seeds_three_heavy_at_2362)
open OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty (core45_single_large_nonseed_at_2362_at_twenty)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11HighSmallExteriorCatalog (highSmallExteriorCatalog)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11TerminalHeavySupportAt2362 (odd_part_limit_cap_at_2362)
open OMA.Erdos1052Z11TerminalOddDataAt2362 (eleven_terminal_odd_part_data_at_2362)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11ExactOddSuccessorSupport (core45_exact_odd_successor_support)
open OMA.Erdos1052Z11ExteriorSuccessorOddSupport (core45_far_odd_support_card_le)
open OMA.Erdos1052Z11FarTerminalHeavySupportShapesAt2362 (far_terminal_heavy_support_shapes_at_2362)
open OMA.Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362 (far_terminal_heavy_multiplier_mem)
open OMA.Erdos1052Z11TerminalHeavyWeightsAt2362 (no_terminal_heavy_weight_at_2362)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6400

/-- With exactly two small seed divisors in the distant profile and
one large exterior outside both seeds, all three heavy small exteriors
are supplied by large seed factors. -/
theorem core45_far_three_heavy_large_seed_sources_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → K.card = 2 →
      ∃ U ⊆ S, U.card = 9 ∧ (∀ p ∈ U, p ∈ farNinePrimeList) ∧ Disjoint U K ∧
        let R := S \ (U ∪ K)
        R.card = 3 ∧ (∀ p ∈ R, p ∈ highSmallExteriorCatalog ∧
          (∀ r ∈ N, ¬ p ∣ r + 1) ∧ ∃ q ∈ G \ N, p ∣ q + 1) ∧
          ∀ r ∈ N, ∃ (q j : ℕ) (F : Finset ℕ),
            let D := T.filter (fun p => p ∣ q)
            r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q ∧ 0 < q ∧
              q ≤ oddPartLimit2362 (padicValNat 2 (r + 1)) ∧ F ⊆ free b ∧
              q = 11 ^ j * (∏ p ∈ F, p) * (∏ p ∈ D, p) ∧ D ⊆ U ∧ D.card ≤ 2 := by
  intro P T G S m e N X Y K hCount hG hOne hK
  obtain ⟨U, hUS, hUCount, hPrefix, hDisjoint, hRCount, hSources, _, _⟩ :=
    core45_far_three_heavy_sources_at_2362 h hS hm4 he4 hb hCore hAbsent he hCount hG hOne hK
  have hNWeights :=
    (core45_far_two_small_seeds_three_heavy_at_2362 h hS hm4 he4 hb hCore hAbsent he hCount hG hOne hK).2.2.1
  let R := S \ (U ∪ K)
  change ∀ p ∈ R, p ∈ highSmallExteriorCatalog ∧ ∃ q ∈ G, p ∣ q + 1 at hSources
  obtain ⟨r, hrSingleton, _, y, _, hry, hrDiv, hyY⟩ :=
    core45_single_large_nonseed_at_2362_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
  change N = {r} at hrSingleton
  have hrN : r ∈ N := by rw [hrSingleton]; exact Finset.mem_singleton_self r
  have hrT : r ∈ T := Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hrN)
  have hrP := (Finset.mem_sdiff.mp hrT).1
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hrPrime := (hP r hrP).1
  have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hrT
  let w := padicValNat 2 (r + 1)
  have hw : 3995 ≤ w ∧ w ≤ 4035 := ⟨(hNWeights r hrN).1, (hNWeights r hrN).2.1⟩
  have hYEq : Y = elevenSeed2362 := by
    change (1 + 11 ^ n.factorization 11) / 122 = elevenSeed2362
    rw [he]
    rfl
  have hySeed : y ∣ elevenSeed2362 := hYEq ▸ hyY
  obtain ⟨hResidue, hLimit⟩ := odd_part_limit_cap_at_2362 hw.1
  obtain ⟨q, hrPow, hQPos, hQ⟩ := eleven_terminal_odd_part_data_at_2362 hrPrime.two_le hry hrDiv hySeed hResidue
  change r + 1 = 2 ^ w * q at hrPow
  change q ≤ oddPartLimit2362 w at hQ
  have hQCap := hQ.trans hLimit
  let D := T.filter (fun p => p ∣ q)
  obtain ⟨j, F, hF, hShape⟩ := core45_exact_odd_successor_support h hS hm4 he4 hb hCore hrT hrPow
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    change (122 : ℕ) ∣ 1 + 11 ^ n.factorization 11
    rw [he]
    decide +kernel
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ := facts hP (supported_eleven (e := e)) E
  have hDSub : D ⊆ U ∪ R := by
    intro d hd
    obtain ⟨hdT, hdQ⟩ := Finset.mem_filter.mp hd
    have hdP := (Finset.mem_sdiff.mp hdT).1
    obtain ⟨hdPrime, hdTwo⟩ := hP d hdP
    have hdEleven := (Finset.mem_filter.mp hdP).2
    have hdSucc : d ∣ r + 1 := hrPow.symm ▸ hdQ.mul_left _
    have hdNoX : ¬ d ∣ 2 ^ m + 1 := fun hSeed => hNoBinary d hdPrime hdTwo hdEleven hSeed r hrP hdSucc
    have hdNoY : ¬ d ∣ 1 + 11 ^ e := fun hSeed => hNoEleven d hdPrime hdTwo hdEleven hSeed r hrP hdSucc
    by_cases hdBig : 10 ^ 45 < d
    · have hdN : d ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdT, hdBig⟩, hdNoX, hdNoY⟩
      have hdEq : d = r := Finset.mem_singleton.mp (hrSingleton ▸ hdN)
      subst d
      exact (hrPrime.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_refl r)).2 hdSucc))).elim
    have hdS : d ∈ S := Finset.mem_filter.mpr ⟨hdT, Nat.le_of_not_gt hdBig⟩
    by_cases hdU : d ∈ U
    · exact Finset.mem_union_left _ hdU
    have hdK : d ∉ K := by
      intro hdK
      rcases (Finset.mem_filter.mp hdK).2 with hdX | hdY
      · exact hdNoX (hdX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
      · exact hdNoY (hdY.trans (Nat.div_dvd_of_dvd h122))
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hdS, fun hin => (Finset.mem_union.mp hin).elim hdU hdK⟩)
  have hrEq : r = nonseedValue2362 w q := by
    rw [nonseedValue2362, ← hrPow, Nat.add_sub_cancel]
  have hNone (p : ℕ) (hp : p ∈ R) : ¬ p ∣ r + 1 := by
    intro hpSucc
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
    have hpT := Finset.mem_of_mem_filter _ hpS
    have hpP := (Finset.mem_sdiff.mp hpT).1
    obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
    rw [hrPow] at hpSucc
    have hpQ := (hpPrime.dvd_mul.mp hpSucc).resolve_left fun hpDvd =>
      hpTwo ((Nat.prime_dvd_prime_iff_eq hpPrime Nat.prime_two).mp (hpPrime.dvd_of_dvd_pow hpDvd))
    have hpD : p ∈ D := Finset.mem_filter.mpr ⟨hpT, hpQ⟩
    obtain ⟨hj, _, hCases⟩ := far_terminal_heavy_support_shapes_at_2362 hb hF hDSub hPrefix
      (fun a ha => (hSources a ha).1) (Finset.mem_inter.mpr ⟨hpD, hp⟩) hShape hQCap
    have hCheck (A : ℕ) (hA : A ∈ farTwoFreeMultiplierList ∨ A ∈ farNinePrimeList)
        (hEq : q = 11 ^ j * (p * A)) : False := by
      have hALow : p * A ≤ q := by
        rw [hEq]
        exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
      have hB := far_terminal_heavy_multiplier_mem (hSources p hp).1 hA (hALow.trans hQCap)
      rw [hEq] at hQ hrEq
      exact no_terminal_heavy_weight_at_2362 hw hj hB hQ hrEq hrMod hry hrDiv hySeed
    rcases hCases with ⟨A, hA, hEq⟩ | ⟨A, hA, _, hEq⟩
    · exact hCheck A (Or.inl hA) hEq
    · exact hCheck A (Or.inr hA) hEq
  refine ⟨U, hUS, hUCount, hPrefix, hDisjoint, hRCount, ?_, ?_⟩
  · intro p hp
    obtain ⟨hMem, s, hsG, hsDvd⟩ := hSources p hp
    have hNo (t : ℕ) (htN : t ∈ N) : ¬ p ∣ t + 1 := by
      have htEq : t = r := Finset.mem_singleton.mp (hrSingleton ▸ htN)
      subst t
      exact hNone p hp
    exact ⟨hMem, hNo, s, Finset.mem_sdiff.mpr ⟨hsG, fun hsN => hNo s hsN hsDvd⟩, hsDvd⟩
  · intro s hsN
    have hsEq : s = r := Finset.mem_singleton.mp (hrSingleton ▸ hsN)
    subst s
    have hDU : D ⊆ U := by
      intro p hp
      rcases Finset.mem_union.mp (hDSub hp) with hpU | hpR
      · exact hpU
      · have hpDvd : p ∣ q := (Finset.mem_filter.mp hp).2
        exact (hNone p hpR (hrPow.symm ▸ hpDvd.mul_left _)).elim
    have hSmall : D.card ≤ 2 := core45_far_odd_support_card_le (k := 2)
      h hS hm4 he4 hb hCore hAbsent hrPow (hQCap.trans_lt (by decide +kernel))
    exact ⟨q, j, F, hrPow, hQPos, hQ, hF, hShape, hDU, hSmall⟩

#print axioms core45_far_three_heavy_large_seed_sources_at_2362

end OMA.Erdos1052Z11FarNoTerminalHeavyAt2362
