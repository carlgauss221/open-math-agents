import Erdos1052Z11NineDirectElevenEliminationArithmetic
import Erdos1052Z11NineDirectElevenNoSmallElevenCongruence
import Erdos1052Z11NineDirectElevenGlobalBinaryGaps
import Erdos1052Z11NineDirectElevenLeafWeights
import Erdos1052Z11NineFourTwoDirectEleven
import Erdos1052Z11NineTenLargeBinaryCapsAllEleven

namespace OMA.Erdos1052Z11NineAtLeastTwoLargeEleven

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineDirectElevenLeafWeights (core45_nine_direct_eleven_leaf_cofactors)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTwoNonseedElevenPowerBound (two_direct_nonseeds_eleven_power_lt)
open OMA.Erdos1052Z11NineTwoNonseedElevenCapConstants
  (two_direct_nonseeds_eleven_le_125266 near_correction_lt_eleven_pow_491)
open OMA.Erdos1052Z11NineDirectElevenGlobalBinaryGaps
  (eleven_direct_global_lower_gap eleven_direct_global_upper_gap)
open OMA.Erdos1052Z11NineDirectElevenNoSmallElevenCongruence (direct_eleven_no_small_congruence)
open OMA.Erdos1052Z11NineDirectElevenEliminationArithmetic (two_direct_eleven_no_terminal_pair)
open OMA.Erdos1052Z11NineExcludeOneElevenTwoNonseeds (core45_nine_one_eleven_remaining_counts)
open OMA.Erdos1052Z11NineExcludeElevenChain (core45_nine_three_nonseed_direct_eleven_pair)
open OMA.Erdos1052Z11NineFourTwoDirectEleven (core45_nine_four_two_direct_eleven)
open OMA.Erdos1052Z11NineElevenNotSingleLeaf (core45_nine_eleven_not_single_leaf)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 9000

/-- The sole large factor of the eleven seed cannot have two direct terminal successors. -/
theorem core45_nine_no_direct_eleven_leaf_pair {n b r s : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let C (x : ℕ) := G.filter (fun q => q ∣ x + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → r ≠ s →
      C Y = {r, s} → C r = ∅ → C s = ∅ → False := by
  intro P T G e Y E C hCount hNine hOne hrs hCY hCr hCs
  let m := padicValNat 2 n
  let w (x : ℕ) := padicValNat 2 (x + 1)
  have hYG : Y ∈ G :=
    (core45_nine_eleven_not_single_leaf h hS hm4 he4 hb hCore hCount hNine hOne).1
  obtain ⟨hr, hs, A, D, F, hA, hD, hF, hCap, hRaw, hR, hS', hBudget, heLo⟩ :=
    core45_nine_direct_eleven_leaf_cofactors h hS hm4 he4 hb hCore
      hCount hNine hOne hYG hrs hCY hCr hCs
  change w r + w s + 386 ≤ m at hBudget
  have hm := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore
    hCount (show 9 ≤ G.card by omega)).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hm
  simp only [hNine, if_true] at hm
  have hPower := two_direct_nonseeds_eleven_power_lt (L := 490) (q := m - 386)
    hr hs hA hD hF hCap near_correction_lt_eleven_pow_491
    (show 491 ≤ e by omega) (show w r + w s ≤ m - 386 by omega) hRaw hR hS'
  have heHi : e ≤ 125266 := two_direct_nonseeds_eleven_le_125266 hm he4 hPower
  exact two_direct_eleven_no_terminal_pair hr hs hA hD hF hCap heLo
    (show w r + w s ≤ 213670 by omega) hRaw hR hS'
    (eleven_direct_global_lower_gap heLo heHi he4) (eleven_direct_global_upper_gap heLo heHi he4)
    direct_eleven_no_small_congruence

/-- With nine large exterior primes and at most twenty exteriors,
at least two of the large primes divide the normalized eleven seed. -/
theorem core45_nine_at_least_two_large_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 20 → G.card = 9 → 2 ≤ E.card := by
  intro P T G E hCount hNine
  have hPositive := (core45_nine_ten_large_eleven_caps_at_twenty h hS hm4 he4 hb hCore
    hCount (show 9 ≤ G.card by omega)).2.1
  change 1 ≤ E.card at hPositive
  by_contra! hTooFew
  have hOne : E.card = 1 := by omega
  rcases core45_nine_one_eleven_remaining_counts h hS hm4 he4 hb hCore hCount hNine hOne with
    ⟨_, hThree⟩ | ⟨_, hFour⟩
  · obtain ⟨r, s, _, _, _, hrs, _, _, _, _, _, _, _, hCs, _, hCY, hCr⟩ :=
      core45_nine_three_nonseed_direct_eleven_pair h hS hm4 he4 hb hCore hCount hNine hOne hThree
    exact core45_nine_no_direct_eleven_leaf_pair h hS hm4 he4 hb hCore
      hCount hNine hOne hrs hCY hCr hCs
  · obtain ⟨r, s, _, _, _, _, _, hrs, _, _, _, _, _, _, _, _, _, _, hCY, hCr, hCs, _⟩ :=
      core45_nine_four_two_direct_eleven h hS hm4 he4 hb hCore hCount hNine hOne hFour
    exact core45_nine_no_direct_eleven_leaf_pair h hS hm4 he4 hb hCore
      hCount hNine hOne hrs hCY hCr hCs

#print axioms core45_nine_no_direct_eleven_leaf_pair
#print axioms core45_nine_at_least_two_large_eleven

end OMA.Erdos1052Z11NineAtLeastTwoLargeEleven
