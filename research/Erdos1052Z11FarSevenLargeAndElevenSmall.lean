import Erdos1052Z11FarExcludeEightLargeOfChecks
import Erdos1052Z11FarEightTightRowsB34
import Erdos1052Z11FarExcludeSixteenExterior

namespace OMA.Erdos1052Z11FarSevenLargeAndElevenSmall

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeAtMostSixLarge (core45_at_least_seven_large_at_eighteen)
open OMA.Erdos1052Z11FarExcludeEightLargeOfChecks (core45_far_seven_above_1e34_of_checked_heads)
open OMA.Erdos1052Z11FarEightTightRowsB34 (checked_far_eight_tight_head_b34)
open OMA.Erdos1052Z11FarExcludeSixteenExterior (core45_far_eighteen_exteriors)
open OMA.Erdos1052Z11FarTenSmallOfSevenLarge (core45_far_ten_small_of_seven_large)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

/-- In a far profile with at most eighteen exteriors, exactly seven exceed `10^34`. -/
theorem core45_far_seven_above_1e34 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 34 < p)).card = 7 :=
  core45_far_seven_above_1e34_of_checked_heads h hS hm4 he4 hb hCore hAbsent
    (checked_far_eight_tight_head_b34 hb)

/-- The seven large exteriors exceed `10^45`. The other eleven are at most
`10^34` and contribute at most 918 to the sum of successor valuations. -/
theorem core45_far_seven_large_and_eleven_small {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → T.card = 18 ∧ G.card = 7 ∧ S.card = 11 ∧
      (∀ p ∈ S, p ≤ 10 ^ 34) ∧ (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 918 := by
  intro P T G S hCount
  have hLo := core45_far_eighteen_exteriors h hS hm4 he4 hb hCore hAbsent
  change 18 ≤ T.card at hLo
  have hGLo := core45_at_least_seven_large_at_eighteen h hS hm4 he4 hb hCore hCount
  change 7 ≤ G.card at hGLo
  let H := T.filter (fun p => (10 : ℕ) ^ 34 < p)
  have hH : H.card = 7 := core45_far_seven_above_1e34 h hS hm4 he4 hb hCore hAbsent hCount
  have hGH : G ⊆ H := by
    intro p hp
    obtain ⟨hpT, hpG⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpT, (by decide : (10 : ℕ) ^ 34 ≤ 10 ^ 45).trans_lt hpG⟩
  have hEq : G = H := Finset.eq_of_subset_of_card_le hGH (hH.trans_le hGLo)
  have hGCard : G.card = 7 := hEq ▸ hH
  have hSumCard : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card = 11 := by omega
  have hSmall (p : ℕ) (hp : p ∈ S) : p ≤ 10 ^ 34 := by
    obtain ⟨hpT, hpHi⟩ := Finset.mem_filter.mp hp
    by_contra! hpBig
    have hpH : p ∈ H := Finset.mem_filter.mpr ⟨hpT, hpBig⟩
    have hpG : p ∈ G := hEq ▸ hpH
    exact hpHi.not_gt (Finset.mem_filter.mp hpG).2
  obtain ⟨_, U, hUT, hUCard, hUShort, hUWeight⟩ :=
    core45_far_ten_small_of_seven_large h hS hm4 he4 hb hCore hAbsent hCount hGLo
  have hUS : U ⊆ S := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨hUT hp, (hUShort p hp).le.trans (by decide)⟩
  have hDiff : (S \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hVal (p : ℕ) (hp : p ∈ S \ U) : padicValNat 2 (p + 1) ≤ 112 := by
    by_contra! hVal
    have hDvd : (2 : ℕ) ^ 113 ∣ p + 1 :=
      (pow_dvd_pow 2 (show 113 ≤ padicValNat 2 (p + 1) by omega)).trans pow_padicValNat_dvd
    have hHi : p + 1 < (2 : ℕ) ^ 113 :=
      (Nat.add_le_add_right (hSmall p (Finset.mem_sdiff.mp hp).1) 1).trans_lt (by decide)
    exact hHi.not_ge (Nat.le_of_dvd (Nat.succ_pos p) hDvd)
  have hRest : (∑ p ∈ S \ U, padicValNat 2 (p + 1)) ≤ 112 := calc
    _ ≤ ∑ _p ∈ S \ U, 112 := Finset.sum_le_sum hVal
    _ = 112 := by rw [Finset.sum_const, hDiff, one_nsmul]
  refine ⟨by omega, hGCard, hSCard, hSmall, ?_⟩
  rw [← Finset.sum_sdiff hUS]
  omega

#print axioms core45_far_seven_above_1e34
#print axioms core45_far_seven_large_and_eleven_small

end OMA.Erdos1052Z11FarSevenLargeAndElevenSmall
