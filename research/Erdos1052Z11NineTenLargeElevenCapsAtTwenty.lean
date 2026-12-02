import Erdos1052Z11AtMostTenLargeAtTwenty
import Erdos1052Z11EightLargeElevenPowerBound
import Erdos1052Z11NineTenLargeElevenExponentConstants

namespace OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11EightLargeElevenPowerBound (core45_eleven_power_bound_of_large_count)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- With nine or ten large exteriors at twenty, count the large factors
of the normalized eleven seed to bound the eleven exponent. -/
theorem core45_nine_ten_large_eleven_caps_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → 9 ≤ G.card → (G.card = 9 ∨ G.card = 10) ∧ 1 ≤ E.card ∧ E.card ≤ G.card - 3 ∧
      e ≤ nineTenLargeElevenCap true G.card E.card ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e ≤ nineTenLargeElevenCap false G.card E.card) := by
  intro P T G e E hCount hG
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  obtain ⟨_, hProfile, _, hProd, hFarProd⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  obtain ⟨_, _, hTotal, hBLo, hELo, hNLo⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount
      (show 6 ≤ G.card by omega)
  change G.card = 9 ∨ G.card = 10 at hProfile
  change B.card + E.card + N.card = G.card at hTotal
  change 2 ≤ B.card at hBLo
  change 1 ≤ E.card at hELo
  change 1 ≤ N.card at hNLo
  have hEHi : E.card ≤ G.card - 3 := by omega
  have hCap (close : Bool) (hSProd : (∏ p ∈ S, p) ≤ 10 ^ nineTenLargeSmallExponent close G.card) :
      e ≤ nineTenLargeElevenCap close G.card E.card := by
    let cap := nineTenLargeElevenCap close G.card E.card
    let M : ℕ := 10 ^ nineTenLargeSmallExponent close G.card
    let L := nineTenLargeRankScale close G.card
    obtain ⟨hScale, hCapMod, _, hCut⟩ := nine_ten_large_eleven_parameters close hProfile hELo hEHi
    have hPower : (11 : ℕ) ^ e ≤ 122 * M * L ^ (2 ^ (G.card + 1) - 2 ^ (G.card + 1 - E.card)) :=
      core45_eleven_power_bound_of_large_count (r := G.card + 1) (L := L) (M := M)
        h hS hm4 he4 hb hCore rfl hELo hSProd hScale
    change e % 4 = 2 at he4
    change cap % 4 = 2 at hCapMod
    change e ≤ cap
    by_contra! hAbove
    have hStep : cap + 4 ≤ e := by omega
    exact (hPower.trans_lt hCut).not_ge (Nat.pow_le_pow_right (by decide) hStep)
  exact ⟨hProfile, hELo, hEHi, hCap true hProd, fun hAbsent => hCap false (hFarProd hAbsent)⟩

/-- Uniform eleven exponent bounds in each of the nine- and ten-large profiles. -/
theorem core45_nine_ten_large_eleven_le_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → 9 ≤ G.card → e ≤ (if G.card = 9 then 497446 else 915218) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e ≤ (if G.card = 9 then 477098 else 874222)) := by
  intro P T G e hCount hG
  obtain ⟨hProfile, hELo, hEHi, hGeneral, hFar⟩ :=
    core45_nine_ten_large_eleven_caps_at_twenty h hS hm4 he4 hb hCore hCount hG
  exact ⟨hGeneral.trans (nine_ten_large_eleven_cap_le true hProfile hELo hEHi),
    fun hAbsent => (hFar hAbsent).trans (nine_ten_large_eleven_cap_le false hProfile hELo hEHi)⟩

#print axioms core45_nine_ten_large_eleven_caps_at_twenty
#print axioms core45_nine_ten_large_eleven_le_at_twenty

end OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty
