import Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11Core45LowElevenRemainingNonseedWeight
import Erdos1052Z11Core45LowElevenThreeNonseeds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeThreeNonseedElevenTerminalBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
  (core45_six_large_three_nonseed_requires_eleven_link)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_six_large_small_binary_weight_bounds)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound
  (elevenTerminalExponent eleven_normalized_successor_le_pow)
open OMA.Erdos1052Z11Core45LowElevenRemainingNonseedWeight
  (core45_remaining_nonseed_weight_of_isolated_eleven_link)
open OMA.Erdos1052Z11Core45LowElevenThreeNonseeds
  (core45_three_nonseed_weight_of_two_in_eleven_cluster)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases
  (core45_six_large_three_nonseed_exterior_weight)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

/-- When the unique large eleven factor supplies one nonseed, its size
controls the binary exponent. A second nonseed in that cluster gives the
sharper bound with only one available binary supplier. -/
theorem core45_six_large_three_nonseed_eleven_terminal_bounds {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let far := ∀ c ∈ closePrimes, ¬ c ∣ n
    let L := elevenTerminalExponent e
    T.card ≤ 20 → G.card = 6 → B.card = 2 → E.card = 1 → N.card = 3 →
      (m / 2 ≤ 1920 + L) ∧ (far → m / 2 ≤ 1762 + L) ∧
      (∀ y ∈ E, ∀ r ∈ N, r ∣ y + 1 → ∀ q ∈ N, q ≠ r → (q ∣ y + 1 ∨ q ∣ r + 1) →
        m ≤ m / 4 + 1917 + L ∧ (far → m ≤ m / 4 + 1759 + L)) := by
  intro P T G m e B E N far L hCount hG hB hE hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let Y := (1 + 11 ^ e) / 122
  obtain ⟨⟨y, hyE, r, hrN, hrDvd⟩, heLo⟩ :=
    core45_six_large_three_nonseed_requires_eleven_link h hS hm4 he4 hb hCore hCount hG hB hE hN
  change 838 ≤ e at heLo
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hY1 : Y + 1 ≤ 2 ^ L := eleven_normalized_successor_le_pow (by omega) (by omega)
  have hPowLo : (11 : ℕ) ^ 2 ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
  have hYPos : 0 < Y := Nat.div_pos (by omega) (by decide)
  have hCap (z : ℕ) (hz : z ∈ E) : z + 1 ≤ 2 ^ L :=
    (Nat.add_le_add_right (Nat.le_of_dvd hYPos (Finset.mem_filter.mp hz).2) 1).trans hY1
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hyOdd : Odd y := by
    obtain ⟨hy, hyTwo⟩ := hP y (hGP (Finset.mem_of_mem_filter _ hyE))
    exact hy.odd_of_ne_two hyTwo
  have hrOdd : Odd r := by
    obtain ⟨hr, hrTwo⟩ := hP r (hGP (Finset.mem_of_mem_filter _ hrN))
    exact hr.odd_of_ne_two hrTwo
  have hrLe : r ≤ y := by
    have hLe := Nat.le_of_dvd (Nat.succ_pos y) hrDvd
    have hyMod := Nat.odd_iff.mp hyOdd
    have hrMod := Nat.odd_iff.mp hrOdd
    omega
  have hrW : w r ≤ L :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
      ((Nat.le_of_dvd (Nat.succ_pos r) pow_padicValNat_dvd).trans
        ((Nat.add_le_add_right hrLe 1).trans (hCap y hyE)))
  have hTwo (z : ℕ) (hz : z ∈ E) (p : ℕ) (hp : p ∈ N) (hpz : p ∣ z + 1)
      (q : ℕ) (hq : q ∈ N) (hqp : q ≠ p) (hPath : q ∣ z + 1 ∨ q ∣ p + 1) :
      (∑ p ∈ N, w p) ≤ m / 4 + L + 7 :=
    core45_three_nonseed_weight_of_two_in_eleven_cluster h hS hm4 he4 hb hCore
      hE hN z hz (hCap z hz) p hp hpz q hq hqp hPath
  have hNWeight : (∑ p ∈ N, w p) ≤ m / 2 + L + 10 := by
    by_cases hMore : ∃ q ∈ N, q ≠ r ∧ (q ∣ y + 1 ∨ q ∣ r + 1)
    · obtain ⟨q, hqN, hqr, hPath⟩ := hMore
      have hWeight := hTwo y hyE r hrN hrDvd q hqN hqr hPath
      omega
    · have hOnly (q : ℕ) (hq : q ∈ N) (hqr : q ≠ r) : ¬ (q ∣ y + 1 ∨ q ∣ r + 1) :=
        fun hPath => hMore ⟨q, hq, hqr, hPath⟩
      have hPair := core45_remaining_nonseed_weight_of_isolated_eleven_link h hS hm4 he4 hb hCore
        hE hN y hyE r hrN hOnly
      change (∑ p ∈ N.erase r, w p) ≤ m / 2 + 10 at hPair
      rw [← Finset.sum_erase_add N w hrN]
      omega
  have hVal := core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  change m = (∑ p ∈ S, w p) + (∑ p ∈ N, w p) + 382 at hVal
  obtain ⟨hAll, hFar⟩ := core45_six_large_small_binary_weight_bounds h hS hm4 he4 hb hCore hCount hG
  change (∑ p ∈ S, w p) ≤ 1528 at hAll
  change far → (∑ p ∈ S, w p) ≤ 1370 at hFar
  refine ⟨by omega, fun hAbsent => ?_, fun z hz p hp hpz q hq hqp hPath => ?_⟩
  · have hSmall := hFar hAbsent
    omega
  · have hWeight := hTwo z hz p hp hpz q hq hqp hPath
    refine ⟨by omega, fun hAbsent => ?_⟩
    have hSmall := hFar hAbsent
    omega

#print axioms core45_six_large_three_nonseed_eleven_terminal_bounds

end OMA.Erdos1052Z11Core45SixLargeThreeNonseedElevenTerminalBound
