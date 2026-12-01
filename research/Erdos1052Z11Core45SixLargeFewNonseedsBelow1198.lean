import Erdos1052Z11Core45SixLargeFewNonseedsElevenLowerBound
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11FarSixteenElevenHalfIndexSieve

namespace OMA.Erdos1052Z11Core45SixLargeFewNonseedsBelow1198

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11Core45SixLargeIndexCases
  (sixLargeAtTwentyBinaryHalfIndices core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45SixLargeSmallElevenHeavyLink
  (core45_six_large_heavy_eleven_link_of_binary_or_single_nonseed)
open OMA.Erdos1052Z11SixLargeTwoBinarySingleNonseed
  (core45_six_large_two_binary_has_large_nonseed_supplier)
open OMA.Erdos1052Z11Core45SixLargeFewNonseedsElevenLowerBound
  (core45_six_large_eleven_ge_1138_of_few_nonseeds core45_six_large_eleven_ge_1198_of_heavy_link)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
  (core45_six_large_two_nonseed_eleven_prefix_bounds)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound (elevenTerminalExponent)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve
  (elevenSurvivors far_sixteen_eleven_half_index_survivors)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem eleven_half_window_below_599 :
    (elevenSurvivors.filter (fun t => 569 ≤ t ∧ t < 599)) = ({569, 587} : Finset ℕ) := by
  decide +kernel

private theorem restrict_binary_catalog {s L : ℕ} {xs : List ℕ}
    (hs : s ∈ sixLargeAtTwentyBinaryHalfIndices) (hSize : s ≤ L)
    (hCatalog : sixLargeAtTwentyBinaryHalfIndices.filter (fun s => decide (s ≤ L)) = xs) :
    s ∈ xs :=
  hCatalog ▸ List.mem_filter.mpr ⟨hs, decide_eq_true hSize⟩

/-- Below 1198, at most two large nonseeds leave just two eleven indices.
Both nonseeds reach the unique large eleven factor, and the binary
half-index lies in the corresponding short catalog. -/
theorem core45_six_large_few_nonseeds_below_1198 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let s := m / 2
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card ≤ 2 → e < 1198 →
      B.card = 3 ∧ E.card = 1 ∧ N.card = 2 ∧ (∀ p ∈ B, ∀ r ∈ N, ¬ r ∣ p + 1) ∧
      ((e = 1138 ∧ s ∈ [2657, 2659, 2897]) ∨ (e = 1174 ∧ s ∈ [2657, 2659, 2897, 2971])) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) →
        (e = 1138 ∧ s ∈ [2657, 2659]) ∨ (e = 1174 ∧ s ∈ [2657, 2659, 2897])) := by
  intro P T G m s e B E N hCount hG hNCap heHi
  change e % 4 = 2 at he4
  have reject (hCase : N.card = 1 ∨ (N.card = 2 ∧ ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1)) :
      False := by
    obtain ⟨y, hyE, r, _, hrDvd, hrWeight⟩ :=
      core45_six_large_heavy_eleven_link_of_binary_or_single_nonseed
        h hS hm4 he4 hb hCore hCount hG hCase
    exact heHi.not_ge (core45_six_large_eleven_ge_1198_of_heavy_link h hS hm4 he4 hb hCore hCount hG
      ⟨y, hyE, r, hrDvd, hrWeight⟩)
  have hNOne : N.card ≠ 1 := fun hOne => reject (Or.inl hOne)
  have hCases :
      (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
      (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
      (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
      (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) :=
    core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  have hN : N.card = 2 := by omega
  have hNoBinary (p : ℕ) (hp : p ∈ B) (r : ℕ) (hr : r ∈ N) : ¬ r ∣ p + 1 :=
    fun hd => reject (Or.inr ⟨hN, p, hp, r, hr, hd⟩)
  have hBTwo : B.card ≠ 2 := by
    intro hB
    obtain ⟨hProd, hmHi, _⟩ := core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG
    obtain ⟨p, hpB, r, hrN, hd, _⟩ :=
      core45_six_large_two_binary_has_large_nonseed_supplier h hS hm4 he4 hb hCore
        hCount hG hB hmHi hProd
    exact hNoBinary p hpB r hrN hd
  have hB : B.card = 3 := by omega
  have hE : E.card = 1 := by omega
  have heLo : 1138 ≤ e :=
    core45_six_large_eleven_ge_1138_of_few_nonseeds h hS hm4 he4 hb hCore hCount hG hNCap
  obtain ⟨hsMem, _, _, htPrime⟩ := core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG
  change s ∈ sixLargeAtTwentyBinaryHalfIndices at hsMem
  have ht : (e / 2).Prime := htPrime hE
  have htLo : 569 ≤ e / 2 := by omega
  have htHi : e / 2 < 599 := by omega
  have heCases : e = 1138 ∨ e = 1174 := by
    rcases far_sixteen_eleven_half_index_survivors ht (by omega) (by omega) with hKeep | hSmall
    · have htMem : e / 2 ∈ elevenSurvivors.filter (fun t => 569 ≤ t ∧ t < 599) :=
        Finset.mem_filter.mpr ⟨hKeep, htLo, htHi⟩
      rw [eleven_half_window_below_599] at htMem
      simp only [Finset.mem_insert, Finset.mem_singleton] at htMem
      omega
    · obtain ⟨d, hd, hdHi, hdDvd⟩ := hSmall
      rw [show 2 * (e / 2) = e by omega] at hdDvd
      exact ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
        (hdHi.trans_le (by decide))).2 hdDvd).elim
  obtain ⟨_, hNoBound, hFarBound⟩ :=
    core45_six_large_two_nonseed_eleven_prefix_bounds h hS hm4 he4 hb hCore hCount hG hE hN
  have hmCap : m ≤ 1913 + elevenTerminalExponent e := (hNoBound hNoBinary).2
  refine ⟨hB, hE, hN, hNoBinary, ?_, ?_⟩
  · rcases heCases with he | he
    · have hL : elevenTerminalExponent e = 3934 := by rw [he]; decide
      rw [hL] at hmCap
      exact Or.inl ⟨he, restrict_binary_catalog (L := 2923) hsMem (by dsimp [s]; omega) (by decide +kernel)⟩
    · have hL : elevenTerminalExponent e = 4058 := by rw [he]; decide
      rw [hL] at hmCap
      exact Or.inr ⟨he, restrict_binary_catalog (L := 2985) hsMem (by dsimp [s]; omega) (by decide +kernel)⟩
  · intro hAbsent
    have hmFar : m ≤ 1755 + elevenTerminalExponent e := (hFarBound hAbsent).2 hNoBinary
    rcases heCases with he | he
    · have hL : elevenTerminalExponent e = 3934 := by rw [he]; decide
      rw [hL] at hmFar
      exact Or.inl ⟨he, restrict_binary_catalog (L := 2844) hsMem (by dsimp [s]; omega) (by decide +kernel)⟩
    · have hL : elevenTerminalExponent e = 4058 := by rw [he]; decide
      rw [hL] at hmFar
      exact Or.inr ⟨he, restrict_binary_catalog (L := 2906) hsMem (by dsimp [s]; omega) (by decide +kernel)⟩

#print axioms core45_six_large_few_nonseeds_below_1198

end OMA.Erdos1052Z11Core45SixLargeFewNonseedsBelow1198
