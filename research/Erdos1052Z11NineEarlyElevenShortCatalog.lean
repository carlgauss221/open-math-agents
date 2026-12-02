import Erdos1052Z11NineLargeElevenHalfPrimeAtTwenty
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarSixteenElevenHalfIndexSieve
import Erdos1052Z11FiveLargeElevenWitnesses
import Erdos1052Z11SmallSeedDivisorsAt503And2591
import Erdos1052Z11ElevenHalf521Obstruction
import Erdos1052Z11ElevenHalf613Obstruction
import Erdos1052Z11ElevenHalf641Obstruction
import Erdos1052Z11SmallElevenDivisorsThrough1726
import Erdos1052Z11ElevenHalf827Obstruction
import Erdos1052Z11SmallElevenDivisorsBelow2362
import Erdos1052Z11LowElevenSuccessorWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineEarlyElevenShortCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineLargeElevenHalfPrimeAtTwenty
  (core45_nine_large_eleven_half_prime_at_twenty)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve
  (elevenSurvivors far_sixteen_eleven_half_index_survivors)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses (five_large_eleven_divisor_of_mem)
open OMA.Erdos1052Z11SmallSeedDivisorsAt503And2591 (core45_eleven_half_ne_503)
open OMA.Erdos1052Z11ElevenHalf521Obstruction (core45_eleven_half_ne_521)
open OMA.Erdos1052Z11ElevenHalf613Obstruction (core45_eleven_half_ne_613)
open OMA.Erdos1052Z11ElevenHalf641Obstruction (core45_eleven_half_ne_641)
open OMA.Erdos1052Z11SmallElevenDivisorsThrough1726
  (core45_eleven_half_ne_811 core45_eleven_half_ne_839 core45_eleven_half_ne_863)
open OMA.Erdos1052Z11ElevenHalf827Obstruction (core45_eleven_half_ne_827)
open OMA.Erdos1052Z11SmallElevenDivisorsBelow2362 (core45_eleven_half_ne_1061 core45_eleven_half_ne_1097)
open OMA.Erdos1052Z11LowElevenSuccessorWeight
  (low_eleven_successor_weight_impossible shortElevenSuccessorWeightCutoff
    short_eleven_successor_weight_impossible)
open private halfIndexData from Erdos1052Z11FarSixteenElevenHalfIndexSieve

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem short_survivor_cases {t : ℕ} (ht : t ∈ elevenSurvivors) (hHi : t ≤ 1131) :
    2 * t ∈ ([898, 914, 1138, 1214, 1294, 1574, 1646, 1658, 1906, 1954] : List ℕ) ∨
      t ∈ ([419, 421, 503, 521, 587, 613, 641, 811, 827, 839, 863, 1061, 1097] : List ℕ) := by
  change t ∈ ((halfIndexData.filter fun row => row.2 == 0).map Prod.fst).toFinset at ht
  obtain ⟨⟨s, d⟩, hRow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  obtain ⟨hRow, hRetained⟩ := List.mem_filter.mp hRow
  have hChecked : (halfIndexData.all fun row => decide (row.2 = 0 → row.1 ≤ 1131 →
      2 * row.1 ∈ ([898, 914, 1138, 1214, 1294, 1574, 1646, 1658, 1906, 1954] : List ℕ) ∨
        row.1 ∈ ([419, 421, 503, 521, 587, 613, 641, 811, 827, 839, 863, 1061, 1097] : List ℕ))) =
      true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hChecked (s, d) hRow)) (beq_iff_eq.mp hRetained) hHi

/-- A short eleven exponent with a sufficiently heavy direct child belongs to the ten-entry catalog. -/
theorem core45_nine_early_eleven_short_catalog {n b y z r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 9 → e ≤ 2262 → 122 * (y * z) = 1 + 11 ^ e →
      r ∣ y + 1 → 1472 ≤ padicValNat 2 (r + 1) →
      e ∈ ([898, 914, 1138, 1214, 1294, 1574, 1646, 1658, 1906, 1954] : List ℕ) := by
  intro P T G e hCount hNine heHi hRaw hrDvd hwLo
  let t := e / 2
  change e % 4 = 2 at he4
  have heEq : 2 * t = e := by dsimp only [t]; omega
  have hy : 1 ≤ y := by
    apply Nat.pos_of_ne_zero
    intro hZero
    simp only [hZero, zero_mul, mul_zero] at hRaw
    exact Nat.one_ne_zero (Nat.eq_zero_of_add_eq_zero hRaw.symm).1
  have hSeed : (122 * z) * y = 1 + 11 ^ e := by
    rwa [show (122 * z) * y = 122 * (y * z) by ac_rfl]
  have hPower (k : ℕ) (hk : k ≤ 1472) : (2 : ℕ) ^ k ∣ r + 1 :=
    (pow_dvd_pow 2 (hk.trans hwLo)).trans pow_padicValNat_dvd
  have heLo : 838 ≤ e := by
    have hCases : e = 382 ∨ e = 386 ∨ 838 ≤ e :=
      (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    rcases hCases with h382 | h386 | hHigh
    · exact (low_eleven_successor_weight_impossible (Or.inl h382) hy hSeed hrDvd
        (hPower 737 (by decide))).elim
    · exact (low_eleven_successor_weight_impossible (Or.inr h386) hy hSeed hrDvd
        (hPower 737 (by decide))).elim
    · exact hHigh
  have hNoShort (he : e = 838 ∨ e = 842) : False := by
    have hCut : shortElevenSuccessorWeightCutoff e ≤ 1472 := by
      rcases he with h838 | h842
      · rw [h838]
        decide
      · rw [h842]
        decide
    exact short_eleven_successor_weight_impossible (he.imp id Or.inl) hy hSeed hrDvd (hPower _ hCut)
  have hNoSmall {d : ℕ} (hd : 1 < d) (hdHi : d < 10 ^ 19)
      (hDvd : d ∣ (1 + 11 ^ (2 * t)) / 122) : False := by
    rw [heEq] at hDvd
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans (by decide))).2 hDvd
  have htPrime : t.Prime := core45_nine_large_eleven_half_prime_at_twenty h hS hm4 he4 hb hCore
    hCount hNine
  have htHi : t ≤ 1131 := by omega
  have htMem : t ∈ elevenSurvivors :=
    (far_sixteen_eleven_half_index_survivors htPrime (by omega) (by omega)).resolve_right
      (fun ⟨_, hd, hdHi, hDvd⟩ => hNoSmall hd hdHi hDvd)
  rcases short_survivor_cases htMem htHi with hKeep | hExclude
  · rwa [heEq] at hKeep
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hExclude
  exfalso
  rcases hExclude with h419 | h421 | h503 | h521 | h587 | h613 | h641 | h811 | h827 |
    h839 | h863 | h1061 | h1097
  · exact hNoShort (Or.inl (by omega))
  · exact hNoShort (Or.inr (by omega))
  · exact core45_eleven_half_ne_503 h hS hm4 he4 hb hCore h503
  · exact core45_eleven_half_ne_521 h hS hm4 he4 hb hCore h521
  · obtain ⟨d, hd, hdHi, hDvd⟩ := five_large_eleven_divisor_of_mem (t := 587) (by decide)
      (by decide +kernel)
    exact hNoSmall hd hdHi (by simpa only [h587] using hDvd)
  · exact core45_eleven_half_ne_613 h hS hm4 he4 hb hCore h613
  · exact core45_eleven_half_ne_641 h hS hm4 he4 hb hCore h641
  · exact core45_eleven_half_ne_811 h hS hm4 he4 hb hCore h811
  · exact core45_eleven_half_ne_827 h hS hm4 he4 hb hCore h827
  · exact core45_eleven_half_ne_839 h hS hm4 he4 hb hCore h839
  · exact core45_eleven_half_ne_863 h hS hm4 he4 hb hCore h863
  · exact core45_eleven_half_ne_1061 h hS hm4 he4 hb hCore h1061
  · exact core45_eleven_half_ne_1097 h hS hm4 he4 hb hCore h1097

#print axioms core45_nine_early_eleven_short_catalog

end OMA.Erdos1052Z11NineEarlyElevenShortCatalog
