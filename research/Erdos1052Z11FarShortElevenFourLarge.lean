import Erdos1052Z11FarShortElevenTwoNonseed
import Erdos1052Z11FarShortElevenSeedFreePrefix
import Erdos1052Z11HigherBinaryHalfIndices
import Erdos1052Z11LargeQuotientFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenFourLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11FarShortElevenTwoNonseed (core45_short_eleven_two_large_nonseed)
open OMA.Erdos1052Z11FarShortElevenSeedFreePrefix (far_short_eleven_seed_free_prefix)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open private exists_large_factor_of_dvd_prime_product from Erdos1052Z11LargeQuotientFactors
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 13000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5100

/-- With the short eleven exponents, each seed supplies a large prime in
addition to the two large nonseed exteriors. -/
theorem core45_far_short_eleven_four_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ H ⊆ T, H.card = 4 ∧ ∀ p ∈ H, 10 ^ 39 < p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨hDvd, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hDvd
  change X.Coprime Y at hCoprime
  have hX : X ∣ ∏ p ∈ T, p := (dvd_mul_right X Y).trans hDvd
  have hY : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hDvd
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYDiv : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hXBig : ((10 : ℕ) ^ 39) ^ 16 < X :=
    (by decide +kernel : ((10 : ℕ) ^ 39) ^ 16 < (2 ^ 5006 + 1) / 5).trans_le
      (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right Nat.zero_lt_two hmLo) 1))
  obtain ⟨p, hp, hpX, hpBig⟩ := exists_large_factor_of_dvd_prime_product
    hT hCount (by decide +kernel) hX hXBig
  obtain ⟨U, hU, hUCard, hUSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  obtain ⟨N, hN, hNCard, hNInfo⟩ := core45_short_eleven_two_large_nonseed
    h hS hm4 he4 hb hCore heShort hCount hU hUCard hUSmall
  obtain ⟨F, hF, hFCard, hFInfo⟩ := far_short_eleven_seed_free_prefix
    h hS hm4 he4 hb hCore hAbsent heShort
  have hpN : p ∉ N := fun hPN => (hNInfo p hPN).2.1 (hpX.trans hXDiv)
  let G := insert p N
  have hG : G ⊆ T := Finset.insert_subset hp (hN.trans Finset.sdiff_subset)
  have hGCard : G.card = 3 := by
    rw [show G = insert p N from rfl, Finset.card_insert_of_notMem hpN, hNCard]
  have hGBig (r : ℕ) (hr : r ∈ G) : (10 : ℕ) ^ 39 < r := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hpBig
    · exact (hNInfo r hr).1
  have hFG : Disjoint F G := Finset.disjoint_left.mpr fun r hrF hrG =>
    (hFInfo r hrF).1.not_ge (hGBig r hrG).le
  let R := F ∪ G
  have hR : R ⊆ T := Finset.union_subset hF hG
  have hRCard : R.card = 6 := by
    rw [show R = F ∪ G from rfl, Finset.card_union_of_disjoint hFG, hFCard, hGCard]
  have hRNo (r : ℕ) (hr : r ∈ R) : ¬ r ∣ Y := by
    rcases Finset.mem_union.mp hr with hrF | hrG
    · exact fun hrY => (hFInfo r hrF).2.2 (hrY.trans hYDiv)
    · rcases Finset.mem_insert.mp hrG with hEq | hrN
      · subst r
        exact (hT p hp).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hpX)
      · exact fun hrY => (hNInfo r hrN).2.2 (hrY.trans hYDiv)
  have hCoprimeY : Y.Coprime (∏ r ∈ R, r) := Nat.Coprime.prod_right fun r hr =>
    ((hT r (hR hr)).coprime_iff_not_dvd.mpr (hRNo r hr)).symm
  have hYRest : Y ∣ ∏ p ∈ T \ R, p := by
    apply hCoprimeY.dvd_of_dvd_mul_right
    rwa [Finset.prod_sdiff hR]
  have hRest : (T \ R).card ≤ 10 := by
    rw [Finset.card_sdiff_of_subset hR, hRCard]
    omega
  have hYBig : ((10 : ℕ) ^ 39) ^ 10 < Y := by
    change e = 382 ∨ e = 386 at heShort
    dsimp only [Y]
    rcases heShort with he | he <;> rw [he] <;> decide +kernel
  obtain ⟨q, hq, _, hqBig⟩ := exists_large_factor_of_dvd_prime_product
    (fun r hr => hT r (Finset.mem_sdiff.mp hr).1) hRest (by decide +kernel) hYRest hYBig
  have hqG : q ∉ G := fun hqG => (Finset.mem_sdiff.mp hq).2 (Finset.mem_union_right F hqG)
  refine ⟨insert q G, Finset.insert_subset (Finset.mem_sdiff.mp hq).1 hG, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hqG, hGCard]
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hqBig
    · exact hGBig r hr

end OMA.Erdos1052Z11FarShortElevenFourLarge
