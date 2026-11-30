import Erdos1052Z11FarShortElevenNinePrefix
import Erdos1052Z11FarShortElevenTwoNonseed
import Erdos1052Z11LargePrimeOutsideBoundedPrefix
import Erdos1052Z11NearExactTwelveBinarySplit
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenFiveLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FarShortElevenTwoNonseed (core45_short_eleven_two_nonseed_above_two_e61)
open OMA.Erdos1052Z11FarShortElevenNinePrefix (core45_far_short_eleven_nine_prefix_bounds)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11LargePrimeOutsideBoundedPrefix (exists_large_factor_outside_prefix)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 5100

/-- A bounded nine-prime prefix and two large nonseed factors give a five-prime
partition for the common binary and eleven-adic seeds. -/
theorem core45_far_five_large_with_partition_of_prefix {n b : ℕ} {U N : Finset ℕ} {M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → U ⊆ T → U.card = 9 →
      (∀ p ∈ U, p < 2 * 10 ^ 61) → (∏ p ∈ U, p) ≤ M → M ≤ 10 ^ 264 →
      N ⊆ T \ U → N.card = 2 →
      (∀ r ∈ N, 2 * 10 ^ 61 < r ∧ ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e) →
      M * (4 * 10 ^ 60) ^ 3 < (1 + 11 ^ e) / 122 →
      ∃ H ⊆ T, H.card = 5 ∧ (∀ p ∈ H, 4 * 10 ^ 60 < p) ∧
        ∃ N' ⊆ H, N'.card = 2 ∧ (∀ r ∈ N', ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e) ∧
          ∀ p ∈ H \ N', p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let L : ℕ := 2 * 10 ^ 61
  let L₀ : ℕ := 4 * 10 ^ 60
  dsimp only
  intro hCount hU hUCard hUSmall hUProd hM hN hNCard hNInfo hYBig
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨hDvd, hXY⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hDvd
  change X.Coprime Y at hXY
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
  obtain ⟨A, B, hAB, hALo, hBLo, _, _⟩ := binary_quotient_two_factor_bounds
    hm4 (show 6 ≤ m by omega)
  change X = A * B at hAB
  have hABDiv : A * B ∣ ∏ p ∈ T, p := hAB ▸ hX
  have hCoprime := coprime_of_mul_dvd_prime_product hT hABDiv
  have hCut : 5 * (M * L ^ 7) < (2 : ℕ) ^ (2 * (m / 4)) := calc
    _ ≤ 5 * ((10 : ℕ) ^ 264 * L ^ 7) :=
      Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right (L ^ 7) hM)
    _ < (2 : ℕ) ^ 2502 := by decide +kernel
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hUFilter (D : ℕ) : (∏ p ∈ U.filter (· ∣ D), p) ≤ M := by
    refine (Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun p _ => Nat.zero_le p) ?_).trans hUProd
    intro p hp _
    exact (hT p (hU hp)).pos
  have hRest : (T \ (U ∪ ∅)).card ≤ 7 := by
    simpa only [Finset.union_empty] using
      (calc
        (T \ U).card = T.card - U.card := Finset.card_sdiff_of_subset hU
        _ = T.card - 9 := by rw [hUCard]
        _ ≤ 7 := Nat.sub_le_sub_right hCount 9)
  have large_factor {D : ℕ} (hDiv : D ∣ ∏ p ∈ T, p)
      (hDLo : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * D) :
      ∃ p ∈ T, p ∣ D ∧ L < p := by
    have hSize := Nat.lt_of_mul_lt_mul_left (hCut.trans_le hDLo)
    obtain ⟨p, hp, hpDiv, hpBig⟩ :=
      exists_large_factor_outside_prefix hT hU hRest (by simp) hDiv (hUFilter D) (by decide) hSize
    exact ⟨p, (Finset.mem_sdiff.mp hp).1, hpDiv, hpBig⟩
  obtain ⟨p, hp, hpA, hpBig⟩ := large_factor ((dvd_mul_right A B).trans hABDiv) hALo
  obtain ⟨q, hq, hqB, hqBig⟩ := large_factor ((dvd_mul_left B A).trans hABDiv) hBLo
  have hpX : p ∣ X := hAB.symm ▸ hpA.trans (dvd_mul_right A B)
  have hqX : q ∣ X := hAB.symm ▸ hqB.trans (dvd_mul_left B A)
  have hpq : p ≠ q := by
    intro hEq
    exact (hT p hp).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hpA) (hEq.symm ▸ hqB)
  have hqN : q ∉ N := fun hqN => (hNInfo q hqN).2.1 (hqX.trans hXDiv)
  have hpOut : p ∉ insert q N := fun hpMem => (Finset.mem_insert.mp hpMem).elim hpq
    (fun hpN => (hNInfo p hpN).2.1 (hpX.trans hXDiv))
  let G := insert p (insert q N)
  have hG : G ⊆ T :=
    Finset.insert_subset hp (Finset.insert_subset hq (hN.trans Finset.sdiff_subset))
  have hGCard : G.card = 4 := by
    change (insert p (insert q N)).card = _
    rw [Finset.card_insert_of_notMem hpOut, Finset.card_insert_of_notMem hqN, hNCard]
  have hGBig (r : ℕ) (hr : r ∈ G) : L < r := by
    simp only [G, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hrN
    · exact hpBig
    · exact hqBig
    · exact (hNInfo r hrN).1
  have hGNoY (r : ℕ) (hr : r ∈ G) : ¬ r ∣ Y := by
    simp only [G, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hrN
    · exact (hT r hp).coprime_iff_not_dvd.mp (hXY.coprime_dvd_left hpX)
    · exact (hT r hq).coprime_iff_not_dvd.mp (hXY.coprime_dvd_left hqX)
    · exact fun hDiv => (hNInfo r hrN).2.2 (hDiv.trans hYDiv)
  have hDisjoint : Disjoint U G := Finset.disjoint_left.mpr fun r hrU hrG =>
    (hUSmall r hrU).not_ge (hGBig r hrG).le
  have hTailCard : (T \ (U ∪ G)).card ≤ 3 := by
    calc
      _ = T.card - (U ∪ G).card := Finset.card_sdiff_of_subset (Finset.union_subset hU hG)
      _ = T.card - 13 := by rw [Finset.card_union_of_disjoint hDisjoint, hUCard, hGCard]
      _ ≤ 3 := Nat.sub_le_sub_right hCount 13
  obtain ⟨r, hr, hrY, hrBig⟩ :=
    exists_large_factor_outside_prefix hT hU hTailCard hGNoY hY (hUFilter Y) (by decide) hYBig
  have hrG : r ∉ G := fun hrG => (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right U hrG)
  let H := insert r G
  refine ⟨H, Finset.insert_subset (Finset.mem_sdiff.mp hr).1 hG, ?_, ?_, N,
    (Finset.subset_insert q N).trans ((Finset.subset_insert p (insert q N)).trans
      (Finset.subset_insert r G)), hNCard, (fun a ha => (hNInfo a ha).2), ?_⟩
  · change (insert r G).card = _
    rw [Finset.card_insert_of_notMem hrG, hGCard]
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | haG
    · exact hrBig
    · exact (by decide : L₀ ≤ L).trans_lt (hGBig a haG)
  · intro a ha
    obtain ⟨haH, haN⟩ := Finset.mem_sdiff.mp ha
    simp only [H, G, Finset.mem_insert] at haH
    rcases haH with rfl | rfl | rfl | haN'
    · exact Or.inr (hrY.trans hYDiv)
    · exact Or.inl (hpX.trans hXDiv)
    · exact Or.inl (hqX.trans hXDiv)
    · exact (haN haN').elim

/-- The short eleven-adic exponent gives the prefix and nonseed hypotheses
for the five large exterior primes. -/
theorem core45_far_short_eleven_five_large_with_partition {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → ∃ H ⊆ T, H.card = 5 ∧ (∀ p ∈ H, 4 * 10 ^ 60 < p) ∧
      ∃ N ⊆ H, N.card = 2 ∧ (∀ r ∈ N, ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e) ∧
        ∀ p ∈ H \ N, p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
  dsimp only
  intro hCount
  obtain ⟨U, hU, hUCard, hUSmall, hUWeight, hUProd⟩ :=
    core45_far_short_eleven_nine_prefix_bounds h hS hm4 he4 hb hCore hAbsent heShort hCount
  have hUSmall' : ∀ p ∈ U, p < 2 * 10 ^ 61 := fun p hp =>
    (hUSmall p hp).trans_le (by decide)
  obtain ⟨N, hN, hNCard, hNInfo⟩ := core45_short_eleven_two_nonseed_above_two_e61
    h hS hm4 he4 hb hCore heShort hCount hU hUCard
    (fun r hr => (hUSmall r hr).trans (by decide)) hUWeight
  have hYBig : (7 : ℕ) * 10 ^ 213 * (4 * 10 ^ 60) ^ 3 <
      (1 + 11 ^ (n.factorization 11)) / 122 := by
    rcases heShort with he | he <;> rw [he] <;> decide +kernel
  exact core45_far_five_large_with_partition_of_prefix h hS hm4 he4 hb hCore hCount
    hU hUCard hUSmall' hUProd (by decide +kernel) hN hNCard hNInfo hYBig

/-- Five large exteriors include two nonseeds. -/
theorem core45_far_short_eleven_five_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → ∃ H ⊆ T, H.card = 5 ∧ (∀ p ∈ H, 4 * 10 ^ 60 < p) ∧
      ∃ N ⊆ H, N.card = 2 ∧ ∀ r ∈ N, ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e := by
  dsimp only
  intro hCount
  obtain ⟨H, hH, hHCard, hBig, N, hN, hNCard, hNoSeed, _⟩ :=
    core45_far_short_eleven_five_large_with_partition h hS hm4 he4 hb hCore hAbsent heShort hCount
  exact ⟨H, hH, hHCard, hBig, N, hN, hNCard, hNoSeed⟩

#print axioms core45_far_five_large_with_partition_of_prefix
#print axioms core45_far_short_eleven_five_large_with_partition
#print axioms core45_far_short_eleven_five_large

end OMA.Erdos1052Z11FarShortElevenFiveLarge
