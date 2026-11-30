import Erdos1052Z11ThirdExteriorAfterCore45
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11FarPrefixSeedCandidates
import Erdos1052Z11FarSeedIndex842465452428012702013
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarPrefixSeedExclusions

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11ThirdExteriorCandidates (thirdCandidates)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ThirdExteriorAfterCore45 (far_third_prime_cases)
open OMA.Erdos1052Z11Core45SeedSmallOrders
  (binary_small_prime_not_dvd eleven_small_orders_not_dvd five_dvd_binary_seed
    sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11FarPrefixSeedCandidates
  (far_candidate_not_dvd_binary far_candidate_dvd_eleven_eq)
open OMA.Erdos1052Z11FarSeedIndex842465452428012702013 (eleven_early_candidate_forces_index)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45BinaryHalfPrimeDivisors
  (core45_binary_2426_and_half_prime_or_ge_2942738)
open OMA.Erdos1052Z11Core45ElevenIndicesBelow97
  (fourteen_exterior_and_seed_bounds core45_eleven_not_dvd_of_witness)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exists_large_prime_of_quotient_product from Erdos1052Z11ExteriorSeedFactors
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

/-- The first three far exteriors avoid the binary seed. The eleven seed can
have one specified early divisor and requires its large index. -/
theorem far_three_prefix_seed_sources {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T,
      p < q ∧ q < r ∧
      (∀ u ∈ T, p ≤ u) ∧ (∀ u ∈ T.erase p, q ≤ u) ∧
      (∀ u ∈ (T.erase p).erase q, r ≤ u) ∧
      ∀ u ∈ ({p, q, r} : Finset ℕ), ¬ u ∣ 2 ^ padicValNat 2 n + 1 ∧
        (u ∣ 1 + 11 ^ n.factorization 11 →
          u = 842465452428012702013 ∧ 70205454369001058501 ∣ n.factorization 11) := by
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p, hp, q, hq, r, hr, _, _, hPair, hrList, hpq, hqr, _, _, _,
    hFirst, hSecond, hThird, _, _, _⟩ :=
    far_third_prime_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hIndependent, _, _⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hCartesian, _⟩ := Finset.mem_filter.mp hIndependent
  obtain ⟨hpList, hqList⟩ := Finset.mem_product.mp hCartesian
  have hqThird : q ∈ thirdCandidates b := Finset.mem_insert_of_mem hqList
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  have hqT : q ∈ P \ coreWith2179742219647188991 b :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1,
      fun hqC => (Finset.mem_sdiff.mp hq).2 (Finset.mem_insert_of_mem hqC)⟩
  have hrT : r ∈ P \ coreWith2179742219647188991 b :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hr).1,
      fun hrC => (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrC))⟩
  refine ⟨p, hp, q, hqT, r, hrT, hpq, hqr, hFirst, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hup, huT⟩ := Finset.mem_erase.mp hu
    exact hSecond u (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp huT).1,
      fun huc => (Finset.mem_insert.mp huc).elim hup (Finset.mem_sdiff.mp huT).2⟩)
  · intro u hu
    obtain ⟨huq, hu'⟩ := Finset.mem_erase.mp hu
    obtain ⟨hup, huT⟩ := Finset.mem_erase.mp hu'
    exact hThird u (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp huT).1,
      fun huc => (Finset.mem_insert.mp huc).elim huq fun huc' =>
        (Finset.mem_insert.mp huc').elim hup (Finset.mem_sdiff.mp huT).2⟩)
  · have hm3 : ¬ 3 ∣ padicValNat 2 n :=
      binary_small_prime_not_dvd h hS hm4 he4 hb hCore (by decide) (by decide) (by decide)
    have he3 : ¬ 3 ∣ n.factorization 11 :=
      eleven_small_orders_not_dvd h hS hm4 he4 hb hCore (by decide)
    have hFactorAbsent : ∀ b ∈ partners, ∀ c ∈ coreWith2179742219647188991 b,
        ¬ c ∣ 212601841 := by decide +kernel
    have he5 : ¬ 5 ∣ n.factorization 11 :=
      core45_eleven_not_dvd_of_witness h hS hm4 he4 hb hCore
        (j := 5) (d := 212601841) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (hFactorAbsent b hb)
    have classified (u : ℕ) (huP : u ∈ P)
        (huList : u ∈ farCandidates b ∪ thirdCandidates b) :
        ¬ u ∣ 2 ^ padicValNat 2 n + 1 ∧
          (u ∣ 1 + 11 ^ n.factorization 11 →
            u = 842465452428012702013 ∧ 70205454369001058501 ∣ n.factorization 11) := by
      have huPrime := (hP u huP).1
      refine ⟨far_candidate_not_dvd_binary hb huList huPrime (by omega) hm3, ?_⟩
      intro huF
      have hEq := far_candidate_dvd_eleven_eq hb huList huPrime (by omega) he3 he5 huF
      subst u
      exact ⟨rfl, eleven_early_candidate_forces_index huPrime huF⟩
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hEq | hEq | hEq
    · subst u
      exact classified p (Finset.mem_sdiff.mp hp).1 (Finset.mem_union_left _ hpList)
    · subst u
      exact classified q (Finset.mem_sdiff.mp hq).1 (Finset.mem_union_right _ hqThird)
    · subst u
      exact classified r (Finset.mem_sdiff.mp hr).1 (Finset.mem_union_right _ hrList)

private theorem seed_quotient_product_mono {m m' e e' : ℕ} (hm : m ≤ m') (he : e ≤ e') :
    ((2 ^ m + 1) / 5) * ((1 + 11 ^ e) / 122) ≤
      ((2 ^ m' + 1) / 5) * ((1 + 11 ^ e') / 122) :=
  Nat.mul_le_mul
    (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hm) 1))
    (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he) 1))

set_option exponentiation.threshold 2500 in
private theorem checked_growth :
    (10 ^ 84 : ℕ) ^ 11 < ((2 ^ 2426 + 1) / 5) * ((1 + 11 ^ 194) / 122) ∧
    (10 ^ 102 : ℕ) ^ 11 < ((2 ^ 2426 + 1) / 5) * ((1 + 11 ^ 382) / 122) ∧
    (10 ^ 102 : ℕ) ^ 14 < ((2 ^ 2426 + 1) / 5) * ((1 + 11 ^ 838) / 122) := by
  decide +kernel

/-- Removing three primes that do not divide either quotient increases the
necessary largest prime in the fourteen-prime window. -/
theorem large_exterior_of_three_seed_free {T : Finset ℕ} {m e : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hCount : T.card ≤ 14) (hm : 2426 ≤ m) (he : 194 ≤ e)
    (hDvd : ((2 ^ m + 1) / 5) * ((1 + 11 ^ e) / 122) ∣ ∏ u ∈ T, u)
    (hPrefix : e < 838 → ∃ U ⊆ T, U.card = 3 ∧
      ∀ u ∈ U, ¬ u ∣ ((2 ^ m + 1) / 5) * ((1 + 11 ^ e) / 122)) :
    ∃ p ∈ T, 10 ^ 84 < p ∧ (382 ≤ e → 10 ^ 102 < p) := by
  let S := ((2 ^ m + 1) / 5) * ((1 + 11 ^ e) / 122)
  let L := if 382 ≤ e then 10 ^ 102 else 10 ^ 84
  have hLpos : 0 < L := by dsimp [L]; split <;> decide
  have hLarge : ∃ u ∈ T, L < u := by
    by_cases he838 : 838 ≤ e
    · apply exists_large_prime_of_quotient_product (m := m) (e := e) hT hCount hLpos hDvd
      simpa only [L, if_pos (show 382 ≤ e by omega)] using
        checked_growth.2.2.trans_le (seed_quotient_product_mono hm he838)
    obtain ⟨U, hU, hCard, hNo⟩ := hPrefix (lt_of_not_ge he838)
    have hK : (T \ U).card ≤ 11 := by
      rw [Finset.card_sdiff_of_subset hU, hCard]
      omega
    have hRel : S.Coprime (∏ u ∈ U, u) :=
      Nat.Coprime.prod_right fun u hu => ((hT u (hU hu)).coprime_iff_not_dvd.mpr (hNo u hu)).symm
    have hSplit : (∏ u ∈ T, u) = (∏ u ∈ U, u) * (∏ u ∈ T \ U, u) :=
      (Finset.prod_sdiff (f := fun u => u) hU).symm.trans (mul_comm _ _)
    have hDvdSplit : S ∣ (∏ u ∈ U, u) * (∏ u ∈ T \ U, u) := hSplit ▸ hDvd
    have hTailDvd : S ∣ ∏ u ∈ T \ U, u := hRel.dvd_of_dvd_mul_left hDvdSplit
    have hGrowth : L ^ 11 < S := by
      by_cases he382 : 382 ≤ e
      · simpa only [L, if_pos he382, S] using
          checked_growth.2.1.trans_le (seed_quotient_product_mono hm he382)
      · simpa only [L, if_neg he382, S] using
          checked_growth.1.trans_le (seed_quotient_product_mono hm he)
    obtain ⟨u, hu, huL⟩ := exists_large_prime_of_quotient_product (m := m) (e := e) (T := T \ U)
      (fun u hu => hT u (Finset.mem_sdiff.mp hu).1) hK hLpos hTailDvd hGrowth
    exact ⟨u, (Finset.mem_sdiff.mp hu).1, huL⟩
  obtain ⟨u, hu, huL⟩ := hLarge
  have hL84 : 10 ^ 84 ≤ L := by
    dsimp only [L]
    split
    · decide
    · rfl
  exact ⟨u, hu, hL84.trans_lt huL, fun hE => by simpa only [L, if_pos hE] using huL⟩

/-- When there are at most fourteen far exteriors, one exceeds 10^84.
It exceeds 10^102 under the stronger lower bound on the eleven exponent. -/
theorem far_large_exterior_at_fourteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → ∃ p ∈ T, 10 ^ 84 < p ∧ (382 ≤ n.factorization 11 → 10 ^ 102 < p) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 14 → ∃ p ∈ T, 10 ^ 84 < p ∧ (382 ≤ e → 10 ^ 102 < p)
  intro hCount
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hT (u : ℕ) (hu : u ∈ T) : u.Prime := (hP u (Finset.mem_sdiff.mp hu).1).1
  have hm : 2426 ≤ m :=
    (core45_binary_2426_and_half_prime_or_ge_2942738 h hS hm4 he4 hb hCore).1
  have he : 194 ≤ e := (fourteen_exterior_and_seed_bounds h hS hm4 he4 hb hCore).2.2
  have hDvd := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  refine large_exterior_of_three_seed_free (m := m) (e := e) hT hCount hm he hDvd ?_
  intro hSmall
  obtain ⟨p, hp, q, hq, r, hr, hpq, hqr, _, _, _, hSeed⟩ :=
    far_three_prefix_seed_sources h hS hm4 he4 hb hCore hAbsent
  let U : Finset ℕ := {p, q, r}
  have hU : U ⊆ T := by
    intro u hu
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
  have hCardU : U.card = 3 := by
    simp [U, hpq.ne, hqr.ne, (hpq.trans hqr).ne]
  have hBX : (2 ^ m + 1) / 5 ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hF122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hFY : (1 + 11 ^ e) / 122 ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd hF122
  have hePos : 0 < e := (by decide : 0 < 194).trans_le he
  have heNoIndex : ¬ 70205454369001058501 ∣ e := by
    intro heDvd
    exact hSmall.not_ge ((by decide : 838 ≤ 70205454369001058501).trans (Nat.le_of_dvd hePos heDvd))
  refine ⟨U, hU, hCardU, fun u hu hd => ?_⟩
  have hPrime := hT u (hU hu)
  rcases hPrime.dvd_mul.mp hd with hdX | hdY
  · exact (hSeed u hu).1 (hdX.trans hBX)
  · exact heNoIndex ((hSeed u hu).2 (hdY.trans hFY)).2

end OMA.Erdos1052Z11FarPrefixSeedExclusions
