import Erdos1052Z11LargeNonseedAtFourteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeLargeExteriors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11LargeNonseedAtFourteen (core45_large_nonseed_at_fourteen)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

private theorem exists_seed_factor_gt_of_prefix {T U : Finset ℕ} {a b S M L : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hCount : T.card ≤ 14) (hU : U ⊆ T) (hUCard : U.card = 9)
    (hUProd : (∏ p ∈ U, p) ≤ M) (ha : a ∈ T) (hb : b ∈ T) (haU : a ∉ U) (hbU : b ∉ U)
    (hab : a ≠ b) (haSeed : ¬ a ∣ S) (hbSeed : ¬ b ∣ S) (hSeed : S ∣ ∏ p ∈ T, p)
    (hL : 0 < L) (hGrowth : M * L ^ 3 < S) : ∃ p ∈ T, p ∣ S ∧ L < p := by
  let V := (T \ U).filter (· ∣ S)
  have hV : V ⊆ T := fun _ hp => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  have hDisj : Disjoint U V := Finset.disjoint_left.mpr fun _ hpU hpV =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpV).1).2 hpU
  have hUV : U ∪ V ⊆ T := Finset.union_subset hU hV
  have hParts : S ∣ ∏ p ∈ U ∪ V, p := by
    have hCoprime : S.Coprime (∏ p ∈ T \ (U ∪ V), p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      obtain ⟨hpT, hpOut⟩ := Finset.mem_sdiff.mp hp
      refine ((hPrime p hpT).coprime_iff_not_dvd.mpr fun hpS => ?_).symm
      have hpU : p ∉ U := fun hpU => hpOut (Finset.mem_union_left V hpU)
      have hpV : p ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpT, hpU⟩, hpS⟩
      exact hpOut (Finset.mem_union_right U hpV)
    apply hCoprime.dvd_of_dvd_mul_left
    rwa [Finset.prod_sdiff hUV]
  have hVRest : V ⊆ T \ insert a (insert b U) := by
    intro p hp
    obtain ⟨hpDiff, hpSeed⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpT, hpU⟩ := Finset.mem_sdiff.mp hpDiff
    refine Finset.mem_sdiff.mpr ⟨hpT, ?_⟩
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun hEq => haSeed (hEq ▸ hpSeed), fun hEq => hbSeed (hEq ▸ hpSeed), hpU⟩
  have hPackedSub : insert a (insert b U) ⊆ T := Finset.insert_subset ha (Finset.insert_subset hb hU)
  have haNot : a ∉ insert b U := by simp [hab, haU]
  have hPackedCard : (insert a (insert b U)).card = 11 := by
    rw [Finset.card_insert_of_notMem haNot, Finset.card_insert_of_notMem hbU, hUCard]
  have hVCard : V.card ≤ 3 := by
    apply (Finset.card_le_card hVRest).trans
    rw [Finset.card_sdiff_of_subset hPackedSub, hPackedCard]
    omega
  by_contra! hNo
  have hVUpper : (∏ p ∈ V, p) ≤ L ^ 3 :=
    (Finset.prod_le_pow_card V id L fun p hp => hNo p (hV hp) (Finset.mem_filter.mp hp).2).trans
      (Nat.pow_le_pow_right hL hVCard)
  have hPos : 0 < ∏ p ∈ U ∪ V, p := Finset.prod_pos fun p hp => (hPrime p (hUV hp)).pos
  apply hGrowth.not_ge ((Nat.le_of_dvd hPos hParts).trans ?_)
  rw [Finset.prod_union hDisj]
  exact Nat.mul_le_mul hUProd hVUpper

-- These are the two seed bounds in FarNineSeedGrowthCheck.seed_checks.
set_option exponentiation.threshold 5006 in
private theorem seed_growth_for_nine :
    (7 * 10 ^ 213 : ℕ) * (4 * 10 ^ 60) ^ 3 < (1 + 11 ^ 382) / 122 ∧
    (7 * 10 ^ 213 : ℕ) * (4 * 10 ^ 60) ^ 3 < (2 ^ 5006 + 1) / 5 := by
  decide +kernel

set_option exponentiation.threshold 5006 in
/-- A small nine-prime prefix forces three distinct large exterior primes in the far profiles. -/
theorem far_three_large_exteriors_after_nine {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → U ⊆ T → U.card = 9 → (∀ p ∈ U, p < 10 ^ 39) →
      (∏ p ∈ U, p) ≤ 7 * 10 ^ 213 →
      ∃ H ⊆ T, H.card = 3 ∧ ∀ p ∈ H, 4 * 10 ^ 60 ≤ p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let L : ℕ := 4 * 10 ^ 60
  change T.card ≤ 14 → U ⊆ T → _
  intro hCount hU hUCard hUSmall hUProd
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  have hm5006 : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heEven : e % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd e (by decide : 2 ∣ 4), show e % 4 = 2 from he4]
  have hXFull : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYFull : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec heEven).1
  have hXGrowth : (7 * 10 ^ 213 : ℕ) * L ^ 3 < X := seed_growth_for_nine.2.trans_le
    (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hm5006) 1))
  have hYGrowth : (7 * 10 ^ 213 : ℕ) * L ^ 3 < Y := seed_growth_for_nine.1.trans_le
    (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he382) 1))
  have hL : 0 < L := by decide
  have hSmallL : (10 : ℕ) ^ 39 ≤ L := by decide +kernel
  obtain ⟨hSeeds, hXY⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hSeeds
  change X.Coprime Y at hXY
  obtain ⟨a, ha, _, _, r, hr, _, hra, _, haX, _, haBig, _, hrNoB, hrNoF, _, _, _, hrFar⟩ :=
    core45_large_nonseed_at_fourteen h hS hm4 he4 hb hCore he382 hCount
  have hrBig : (10 : ℕ) ^ 376 < r := (hrFar hAbsent).2.1
  have hrL : L ≤ r := (by decide +kernel : L ≤ 10 ^ 376).trans hrBig.le
  have haU : a ∉ U := fun haU => (hUSmall a haU).not_ge
    ((by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 52).trans haBig.le)
  have hrU : r ∉ U := fun hrU => (hUSmall r hrU).not_ge (hSmallL.trans hrL)
  have haNoY : ¬ a ∣ Y := (hPrime a ha).coprime_iff_not_dvd.mp (hXY.coprime_dvd_left haX)
  have hrNoY : ¬ r ∣ Y := fun hDiv => hrNoF (hDiv.trans hYFull)
  obtain ⟨q, hq, hqY, hqBig⟩ := exists_seed_factor_gt_of_prefix hPrime hCount hU hUCard hUProd
    ha hr haU hrU hra.symm haNoY hrNoY ((dvd_mul_left Y X).trans hSeeds) hL hYGrowth
  have hqU : q ∉ U := fun hqU => (hUSmall q hqU).not_ge (hSmallL.trans hqBig.le)
  have hrq : r ≠ q := fun hEq => hrNoY (hEq.symm ▸ hqY)
  have hqNoX : ¬ q ∣ X := (hPrime q hq).coprime_iff_not_dvd.mp (hXY.symm.coprime_dvd_left hqY)
  have hrNoX : ¬ r ∣ X := fun hDiv => hrNoB (hDiv.trans hXFull)
  obtain ⟨p, hp, hpX, hpBig⟩ := exists_seed_factor_gt_of_prefix hPrime hCount hU hUCard hUProd
    hq hr hqU hrU hrq.symm hqNoX hrNoX ((dvd_mul_right X Y).trans hSeeds) hL hXGrowth
  have hpq : p ≠ q := fun hEq => hqNoX (hEq ▸ hpX)
  have hpr : p ≠ r := fun hEq => hrNoX (hEq ▸ hpX)
  refine ⟨{p, q, r}, Finset.insert_subset hp (Finset.insert_subset hq (Finset.singleton_subset_iff.mpr hr)), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (show p ∉ ({q, r} : Finset ℕ) by simp [hpq, hpr]),
      Finset.card_pair hrq.symm]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hEq | hEq | hEq
    · simpa only [hEq] using hpBig.le
    · simpa only [hEq] using hqBig.le
    · simpa only [hEq] using hrL

end OMA.Erdos1052Z11FarThreeLargeExteriors
