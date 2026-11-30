import Erdos1052Z11CoprimeBinaryHalfFactors
import Erdos1052Z11TwoVeryLargeBinaryFactors
import Erdos1052Z11BinarySeedTooSmall
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SaturatedBinaryRequiresLargeEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11BinaryHalfFactorCountAtFourteen
  (core45_binary_half_large_exterior_factors core45_binary_half_factor_count_at_fourteen)
open OMA.Erdos1052Z11LargeNonseedAtFourteen (core45_large_nonseed_at_fourteen)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11CloseSixSmallExteriors (close_six_small_exteriors)
open OMA.Erdos1052Z11BinarySeedTooSmall (binary_seed_too_small eleven_quotient_succ_le_pow)
open OMA.Erdos1052Z11TwoVeryLargeBinaryFactors (core45_two_very_large_binary_factors)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_prefix_budget two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 13000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1300

private theorem saturated_exterior_cover {T U V : Finset ℕ} {q r : ℕ}
    (hCount : T.card ≤ 14) (hSize : U.card + V.card + 2 = 14)
    (hU : U ⊆ T) (hV : V ⊆ T) (hUV : Disjoint U V)
    (hq : q ∈ T) (hr : r ∈ T) (hrq : r ≠ q)
    (hqU : q ∉ U) (hqV : q ∉ V) (hrU : r ∉ U) (hrV : r ∉ V) :
    T = insert r (insert q (U ∪ V)) := by
  have hSub : insert r (insert q (U ∪ V)) ⊆ T :=
    Finset.insert_subset hr (Finset.insert_subset hq (Finset.union_subset hU hV))
  have hqNo : q ∉ U ∪ V := by simp [hqU, hqV]
  have hrNo : r ∉ insert q (U ∪ V) := by simp [hrq, hrU, hrV]
  have hCard : (insert r (insert q (U ∪ V))).card = 14 := by
    rwa [Finset.card_insert_of_notMem hrNo, Finset.card_insert_of_notMem hqNo,
      Finset.card_union_of_disjoint hUV]
  exact (Finset.eq_of_subset_of_card_le hSub (hCard.symm ▸ hCount)).symm

/-- The full exterior set in a saturated binary family, including the eleven
seed source and the large nonseed prime. -/
theorem core45_saturated_binary_family_with_eleven_source {n b A : ℕ} {U V : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11)
    (hSize : U.card + V.card + 2 = 14) (hCost : 380 + A + V.card ≤ 1256)
    (hExclude : ∀ s : ℕ, s.Prime → 2 ^ (padicValNat 2 n - 1256) ≤ s →
      ¬ s ∣ 2 ^ padicValNat 2 n + 1) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 14 → U ⊆ T → V ⊆ T →
    (∀ u ∈ U, u < 10 ^ 39) → (∑ u ∈ U, padicValNat 2 (u + 1)) ≤ A →
    (∀ p ∈ V, p ∣ (2 ^ m + 1) / 5 ∧ 10 ^ 107 < p) →
    ∃ q ∈ T, ∃ r ∈ T, q ∉ U ∪ V ∧ r ∉ insert q (U ∪ V) ∧
      T = insert r (insert q (U ∪ V)) ∧ q ∣ (1 + 11 ^ e) / 122 ∧
      ¬ r ∣ 2 ^ m + 1 ∧ r ∣ q + 1 ∧ 2 ^ (m - 1256) ∣ r + 1 ∧
      m ≤ 1256 + 7 * (e / 2) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 14 → U ⊆ T → V ⊆ T →
    (∀ u ∈ U, u < 10 ^ 39) → (∑ u ∈ U, w u) ≤ A →
    (∀ p ∈ V, p ∣ X ∧ 10 ^ 107 < p) → _
  intro hCount hU hV hUSmall hUSum hVFact
  obtain ⟨_, _, q, hq, r, hr, _, _, hrq, _, hqY, _, hqLarge, hrNoB, hrNoF, _, hrLarge, _, _⟩ :=
    core45_large_nonseed_at_fourteen h hS hm4 he4 hb hCore he382 hCount
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := hP p (Finset.mem_sdiff.mp hp).1
  have hCoprime : X.Coprime Y :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYDiv : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun p hpU hpV =>
    (hUSmall p hpU).not_ge ((by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 107).trans
      (hVFact p hpV).2.le)
  have hqU : q ∉ U := fun hqU => (hUSmall q hqU).not_ge hqLarge.le
  have hqV : q ∉ V := fun hqV =>
    ((hT q hq).1.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left (hVFact q hqV).1)) hqY
  have hrU : r ∉ U := fun hrU => (hUSmall r hrU).not_ge
    ((by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 208).trans hrLarge.le)
  have hrV : r ∉ V := fun hrV => hrNoB ((hVFact r hrV).1.trans hXDiv)
  have hCover := saturated_exterior_cover hCount hSize hU hV hUV hq hr hrq hqU hqV hrU hrV
  have hqWeight : w q = 1 := by
    have hd : q ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hqY.trans hYDiv
    exact binary_weight_of_even_seed (hT q hq).1 (hT q hq).2 (by omega) hd
  have hVWeight : (∑ p ∈ V, w p) = V.card := by
    calc
      (∑ p ∈ V, w p) = ∑ _p ∈ V, 1 := Finset.sum_congr rfl fun p hp =>
        binary_weight_of_even_seed (hT p (hV hp)).1 (hT p (hV hp)).2 (by omega)
          ((hVFact p hp).1.trans hXDiv)
      _ = V.card := by simp
  have hqNo : q ∉ U ∪ V := by simp [hqU, hqV]
  have hrNo : r ∉ insert q (U ∪ V) := by simp [hrq, hrU, hrV]
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP E hm4 he4 hb hCoreP
  rw [hCover, Finset.sum_insert hrNo, Finset.sum_insert hqNo,
    Finset.sum_union hUV, hqWeight, hVWeight] at hVal
  have hrWeight : m - 1256 ≤ w r := by omega
  have hrPow : 2 ^ (m - 1256) ∣ r + 1 := two_pow_dvd_of_binary_weight hrWeight
  have hrDvd : r ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_sdiff.mp hr).1).mul_left _
  have hrSimple := ((hT r hr).1.dvd_mul.mp hrDvd).resolve_left
    (fun hSeed => ((hT r hr).1.dvd_mul.mp hSeed).elim hrNoB hrNoF)
  obtain ⟨s, hsP, hsDvd⟩ := ((hT r hr).1.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hrSimple
  have hsTwice := two_mul_le (hT r hr).1 (hT r hr).2 (hP s hsP).1 (hP s hsP).2 hsDvd
  have hsGt : r + 1 ≤ s := by
    have hrTwo := (hT r hr).1.two_le
    omega
  have hsLarge : 2 ^ (m - 1256) ≤ s := (Nat.le_of_dvd (Nat.succ_pos r) hrPow).trans hsGt
  have hsNoB := hExclude s (hP s hsP).1 hsLarge
  have hsBig : 10 ^ 39 ≤ s :=
    ((by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 208).trans hrLarge.le).trans (Nat.le_of_succ_le hsGt)
  have hCoreSmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 10 ^ 39 := by
    decide +kernel
  have hsT : s ∈ T := Finset.mem_sdiff.mpr
    ⟨hsP, fun hMem => (hCoreSmall b hb s hMem).not_ge hsBig⟩
  have hSupply : s = q := by
    rw [hCover] at hsT
    simp only [Finset.mem_insert, Finset.mem_union] at hsT
    rcases hsT with rfl | hEq | hsU | hsV
    · omega
    · exact hEq
    · exact ((hUSmall s hsU).not_ge hsBig).elim
    · exact (hsNoB ((hVFact s hsV).1.trans hXDiv)).elim
  subst s
  have hElevenCap := eleven_quotient_succ_le_pow (by omega : 0 < e) (by omega : e % 2 = 0)
  have hYPos : 0 < Y := Nat.pos_of_dvd_of_pos hYDiv (by positivity)
  have hqCap : q ≤ Y := Nat.le_of_dvd hYPos hqY
  have hPowers : (2 : ℕ) ^ (m - 1256) ≤ 2 ^ (7 * (e / 2)) :=
    hsLarge.trans ((Nat.le_succ_of_le hqCap).trans hElevenCap)
  have hExp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hPowers
  exact ⟨q, hq, r, hr, hqNo, hrNo, hCover, hqY, hrNoB, hsDvd, hrPow, by omega⟩

/-- When the small prefix and the seed primes fill the exterior count,
the large nonseed prime must have a simple source in the eleven seed. -/
theorem core45_full_binary_family_requires_eleven_source {n b d A : ℕ} {V : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11)
    (hSize : d + V.card + 2 = 14) (hCost : 380 + A + V.card ≤ 1256)
    (hExclude : ∀ s : ℕ, s.Prime → 2 ^ (padicValNat 2 n - 1256) ≤ s →
      ¬ s ∣ 2 ^ padicValNat 2 n + 1) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 14 → V ⊆ T → (∀ p ∈ V, p ∣ (2 ^ m + 1) / 5 ∧ 10 ^ 107 < p) →
    (∃ U ⊆ T, U.card = d ∧ (∀ u ∈ U, u < 10 ^ 39) ∧
      (∑ u ∈ U, padicValNat 2 (u + 1)) ≤ A) →
    ∃ q ∈ T, ∃ r ∈ T, q ∣ (1 + 11 ^ e) / 122 ∧ r ∣ q + 1 ∧
      2 ^ (m - 1256) ∣ r + 1 ∧ m ≤ 1256 + 7 * (e / 2) := by
  dsimp only
  intro hCount hV hVFact hPrefix
  obtain ⟨U, hU, hUCard, hUSmall, hUSum⟩ := hPrefix
  obtain ⟨q, hq, r, hr, _, _, _, hqY, _, hrs, hPow, hRel⟩ :=
    core45_saturated_binary_family_with_eleven_source h hS hm4 he4 hb hCore he382
      (by rwa [hUCard]) hCost hExclude hCount hU hV hUSmall hUSum hVFact
  exact ⟨q, hq, r, hr, hqY, hrs, hPow, hRel⟩

/-- The maximal half-exponent factor count provides the full binary family. -/
theorem core45_saturated_prefix_requires_eleven_source {n b d A : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11)
    (hLen : 3 ≤ (padicValNat 2 n / 2).primeFactorsList.length)
    (hSize : d + (padicValNat 2 n / 2).primeFactorsList.length + 2 = 14)
    (hCost : 380 + A + (padicValNat 2 n / 2).primeFactorsList.length ≤ 1256) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 14 →
    (∃ U ⊆ T, U.card = d ∧ (∀ u ∈ U, u < 10 ^ 39) ∧
      (∑ u ∈ U, padicValNat 2 (u + 1)) ≤ A) →
    ∃ q ∈ T, ∃ r ∈ T, q ∣ (1 + 11 ^ e) / 122 ∧ r ∣ q + 1 ∧
      2 ^ (m - 1256) ∣ r + 1 ∧ m ≤ 1256 + 7 * (e / 2) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  change T.card ≤ 14 → _
  intro hCount
  obtain ⟨V, hV, hVCard, hVFact⟩ :=
    core45_binary_half_large_exterior_factors h hS hm4 he4 hb hCore hCount
  obtain ⟨p, hp, q, hq, hpq, hpX, hqX, hpBig, hqBig⟩ :=
    core45_two_very_large_binary_factors h hS hm4 he4 hb hCore hCount hLen
  have hTPrime (r : ℕ) (hr : r ∈ T) : r.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1)).1
  have hXDiv : (2 ^ m + 1) / 5 ∣ 2 ^ m + 1 :=
    Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hMlo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hExclude (s : ℕ) (hs : s.Prime) (hBig : 2 ^ (m - 1256) ≤ s) : ¬ s ∣ 2 ^ m + 1 :=
    binary_seed_too_small (by omega : 1256 ≤ m) (by omega : 0 < m)
      (hTPrime p hp) (hTPrime q hq) hpq (hpX.trans hXDiv) (hqX.trans hXDiv)
      hpBig.le hqBig.le hs hBig
  exact core45_full_binary_family_requires_eleven_source h hS hm4 he4 hb hCore he382
    (by rwa [hVCard]) (by rwa [hVCard]) hExclude hCount hV hVFact

/-- The maximal binary factor counts require a large eleven exponent. -/
theorem core45_saturated_binary_factor_count_requires_large_eleven_exponent {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    let k := (m / 2).primeFactorsList.length
    T.card ≤ 14 → (k = 6 ∨ ((∀ c ∈ closePrimes, ¬ c ∣ n) ∧ k = 3)) →
    m ≤ 1256 + 7 * (e / 2) ∧ 386 < e := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let k := (m / 2).primeFactorsList.length
  change T.card ≤ 14 → (k = 6 ∨ ((∀ c ∈ closePrimes, ¬ c ∣ n) ∧ k = 3)) → _
  intro hCount hCase
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hBound : m ≤ 1256 + 7 * (e / 2) := by
    rcases hCase with hSix | ⟨hAbsent, hThree⟩
    · have hNear : ∃ c ∈ closePrimes, c ∣ n := by
        by_contra hNo
        have hFar := (core45_binary_half_factor_count_at_fourteen h hS hm4 he4 hb hCore he382 hCount).2
          (fun c hc hcD => hNo ⟨c, hc, hcD⟩)
        change k ≤ 3 at hFar
        omega
      obtain ⟨c, hc, hcD⟩ := hNear
      obtain ⟨U, hU, hCard, _, hSmall⟩ := close_six_small_exteriors h hS hm4 he4 hb hCore hc hcD
      have hPrefix := binary_prefix_budget (d := 6) (k := 90) ⟨U, hU, hCard, hSmall⟩
        (by decide : 22 * 10 ^ 26 ≤ 10 ^ 39) (by decide +kernel)
      obtain ⟨_, _, _, _, _, _, _, hRel⟩ :=
        core45_saturated_prefix_requires_eleven_source (d := 6) (A := 540)
          h hS hm4 he4 hb hCore he382 (by change 3 ≤ k; omega)
          (by change 6 + k + 2 = 14; omega) (by change 380 + 540 + k ≤ 1256; omega)
          hCount hPrefix
      exact hRel
    · have hPrefix := binary_prefix_budget (k := 97)
        (far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent) (by decide) (by decide +kernel)
      obtain ⟨_, _, _, _, _, _, _, hRel⟩ :=
        core45_saturated_prefix_requires_eleven_source (d := 9) (A := 873)
          h hS hm4 he4 hb hCore he382 (by change 3 ≤ k; omega)
          (by change 9 + k + 2 = 14; omega) (by change 380 + 873 + k ≤ 1256; omega)
          hCount hPrefix
      exact hRel
  exact ⟨hBound, by change 386 < e; omega⟩

end OMA.Erdos1052Z11SaturatedBinaryRequiresLargeEleven
