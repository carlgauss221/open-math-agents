import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11GeneralSupplierObstructions
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeLargeNonseedsAtEighteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11GeneralSupplierObstructions
  (no_sophie_factor_supplier_of_relative_loss two_nonseed_chain_exceeds_bounds)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private lower_of_two_pow_dvd binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1400

/-- The prefix and remainder valuation budgets force three exterior primes
above the cutoff that divide neither seed at either short eleven exponent. -/
theorem core45_short_eleven_three_large_nonseeds_of_budget {n b B L K A : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (hBLo : 10 ^ 45 ≤ B) (hCut : B + 1 < 2 ^ (L + 1)) (hL : 1 ≤ L)
    (hBudget0 : 379 + A + K * L < 5006)
    (hBudget1 : 379 + A + (K - 1) * L ≤ 2476)
    (hBudget2 : 379 + A + (K - 2) * L ≤ 2320) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    U ⊆ T → (T \ U).card ≤ K → (∀ p ∈ U, p < B) →
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ A →
    ∃ N ⊆ T, N.card = 3 ∧ ∀ p ∈ N,
      B < p ∧ (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let V := T \ U
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let J := V.filter (fun p => B < p ∧ (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  change U ⊆ T → V.card ≤ K → _ → _ → _
  intro hU hVCard hUSmall hUSum
  have hJ : J ⊆ V := Finset.filter_subset _ _
  by_cases hThree : 3 ≤ J.card
  · obtain ⟨N, hN, hNCard⟩ := Finset.exists_subset_card_eq hThree
    exact ⟨N, hN.trans (hJ.trans Finset.sdiff_subset), hNCard,
      fun p hp => (Finset.mem_filter.mp (hN hp)).2⟩
  exfalso
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change e = 382 ∨ e = 386 at heShort
  change (∑ p ∈ U, w p) ≤ A at hUSum
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hVP : V ⊆ P := (Finset.sdiff_subset : V ⊆ T).trans Finset.sdiff_subset
  obtain ⟨r0, hr0, hrWeight, hrB, hrE, _⟩ := nonseed_after_prefix_of_budget
    (A := A) (k := K) (L := L) hP E hm4 he4 hb hCP hU hVCard hUSum (hBudget0.trans_le hmLo) hL
  have hr0Big : B < r0 := lower_of_two_pow_dvd hCut
    ((pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd)
  have hJNE : J.Nonempty := ⟨r0, Finset.mem_filter.mpr ⟨hr0, hr0Big, hrB, hrE⟩⟩
  have hJPos : 0 < J.card := Finset.card_pos.mpr hJNE
  have hRole (p : ℕ) (hp : p ∈ V) (hpBig : B < p) (hpOut : p ∉ J) :
      p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
    by_contra! hNeither
    exact hpOut (Finset.mem_filter.mpr ⟨hp, hpBig, hNeither.1, hNeither.2⟩)
  have hRemainingWeight (p : ℕ) (hp : p ∈ V \ J) : w p ≤ L := by
    obtain ⟨hpV, hpOut⟩ := Finset.mem_sdiff.mp hp
    by_cases hSmall : p ≤ B
    · exact binary_weight_le_of_bound (Nat.lt_succ_of_le hSmall) hCut
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hVP hpV)
    rcases hRole p hpV (lt_of_not_ge hSmall) hpOut with hB | hE
    · rw [show w p = 1 from binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hB]
      exact hL
    · have hDvd : p ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hE
      rw [show w p = 1 from binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hDvd]
      exact hL
  have hTotal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP E hm4 he4 hb hCP
  rw [← Finset.sum_sdiff (f := w) hU] at hTotal
  change m = (∑ p ∈ V, w p) + (∑ p ∈ U, w p) + 379 at hTotal
  rw [← Finset.sum_sdiff (f := w) hJ] at hTotal
  have hBudget {k : ℕ} (hk : (V \ J).card ≤ k) :
      m ≤ 379 + A + k * L + ∑ p ∈ J, w p := by
    have hSum : (∑ p ∈ V \ J, w p) ≤ k * L := calc
      _ ≤ ∑ _p ∈ V \ J, L := Finset.sum_le_sum hRemainingWeight
      _ = (V \ J).card * L := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hk
    omega
  have hCoreSmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 10 ^ 45 := by
    decide +kernel
  have hSupplier {p : ℕ} (hpJ : p ∈ J) :
      ∃ q ∈ V, p + 1 ≤ q ∧ p ∣ q + 1 ∧ B < q := by
    obtain ⟨hpV, hpBig, hpB, hpE⟩ := Finset.mem_filter.mp hpJ
    have hpP := hVP hpV
    obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
    have hDvd : p ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) := by
      rw [E]
      exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hpP).mul_left _
    have hSucc := (hpPrime.dvd_mul.mp hDvd).resolve_left
      (fun hSeeds => (hpPrime.dvd_mul.mp hSeeds).elim hpB hpE)
    obtain ⟨q, hqP, hqDvd⟩ := (hpPrime.prime.dvd_finsetProd_iff (fun q => q + 1)).mp hSucc
    have hAfter : p + 1 ≤ q := by
      have hTwice := two_mul_le hpPrime hpTwo (hP q hqP).1 (hP q hqP).2 hqDvd
      have hpLo := hpPrime.two_le
      omega
    have hqBig := hpBig.trans_le ((Nat.le_succ p).trans hAfter)
    have hqT : q ∈ T := Finset.mem_sdiff.mpr ⟨hqP, fun hqC =>
      hqBig.not_ge ((hCoreSmall b hb q hqC).le.trans hBLo)⟩
    exact ⟨q, Finset.mem_sdiff.mpr ⟨hqT, fun hqU => hqBig.not_ge (hUSmall q hqU).le⟩,
      hAfter, hqDvd, hqBig⟩
  obtain ⟨X, Y, hFact, hXLo, hYLo, hXHi, hYHi, hXMod, hYMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega : 6 ≤ m)
  have hBinaryCap (p : ℕ) (hp : p ∈ V) (hB : p ∣ 2 ^ m + 1) : p ≤ 2 ^ (m / 2 + 1) := by
    obtain ⟨hpPrime, _⟩ := hP p (hVP hp)
    rw [hFact] at hB
    rcases hpPrime.dvd_mul.mp hB with hDiv | hDiv
    · exact (Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hXLo) hDiv).trans hXHi
    · exact (Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hYLo) hDiv).trans hYHi
  have hElevenCap : 1 + 11 ^ e < (2 : ℕ) ^ 1336 := by
    rcases heShort with he | he <;> rw [he] <;> decide +kernel
  have hNoEleven {p : ℕ} (hp : (2 : ℕ) ^ 1336 ≤ p) : ¬ p ∣ 1 + 11 ^ e := by
    intro hDvd
    exact (hElevenCap.trans_le hp).not_ge (Nat.le_of_dvd (by positivity) hDvd)
  obtain ⟨r, hrJ, hrMax⟩ := J.exists_max_image w hJNE
  have hMaxSum : (∑ p ∈ J, w p) ≤ J.card * w r := calc
    _ ≤ ∑ _p ∈ J, w r := Finset.sum_le_sum hrMax
    _ = _ := by simp
  obtain ⟨s, hsV, hrs, hrsDvd, hsBig⟩ := hSupplier hrJ
  have hrsNe : r ≠ s := by omega
  have hJTwo : J.card = 2 := by
    by_contra hNe
    have hJOne : J.card = 1 := by omega
    have hRest : (V \ J).card ≤ K - 1 := by
      rw [Finset.card_sdiff_of_subset hJ, hJOne]
      exact Nat.sub_le_sub_right hVCard 1
    have hOneBudget : m ≤ 2476 + ∑ p ∈ J, w p :=
      (hBudget hRest).trans (Nat.add_le_add_right hBudget1 _)
    rw [hJOne, Nat.one_mul] at hMaxSum
    have hrLarge : m - 2476 ≤ w r := by omega
    have hrPow : (2 : ℕ) ^ (m - 2476) ∣ r + 1 :=
      (pow_dvd_pow 2 hrLarge).trans pow_padicValNat_dvd
    have hsBound := (Nat.le_of_dvd (Nat.succ_pos r) hrPow).trans hrs
    have hsOut : s ∉ J := by
      intro hsJ
      have hPair : ({r, s} : Finset ℕ) ⊆ J := Finset.insert_subset hrJ (Finset.singleton_subset_iff.mpr hsJ)
      have hCard := Finset.card_le_card hPair
      rw [Finset.card_pair_eq_two_iff.mpr hrsNe, hJOne] at hCard
      omega
    rcases hRole s hsV hsBig hsOut with hsB | hsE
    · have hLarge : (2 : ℕ) ^ (m / 2 + 1) < s :=
        (Nat.pow_lt_pow_right (by decide) (by omega : m / 2 + 1 < m - 2476)).trans_le hsBound
      exact hLarge.not_ge (hBinaryCap s hsV hsB)
    · exact hNoEleven ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 1336 ≤ m - 2476)).trans
        hsBound) hsE
  have hRest : (V \ J).card ≤ K - 2 := by
    rw [Finset.card_sdiff_of_subset hJ, hJTwo]
    exact Nat.sub_le_sub_right hVCard 2
  have hTwoBudget : m ≤ 2320 + ∑ p ∈ J, w p :=
    (hBudget hRest).trans (Nat.add_le_add_right hBudget2 _)
  rw [hJTwo] at hMaxSum
  have hrLarge : m / 2 - 1160 ≤ w r := by omega
  have hrPow : (2 : ℕ) ^ (m / 2 - 1160) ∣ r + 1 :=
    (pow_dvd_pow 2 hrLarge).trans pow_padicValNat_dvd
  have hsNoEleven : ¬ s ∣ 1 + 11 ^ e :=
    hNoEleven ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 1336 ≤ m / 2 - 1160)).trans
      ((Nat.le_of_dvd (Nat.succ_pos r) hrPow).trans hrs))
  obtain ⟨hrPrime, hrTwo⟩ := hP r (hVP (hJ hrJ))
  have hsPrime := (hP s (hVP hsV)).1
  have hsNoBinary : ¬ s ∣ 2 ^ m + 1 := by
    intro hDiv
    rw [hFact] at hDiv
    rcases hsPrime.dvd_mul.mp hDiv with hA | hB
    · exact no_sophie_factor_supplier_of_relative_loss (by omega : 1160 + 5 ≤ m / 4)
        hsPrime.pos hrPrime.pos hXHi hXMod hA hrPow hrsDvd
    · exact no_sophie_factor_supplier_of_relative_loss (by omega : 1160 + 5 ≤ m / 4)
        hsPrime.pos hrPrime.pos hYHi hYMod hB hrPow hrsDvd
  have hsJ : s ∈ J := Finset.mem_filter.mpr ⟨hsV, hsBig, hsNoBinary, hsNoEleven⟩
  have hPair : ({r, s} : Finset ℕ) ⊆ J := Finset.insert_subset hrJ (Finset.singleton_subset_iff.mpr hsJ)
  have hJPair : J = {r, s} := (Finset.eq_of_subset_of_card_le hPair (by
    rw [hJTwo, Finset.card_pair_eq_two_iff.mpr hrsNe])).symm
  have hTwoSum : m ≤ 2320 + (w r + w s) := by simpa [hJPair, hrsNe] using hTwoBudget
  obtain ⟨t, htV, hst, _, htBig⟩ := hSupplier hsJ
  have htBinary : (2 : ℕ) ^ (m / 2 + 1) < t :=
    two_nonseed_chain_exceeds_bounds hrPrime hrTwo hrsDvd hst (by
      change m / 2 + 1 + 1 < w r + w s
      omega)
  have htJ : t ∈ J := Finset.mem_filter.mpr ⟨htV, htBig,
    fun htDvd => htBinary.not_ge (hBinaryCap t htV htDvd),
    hNoEleven ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 1336 ≤ m / 2 + 1)).trans htBinary.le)⟩
  rw [hJPair] at htJ
  simp only [Finset.mem_insert, Finset.mem_singleton] at htJ
  omega

/-- A six-prime prefix with a small valuation sum forces three large exterior
primes that divide neither seed at either short eleven exponent. -/
theorem core45_short_eleven_three_large_nonseeds {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → U ⊆ T → U.card = 6 → (∀ p ∈ U, p < 10 ^ 47) →
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 381 →
    ∃ N ⊆ T, N.card = 3 ∧ ∀ p ∈ N,
      10 ^ 47 < p ∧ (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 18 → U ⊆ T → _ → _ → _ → _
  intro hCount hU hUCard hUSmall hUSum
  have hTail : (T \ U).card ≤ 12 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 6
  exact core45_short_eleven_three_large_nonseeds_of_budget
    (B := 10 ^ 47) (L := 156) (K := 12) (A := 381) h hS hm4 he4 hb hCore heShort
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    hU hTail hUSmall hUSum

#print axioms core45_short_eleven_three_large_nonseeds_of_budget
#print axioms core45_short_eleven_three_large_nonseeds

end OMA.Erdos1052Z11ThreeLargeNonseedsAtEighteen
