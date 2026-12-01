import Erdos1052Z11FarCloseTwoBinaryMiddleWindow
import Erdos1052Z11FarThreeBinarySuccessor
import Erdos1052Z11FarShortSophieSupplierChain
import Erdos1052Z11FarElevenPairPower
import Erdos1052Z11FiveLargeSupportDistribution
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeQuarterSmallNonseed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (binary_successor_weight_le_of_binary_supplier)
open OMA.Erdos1052Z11FarCloseTwoBinaryMiddleWindow (core45_far_three_large_binary_of_26530_le)
open OMA.Erdos1052Z11FarThreeBinarySuccessor (core45_far_three_large_binary_has_nonseed_successor_divisor)
open OMA.Erdos1052Z11FarShortSophieSupplierChain (no_short_sophie_supplier_chain_at_quarter_plus_eight)
open OMA.Erdos1052Z11SixLargeElevenSupplier (ShortSuccessorChain)
open OMA.Erdos1052Z11FarElevenPairPower (star_pair_power_le chain_pair_power_le)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (large_seed_support_partition binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- With at most two large exterior primes outside the seeds, their successor
suppliers force the eleven seed above a three-quarter binary power scale. -/
theorem core45_far_three_quarter_eleven_pow_bound_of_at_most_two_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → N.card ≤ 2 → 2 ^ (3 * (m / 4) - 1320) ≤ 1 + 11 ^ e := by
  intro P T G m e N hCount hm hNCard
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ≠ 2 := hP p (hGP hp)
  have hNG : N ⊆ G := Finset.filter_subset _ _
  obtain ⟨_, hGCard, _, _, hSmallWeight⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change G.card = 7 at hGCard
  change (∑ p ∈ S, w p) ≤ 918 at hSmallWeight
  have hSeedCard : (G \ N).card ≤ 7 :=
    (Finset.card_le_card Finset.sdiff_subset).trans hGCard.le
  have hSeedWeight (p : ℕ) (hp : p ∈ G \ N) : w p = 1 := by
    obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hPrimeG p hpG
    have hSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      by_contra! hNeither
      exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hNeither.1, hNeither.2⟩)
    rcases hSeed with hpB | hpE
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega) hpB
    · exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hpE)
  have hSeedSum : (∑ p ∈ G \ N, w p) ≤ 7 := calc
    _ = ∑ _p ∈ G \ N, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = (G \ N).card := by simp
    _ ≤ _ := hSeedCard
  have hTail : T \ S = G := by
    ext p
    simp only [S, G, Finset.mem_sdiff, Finset.mem_filter]
    rw [← not_le]
    tauto
  have hTailSum : (∑ p ∈ G, w p) + ∑ p ∈ S, w p = ∑ p ∈ T, w p := by
    rw [← hTail]
    exact Finset.sum_sdiff (Finset.filter_subset _ _)
  have hGSum : (∑ p ∈ G \ N, w p) + ∑ p ∈ N, w p = ∑ p ∈ G, w p :=
    Finset.sum_sdiff hNG
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  have hBudget : m ≤ 1304 + ∑ p ∈ N, w p := by omega
  have hNPos : 0 < N.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun hEmpty => by
    rw [hEmpty, Finset.sum_empty] at hBudget
    omega)

  let L := m / 4 + 8
  let k := 3 * (m / 4) - 1320
  change (2 : ℕ) ^ k ≤ 1 + 11 ^ e
  by_contra! hShort
  have hLk : L ≤ k := by dsimp only [L, k]; omega
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  have hGPrime (p : ℕ) (hp : p ∈ G) : p.Prime := (hPrimeG p hp).1
  have hGSize (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hEleven {p : ℕ} (hp : p ∈ E) : p ∣ 1 + 11 ^ e := by
    obtain ⟨hpG, hpY⟩ := Finset.mem_filter.mp hp
    exact (eleven_normalized_dvd_iff he4 (hGPrime p hpG) (hGSize p hpG)).mp hpY
  have hNoTallEleven {y : ℕ} (hy : y ∈ E) (hSize : 2 ^ k ≤ y) : False :=
    hShort.not_ge (hSize.trans (Nat.le_of_dvd (by positivity) (hEleven hy)))
  have hPower (r : ℕ) : (2 : ℕ) ^ w r ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r) pow_padicValNat_dvd
  have hTooHeavy {r y : ℕ} (hr : k ≤ w r) (hy : y ∈ E) (hLe : r + 1 ≤ y) : False :=
    hNoTallEleven hy (((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr).trans (hPower r)).trans hLe)
  have hNext {r : ℕ} (hr : r ∈ N) : ∃ q ∈ G, r + 1 ≤ q ∧ r ∣ q + 1 :=
    core45_large_nonseed_has_successor_supplier h hS hb hCore hr
  have hCases {p : ℕ} (hp : p ∈ G) : p ∈ E ∨ p ∣ 2 ^ m + 1 ∨ p ∈ N := by
    by_cases hpE : p ∣ 1 + 11 ^ e
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨hp, (eleven_normalized_dvd_iff he4 (hGPrime p hp) (hGSize p hp)).mpr hpE⟩)
    by_cases hpB : p ∣ 2 ^ m + 1
    · exact Or.inr (Or.inl hpB)
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hp, hpB, hpE⟩))
  obtain ⟨F, J, hRaw, _, _, hFHi, hJHi, hFMod, hJMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega : 6 ≤ m)
  have hOne : 1 < (2 : ℕ) ^ (m / 4) := by
    have hTwo := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ m / 4 by omega)
    change 2 ≤ (2 : ℕ) ^ (m / 4) at hTwo
    exact lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hTwo
  have hResidue {A : ℕ} (hMod : ∃ d : ℕ, A = 2 ^ (m / 4) * d + 1) :
      A % 2 ^ (m / 4) = 1 := by
    obtain ⟨d, hd⟩ := hMod
    simp [hd, Nat.add_mod, Nat.mod_eq_of_lt hOne]
  have hNoBinaryChain {r p : ℕ} (hr : L ≤ w r) (hp : p ∈ G)
      (hpRaw : p ∣ 2 ^ m + 1) (hChain : ShortSuccessorChain r p) : False := by
    have hDvd : (2 : ℕ) ^ L ∣ r + 1 := (pow_dvd_pow 2 hr).trans pow_padicValNat_dvd
    rw [hRaw] at hpRaw
    rcases (hGPrime p hp).dvd_mul.mp hpRaw with hpF | hpJ
    · exact no_short_sophie_supplier_chain_at_quarter_plus_eight (by omega : 32 ≤ m)
        hFHi (hResidue hFMod) hpF hDvd hChain
    · exact no_short_sophie_supplier_chain_at_quarter_plus_eight (by omega : 32 ≤ m)
        hJHi (hResidue hJMod) hpJ hDvd hChain

  by_cases hNOne : N.card = 1
  · obtain ⟨r, hNSet⟩ := Finset.card_eq_one.mp hNOne
    have hrN : r ∈ N := hNSet ▸ Finset.mem_singleton_self r
    have hrWeight : k ≤ w r := by
      rw [hNSet, Finset.sum_singleton] at hBudget
      dsimp only [k]
      omega
    obtain ⟨y, hyG, hry, hrDvd⟩ := hNext hrN
    rcases hCases hyG with hyE | hyB | hyN
    · exact hTooHeavy hrWeight hyE hry
    · exact hNoBinaryChain (hLk.trans hrWeight) hyG hyB (Or.inl ⟨by omega, hrDvd⟩)
    · have hEq := Finset.mem_singleton.mp (hNSet ▸ hyN)
      omega

  have hNTwo : N.card = 2 := by omega
  by_cases hEFew : E.card ≤ 1
  · have hDirect {r s : ℕ} (hSet : N = {r, s}) (hr : r ∈ N) (hHeavy : L ≤ w r)
        (hPairWeight : k ≤ w r + w s - 3) : ∃ y ∈ E, r + 1 ≤ y ∧ r ∣ y + 1 := by
      obtain ⟨a, haG, hra, hrDvd⟩ := hNext hr
      rcases hCases haG with haE | haB | haN
      · exact ⟨a, haE, hra, hrDvd⟩
      · exact (hNoBinaryChain hHeavy haG haB (Or.inl ⟨by omega, hrDvd⟩)).elim
      have haEq : a = s := by
        rw [hSet] at haN
        simp only [Finset.mem_insert, Finset.mem_singleton] at haN
        omega
      subst a
      obtain ⟨y, hyG, hsy, hsDvd⟩ := hNext haN
      rcases hCases hyG with hyE | hyB | hyN
      · have hPositive : 0 < w r := by dsimp only [L] at hHeavy; omega
        have hPair := chain_pair_power_le (hPrimeG r (hNG hr)).1 (hPrimeG r (hNG hr)).2
          hPositive (hPower r) (show (2 : ℕ) ^ w s ∣ s + 1 from pow_padicValNat_dvd) hrDvd hsy
        exact (hNoTallEleven hyE
          ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hPairWeight).trans hPair)).elim
      · exact (hNoBinaryChain hHeavy hyG hyB
          (Or.inr (Or.inl ⟨s, by omega, by omega, hrDvd, hsDvd⟩))).elim
      · rw [hSet] at hyN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
        omega
    obtain ⟨r, s, hrs, hSet⟩ := Finset.card_eq_two.mp hNTwo
    have hrN : r ∈ N := by rw [hSet]; simp
    have hsN : s ∈ N := by rw [hSet]; simp
    have hPairBudget : m ≤ 1304 + (w r + w s) := by
      simpa only [hSet, Finset.sum_pair hrs] using hBudget
    have hPairWeight : k ≤ w r + w s - 3 := by dsimp only [k]; omega
    have hSetSwap : N = {s, r} := by rw [hSet, Finset.pair_comm]
    have hPairWeightSwap : k ≤ w s + w r - 3 := by rwa [add_comm (w s)]
    by_cases hrHeavy : L ≤ w r
    · obtain ⟨y, hyE, hry, hrDvd⟩ := hDirect hSet hrN hrHeavy hPairWeight
      by_cases hsHeavy : L ≤ w s
      · obtain ⟨z, hzE, _, hsDvd⟩ := hDirect hSetSwap hsN hsHeavy hPairWeightSwap
        have hEOne : E.card = 1 := by
          have hPos := Finset.card_pos.mpr ⟨y, hyE⟩
          omega
        obtain ⟨a, hESet⟩ := Finset.card_eq_one.mp hEOne
        have hEq : z = y := (Finset.mem_singleton.mp (hESet ▸ hzE)).trans
          (Finset.mem_singleton.mp (hESet ▸ hyE)).symm
        subst z
        have hrPos : 0 < w r := by dsimp only [L] at hrHeavy; omega
        have hsPos : 0 < w s := by dsimp only [L] at hsHeavy; omega
        have hSum : 3 ≤ w r + w s := by dsimp only [L] at hrHeavy hsHeavy; omega
        have hStar := star_pair_power_le (hGPrime r (hNG hrN)) (hGPrime s (hNG hsN)) hrs
          hrPos hsPos hSum (hPower r) (hPower s) hrDvd hsDvd
        exact hNoTallEleven hyE
          ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hPairWeight).trans hStar)
      · have hrWeight : k ≤ w r := by dsimp only [L, k] at hsHeavy ⊢; omega
        exact hTooHeavy hrWeight hyE hry
    · have hsWeight : k ≤ w s := by dsimp only [L, k] at hrHeavy ⊢; omega
      obtain ⟨y, hyE, hsy, _⟩ := hDirect hSetSwap hsN (hLk.trans hsWeight) hPairWeightSwap
      exact hTooHeavy hsWeight hyE hsy

  have hBLo : 3 ≤ B.card :=
    core45_far_three_large_binary_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ :=
    large_seed_support_partition hGPrime hGSize hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hParts := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
    Finset.card_union_of_disjoint hBE] at hParts
  change G.card = B.card + E.card + N.card at hParts
  have hBCard : B.card = 3 := by omega
  obtain ⟨p, hpB, q, hqN, hqDvd⟩ := core45_far_three_large_binary_has_nonseed_successor_divisor
    h hS hm4 he4 hb hCore hAbsent hCount hm hBCard
  change p ∈ B at hpB
  change q ∈ N at hqN
  obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hpB
  have hqG := hNG hqN
  have hpRaw : p ∣ 2 ^ m + 1 :=
    (binary_normalized_dvd_iff hm4 (hGPrime p hpG)
      ((by decide : (5 : ℕ) ≤ 122).trans_lt (hGSize p hpG))).mp hpX
  have hqBefore : q < p := by
    have hqLe := Nat.le_of_dvd (Nat.succ_pos p) hqDvd
    have hqNe : q ≠ p := fun hEq => (Finset.mem_filter.mp hqN).2.1 (hEq.symm ▸ hpRaw)
    have hpOdd := Nat.Prime.odd_of_ne_two (hPrimeG p hpG).1 (hPrimeG p hpG).2
    have hqOdd := Nat.Prime.odd_of_ne_two (hPrimeG q hqG).1 (hPrimeG q hqG).2
    rw [Nat.odd_iff] at hpOdd hqOdd
    omega
  have hqWeight : w q ≤ m / 4 + 5 :=
    binary_successor_weight_le_of_binary_supplier hm4 (by omega) (hGPrime p hpG)
      (hGPrime q hqG).pos hpRaw hqDvd
  have hRest : (N.erase q).card = 1 := by rw [Finset.card_erase_of_mem hqN, hNTwo]
  obtain ⟨r, hRestSet⟩ := Finset.card_eq_one.mp hRest
  have hrRest : r ∈ N.erase q := hRestSet ▸ Finset.mem_singleton_self r
  obtain ⟨hrqNe, hrN⟩ := Finset.mem_erase.mp hrRest
  have hNSet : N = {q, r} := calc
    _ = insert q (N.erase q) := (Finset.insert_erase hqN).symm
    _ = _ := by rw [hRestSet]
  have hPairBudget : m ≤ 1304 + (w q + w r) := by
    simpa only [hNSet, Finset.sum_pair hrqNe.symm] using hBudget
  have hrWeight : k ≤ w r := by dsimp only [k]; omega
  have hrHeavy := hLk.trans hrWeight
  obtain ⟨y, hyG, hry, hrDvd⟩ := hNext hrN
  rcases hCases hyG with hyE | hyB | hyN
  · exact hTooHeavy hrWeight hyE hry
  · exact hNoBinaryChain hrHeavy hyG hyB (Or.inl ⟨by omega, hrDvd⟩)
  · have hEq : y = q := by
      rw [hNSet] at hyN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
      omega
    subst y
    exact hNoBinaryChain hrHeavy hpG hpRaw
      (Or.inr (Or.inl ⟨q, by omega, hqBefore, hrDvd, hqDvd⟩))

#print axioms core45_far_three_quarter_eleven_pow_bound_of_at_most_two_nonseeds

end OMA.Erdos1052Z11FarThreeQuarterSmallNonseed
