import Erdos1052Z11NineSmallSuccessorWeight
import Erdos1052Z11ThreeNonseedRootWeight
import Erdos1052Z11NineHeavyNonseedElevenPath
import Erdos1052Z11NineAtLeastTwoLargeNonseeds
import Erdos1052Z11NineAtLeastFourLargeBinary
import Erdos1052Z11SevenLargeBinaryBoundAtTwenty
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds

namespace OMA.Erdos1052Z11NineElevenSourceAndFloor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineSmallSuccessorWeight (core45_nine_small_successor_weight_le_873)
open OMA.Erdos1052Z11ThreeNonseedRootWeight
open OMA.Erdos1052Z11NineNonseedWeightBudget (core45_nine_nonseed_weight_budget)
open OMA.Erdos1052Z11NineBinaryTwoNonseedChainBound (binary_prime_succ_le_of_seed_dvd)
open OMA.Erdos1052Z11NineHeavyNonseedElevenPath
  (core45_nine_heavy_nonseed_eleven_path core45_nine_two_nonseeds_eleven_ge_838)
open OMA.Erdos1052Z11NineAtLeastTwoLargeNonseeds (core45_nine_at_least_two_large_nonseeds)
open OMA.Erdos1052Z11NineAtLeastTwoLargeEleven (core45_nine_at_least_two_large_eleven)
open OMA.Erdos1052Z11NineAtLeastFourLargeBinary (core45_nine_at_least_four_large_binary)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (binary_successor_weight_le_of_binary_supplier)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

/-- In the three-nonseed allocation, some eleven seed factor supplies a
large prime, and neither of the two small eleven exponents is possible. -/
theorem core45_nine_three_nonseeds_eleven_source_and_floor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → N.card = 3 →
      (∃ y ∈ E, ∃ p ∈ N, p ∣ y + 1) ∧ 838 ≤ e := by
  intro P T G e E N hCount hNine hThree
  let m := padicValNat 2 n
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Y := (1 + 11 ^ e) / 122
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp
        (Finset.mem_of_mem_filter _ hp)).1))
  have hLarge (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hOdd (p : ℕ) (hp : p ∈ G) : Odd p :=
    (hPrime p hp).odd_of_ne_two (by have := hLarge p hp; omega)
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hYPos : 0 < Y := Nat.div_pos
    ((by decide : (122 : ℕ) ≤ 1 + 11 ^ (2 : ℕ)).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (show 2 ≤ e by omega)) 1))
    (by decide)
  have hEOfDvd {p : ℕ} (hp : p ∈ G) (hd : p ∣ 1 + 11 ^ e) : p ∈ E :=
    Finset.mem_filter.mpr ⟨hp, (eleven_normalized_dvd_iff he4
      (hPrime p hp) (hLarge p hp)).mpr hd⟩
  have hNext (p : ℕ) (hp : p ∈ N) : ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1 :=
    core45_large_nonseed_has_successor_supplier h hS hb hCore hp
  let source (p : ℕ) := if hp : p ∈ N then Classical.choose (hNext p hp) else 0
  have hChosen (p : ℕ) (hp : p ∈ N) :
      source p ∈ G ∧ p + 1 ≤ source p ∧ p ∣ source p + 1 := by
    simpa only [source, dif_pos hp] using Classical.choose_spec (hNext p hp)
  let R := N.image source \ N
  have hRG : R ⊆ G := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hp).1
    exact (hChosen q hq).1
  have hSource (p : ℕ) (hp : p ∈ N) : source p ∈ N ∪ R := by
    by_cases hpN : source p ∈ N
    · exact Finset.mem_union_left _ hpN
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem source hp, hpN⟩)
  have hKind (p : ℕ) (hp : p ∈ R) : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
    by_contra! hNone
    exact (Finset.mem_sdiff.mp hp).2
      (Finset.mem_filter.mpr ⟨hRG hp, hNone⟩)
  have hmLo := (core45_nine_nonseed_weight_budget h hS hm4 he4 hb hCore hCount hNine).1
  change 5314 ≤ m at hmLo
  have hSmall := core45_nine_small_successor_weight_le_873 h hS hm4 he4 hb hCore hCount hNine
  change (∑ p ∈ S, w p) ≤ 873 at hSmall
  have hBalance := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hBalance
  rw [hNine, hThree] at hBalance
  have hContradiction
      (hCase : e ≤ 386 ∨ ∀ y ∈ E, ∀ p ∈ N, ¬ p ∣ y + 1) : False := by
    have hESmall (q : ℕ) (hq : q ∈ R) (hqDvd : q ∣ 1 + 11 ^ e) :
        q + 1 ≤ (2 : ℕ) ^ 1330 := by
      have hqE := hEOfDvd (hRG hq) hqDvd
      have heCap : e ≤ 386 := by
        rcases hCase with heCap | hIdle
        · exact heCap
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hq).1
          exact (hIdle _ hqE p hp (hChosen p hp).2.2).elim
      have hqY : q ∣ Y := (Finset.mem_filter.mp hqE).2
      calc
        _ ≤ Y + 1 := Nat.succ_le_succ (Nat.le_of_dvd hYPos hqY)
        _ ≤ ((1 + (11 : ℕ) ^ 386) / 122) + 1 := Nat.succ_le_succ
          (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heCap) 1))
        _ ≤ _ := by decide +kernel
    have hRoot (q : ℕ) (hq : q ∈ R) : q + 1 ≤ (2 : ℕ) ^ (m / 2 + 1) := by
      rcases hKind q hq with hqB | hqE
      · exact binary_prime_succ_le_of_seed_dvd (by omega) (Nat.odd_iff.mpr (by omega))
          (hPrime q (hRG hq)) (by rwa [show 2 * (m / 2) = m by omega])
      · exact (hESmall q hq hqE).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    have hDirect (p : ℕ) (hp : p ∈ N) (hpRoot : source p ∈ R) : w p ≤ m / 4 + 5 := by
      have hqG := (hChosen p hp).1
      have hqD := (hChosen p hp).2.2
      rcases hKind (source p) hpRoot with hqB | hqE
      · exact binary_successor_weight_le_of_binary_supplier hm4 (by omega)
          (hPrime _ hqG) (hPrime p (hNG hp)).pos hqB hqD
      · have hPow : (2 : ℕ) ^ w p ≤ p + 1 :=
          Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd
        have hCap : (2 : ℕ) ^ w p ≤ 2 ^ 1330 :=
          hPow.trans ((hChosen p hp).2.1.trans ((Nat.le_succ _).trans (hESmall _ hpRoot hqE)))
        exact ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hCap).trans (by omega)
    have hWeight : (∑ p ∈ N, w p) ≤ 3 * (m / 4 + 5) :=
      three_nonseed_root_weight_le (source := source) (R := R) hThree
        (fun p hp => ⟨hPrime p (hNG hp), by have := hLarge p (hNG hp); omega⟩)
        (fun p hp => ⟨(hChosen p hp).2.1, hSource p hp, (hChosen p hp).2.2⟩)
        (fun q hq => hOdd q (hRG hq))
        hRoot hDirect
    omega
  refine ⟨?_, ?_⟩
  · by_contra! hNoSource
    exact hContradiction (Or.inr hNoSource)
  · have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    rcases hCases with hCase | hCase | hCase
    · exact (hContradiction (Or.inl (by omega))).elim
    · exact (hContradiction (Or.inl (by omega))).elim
    · exact hCase

/-- The remaining seed counts at nine large exteriors all force a large
eleven-source edge and put the eleven exponent in the range starting at 838. -/
theorem core45_nine_eleven_source_and_floor {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 →
      ((B.card, E.card, N.card) = (4,2,3) ∨
        (B.card, E.card, N.card) = (4,3,2) ∨
        (B.card, E.card, N.card) = (5,2,2)) ∧
      (∃ y ∈ E, ∃ p ∈ N, p ∣ y + 1) ∧ 838 ≤ e := by
  intro P T G m e B E N hCount hNine
  have hB := (core45_nine_at_least_four_large_binary h hS hm4 he4 hb hCore hCount hNine).1
  have hE := core45_nine_at_least_two_large_eleven h hS hm4 he4 hb hCore hCount hNine
  have hN := core45_nine_at_least_two_large_nonseeds h hS hm4 he4 hb hCore hCount hNine
  obtain ⟨_, _, hTotal, _, _, _⟩ := core45_at_twenty_seed_counts_of_six_large
    h hS hm4 he4 hb hCore hCount (show 6 ≤ G.card by omega)
  change 4 ≤ B.card at hB
  change 2 ≤ E.card at hE
  change 2 ≤ N.card at hN
  change B.card + E.card + N.card = G.card at hTotal
  have hShape : N.card = 3 ∧ E.card = 2 ∧ B.card = 4 ∨
      N.card = 2 ∧ E.card = 3 ∧ B.card = 4 ∨ N.card = 2 ∧ E.card = 2 ∧ B.card = 5 := by
    omega
  refine ⟨?_, ?_⟩
  · rcases hShape with ⟨hN, hE, hB⟩ | ⟨hN, hE, hB⟩ | ⟨hN, hE, hB⟩
    · exact Or.inl (by rw [hN, hE, hB])
    · exact Or.inr (Or.inl (by rw [hN, hE, hB]))
    · exact Or.inr (Or.inr (by rw [hN, hE, hB]))
  by_cases hTwo : N.card = 2
  · refine ⟨?_, core45_nine_two_nonseeds_eleven_ge_838 h hS hm4 he4 hb hCore hCount hNine hTwo⟩
    obtain ⟨r, s, hPair, _, _, _, _, y, hy, _, hPath⟩ :=
      core45_nine_heavy_nonseed_eleven_path h hS hm4 he4 hb hCore hCount hNine hTwo
    change y ∈ E at hy
    change N = {r, s} at hPair
    rcases hPath with hr | ⟨_, _, _, hs, _⟩
    · exact ⟨y, hy, r, hPair.symm ▸ Finset.mem_insert_self _ _, hr⟩
    · exact ⟨y, hy, s, hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hs⟩
  · exact core45_nine_three_nonseeds_eleven_source_and_floor h hS hm4 he4 hb hCore
      hCount hNine (show N.card = 3 by omega)

#print axioms core45_nine_three_nonseeds_eleven_source_and_floor
#print axioms core45_nine_eleven_source_and_floor

end OMA.Erdos1052Z11NineElevenSourceAndFloor
