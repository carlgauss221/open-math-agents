import Erdos1052Z11ElevenBlocksAtFourteen
import Erdos1052Z11ElevenSquareSeedBlocks
import Erdos1052Z11LargeBinaryExteriorPair
import Erdos1052Z11SaturatedBinaryRequiresLargeEleven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSquareExteriorTail

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11ElevenBlocksAtFourteen (core45_separate_eleven_blocks)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (eleven_square_seed_blocks)
open OMA.Erdos1052Z11LargeBinaryExteriorPair (exterior_primes_gt_of_two_large_factors)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private saturated_exterior_cover from Erdos1052Z11SaturatedBinaryRequiresLargeEleven

set_option maxRecDepth 13000
set_option maxHeartbeats 4700000
set_option exponentiation.threshold 5100

/-- Two large eleven-seed blocks occupy two of the four remaining places.
The binary seed divisor and the nonseed prime have size greater than 10^700. -/
theorem core45_eleven_square_tail {n b k L : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11)
    (hk : k.Prime) (hkLo : 191 ≤ k) (hSquare : n.factorization 11 / 2 = k ^ 2)
    (hL : 0 < L) (hLHi : L ≤ 10 ^ 700) (hBlock : 122 * (10 ^ 265 * L) < 11 ^ (2 * k)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → U ⊆ T → U.card = 10 → (∀ p ∈ U, p < 10 ^ 39) →
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 840 → (∏ p ∈ U, p) ≤ 10 ^ 265 →
    (T \ U).card = 4 ∧ ∀ p ∈ T \ U, L < p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 14 → U ⊆ T → _ → _ → (∑ p ∈ U, w p) ≤ 840 → _ → _
  intro hCount hU hUCard hUSmall hUVal hUProd
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmEven : m % 2 = 0 := by omega
  have heEven : e % 2 = 0 := by omega
  change e / 2 = k ^ 2 at hSquare
  have heExact : e = 2 * k ^ 2 := by omega
  obtain ⟨A, B, hAB, hA, hB⟩ := eleven_square_seed_blocks
    (hk.odd_of_ne_two (by omega)) (show 3 ≤ k by omega)
    (show (10 ^ 265 * L) * 122 < 11 ^ (2 * k) by rwa [Nat.mul_comm _ 122])
  rw [← heExact] at hAB
  have hAY : ([A, B] : List ℕ).prod = Y := by simpa [Y] using hAB.symm
  have hSmallBlocks : ∀ a ∈ ([A, B] : List ℕ), 10 ^ 265 < a := by
    intro a ha
    have hBase := Nat.le_mul_of_pos_right (10 ^ 265) hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hBase.trans_lt hA
    · exact hBase.trans_lt hB
  obtain ⟨V, hV, hVSize, hVY, p, hp, r, hr, hpNo, hrNo, hpX, hrNoX, hrNoY⟩ :=
    core45_separate_eleven_blocks h hS hm4 he4 hb hCore he382
      hCount hU hUSmall hUProd hAY hSmallBlocks
  have hVT : V ⊆ T := hV.trans Finset.sdiff_subset
  have hVCard : V.card = 2 := hVSize
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun _ haU haV =>
    (Finset.mem_sdiff.mp (hV haV)).2 haU
  have hCover : T = insert r (insert p (U ∪ V)) :=
    saturated_exterior_cover hCount (by omega : U.card + V.card + 2 = 14)
      hU hVT hUV hp hr
      (fun hEq => hrNo (Finset.mem_insert.mpr (Or.inl hEq)))
      (fun hpU => hpNo (Finset.mem_union_left V hpU))
      (fun hpV => hpNo (Finset.mem_union_right U hpV))
      (fun hrU => hrNo (Finset.mem_insert_of_mem (Finset.mem_union_left V hrU)))
      (fun hrV => hrNo (Finset.mem_insert_of_mem (Finset.mem_union_right U hrV)))
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hT (q : ℕ) (hq : q ∈ T) : q.Prime ∧ q ≠ 2 := hP q (Finset.mem_sdiff.mp hq).1
  obtain ⟨hProduct, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ q ∈ T, q at hProduct
  change X.Coprime Y at hCoprime
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYDiv : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec heEven).1
  rw [hCover, Finset.prod_insert hrNo, Finset.prod_insert hpNo] at hProduct
  have hYr := ((hT r hr).1.coprime_iff_not_dvd.mpr
    (fun hrD => hrNoY (hrD.trans hYDiv))).symm
  have hYp := (hCoprime.coprime_dvd_left hpX).symm
  have hYPart : Y ∣ ∏ q ∈ U ∪ V, q :=
    hYp.dvd_of_dvd_mul_left (hYr.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hProduct))
  have hVLarge : ∀ q ∈ V, L < q :=
    exterior_primes_gt_of_two_large_factors hUV
      (fun q hq => (hT q (Finset.union_subset hU hVT hq)).1) hVCard hUProd
      (hAB ▸ hYPart) hL hA hB
  have hXr := ((hT r hr).1.coprime_iff_not_dvd.mpr
    (fun hrD => hrNoX (hrD.trans hXDiv))).symm
  have hXV : X.Coprime (∏ q ∈ V, q) :=
    Nat.Coprime.prod_right fun q hq => hCoprime.coprime_dvd_right (hVY q hq)
  have hXPart : X ∣ p * ∏ q ∈ U, q := by
    have hXRest := hXr.dvd_of_dvd_mul_left ((dvd_mul_right X Y).trans hProduct)
    rw [Finset.prod_union hUV, ← mul_assoc] at hXRest
    exact hXV.dvd_of_dvd_mul_right hXRest
  have hpBig : 10 ^ 700 < p := by
    by_contra! hpLe
    have hUPos : 0 < ∏ q ∈ U, q := Finset.prod_pos fun q hq => (hT q (hU hq)).1.pos
    have hXLo : (10 : ℕ) ^ 965 < X :=
      (by decide +kernel : (10 : ℕ) ^ 965 < (2 ^ 5006 + 1) / 5).trans_le
        (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hmLo) 1))
    apply hXLo.not_ge
    calc
      X ≤ p * ∏ q ∈ U, q := Nat.le_of_dvd (Nat.mul_pos (hT p hp).1.pos hUPos) hXPart
      _ ≤ 10 ^ 700 * 10 ^ 265 := Nat.mul_le_mul hpLe hUProd
      _ = 10 ^ 965 := (pow_add 10 700 265).symm
  have hpW : w p = 1 := binary_weight_of_even_seed (hT p hp).1 (hT p hp).2
    hmEven (hpX.trans hXDiv)
  have hVW : (∑ q ∈ V, w q) = V.card := calc
    _ = ∑ _q ∈ V, 1 := Finset.sum_congr rfl fun q hq =>
      binary_weight_of_even_seed (hT q (hVT hq)).1 (hT q (hVT hq)).2 heEven
        (by simpa only [Nat.add_comm] using (hVY q hq).trans hYDiv)
    _ = _ := by simp
  have hVal : m = (∑ q ∈ T, w q) + 379 := exterior_binary_weight hP E hm4 he4 hb hCP
  rw [hCover, Finset.sum_insert hrNo, Finset.sum_insert hpNo, Finset.sum_union hUV,
    hpW, hVW, hVCard] at hVal
  have hrPow : 2 ^ (m - 1222) ∣ r + 1 := two_pow_dvd_of_binary_weight (by omega : m - 1222 ≤ w r)
  have hrBig : 10 ^ 700 < r := Nat.lt_of_succ_lt_succ
    (((by decide +kernel : (10 : ℕ) ^ 700 + 1 < 2 ^ 3000).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 3000 ≤ m - 1222))).trans_le
      (Nat.le_of_dvd (Nat.succ_pos r) hrPow))
  have hTCard : T.card = 14 := by
    rw [hCover, Finset.card_insert_of_notMem hrNo, Finset.card_insert_of_notMem hpNo,
      Finset.card_union_of_disjoint hUV, hUCard, hVCard]
  refine ⟨by rw [Finset.card_sdiff_of_subset hU, hTCard, hUCard], ?_⟩
  intro q hq
  obtain ⟨hqT, hqU⟩ := Finset.mem_sdiff.mp hq
  change q ∈ T at hqT
  rw [hCover] at hqT
  simp only [Finset.mem_insert, Finset.mem_union] at hqT
  rcases hqT with rfl | rfl | hqIn | hqV
  · exact hLHi.trans_lt hrBig
  · exact hLHi.trans_lt hpBig
  · exact (hqU hqIn).elim
  · exact hVLarge q hqV

end OMA.Erdos1052Z11ElevenSquareExteriorTail
