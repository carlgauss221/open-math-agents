import Erdos1052Z11AbsorbedBinaryLinkRatio
import Erdos1052Z11ThreeBinaryAbsorptionAtTwenty
import Erdos1052Z11Core45SixLargeTwoNonseedLinks
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11MixedSupplierDenominatorModel

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks
  (core45_six_large_two_nonseed_links_of_binary_support)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ReducedCoreBinaryCancellation (core45_reduced_num_dvd_379)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ThreeBinaryAbsorptionAtTwenty
  (core45_four_denominator_model_with_three_binary_at_twenty)
open OMA.Erdos1052Z11AbsorbedBinaryLinkRatio (absorbed_binary_link_ratio)
open private W weight_one from Erdos1052Z11Without240283
open private core45_den_le from Erdos1052Z11Core45ReducedDenominator

set_option maxRecDepth 17000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1000

/-- Absorbing the three binary factors and the nonseed they supply leaves
the eleven seed, its unique large factor, and the other nonseed. The
known denominator retains only one more binary power than that nonseed. -/
theorem core45_three_denominator_model_of_mixed_suppliers_at_twenty {n b p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun x => x ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun x => x ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    let J := S.filter (fun x => x ∣ (1 + 11 ^ e) / 122)
    let s := ∏ x ∈ J, x
    let F := ∏ x ∈ C, W x
    let D := F.den * ∏ x ∈ S, x
    let w (x : ℕ) := padicValNat 2 (x + 1)
    let Q := (11 : ℕ) ^ e
    T.card ≤ 20 → G.card = 6 → B.card = 3 → N.card = 2 →
      p ∈ B → q ∈ N → q ∣ p + 1 →
      ∃ r ∈ N, ∃ y ∈ E, ∃ A : ℕ,
        0 < r ∧ 0 < y ∧ 0 < A ∧ 0 < D ∧ D ≤ 10 ^ 697 ∧ 0 < s ∧ s ≤ 10 ^ 503 ∧
        r + 1 ≤ y ∧ r ∣ y + 1 ∧ 1 + Q = 122 * (y * s) ∧ w r ≤ m - 383 ∧
        ((A : ℚ) / (↑(D * 2 ^ (w r + 1) : ℕ) : ℚ)) *
          ((((Q : ℚ) + 1) / (Q : ℚ)) * (((y : ℚ) + 1) / (y : ℚ)) *
            (((r : ℚ) + 1) / (r : ℚ))) = 2 := by
  intro P C T S G m e B E N J s F D w Q hCount hG hB hN hpB hqN hqLink
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let U := ({q} : Finset ℕ)
  let R := (∏ x ∈ C ∪ S, W x) * (W (2 ^ m) * ∏ x ∈ B, W x)
  obtain ⟨r, hrN, y, hyE, hqr, hNSet, _, _, _, hry, hrDvd, _, _, _⟩ :=
    core45_six_large_two_nonseed_links_of_binary_support h hS hm4 he4 hb hCore
      hCount hG hN hpB hqN hqLink
  change r ∈ N at hrN
  change y ∈ E at hyE
  change N = {q, r} at hNSet
  have hPrimeT (x : ℕ) (hx : x ∈ T) : x.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hx).1))
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hPrimeG (x : ℕ) (hx : x ∈ G) : x.Prime := hPrimeT x (hGT hx)
  have hLarge (x : ℕ) (hx : x ∈ G) : 122 < x :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hx).2
  have hBPos (x : ℕ) (hx : x ∈ B) : 0 < x := (hPrimeG x (Finset.mem_of_mem_filter _ hx)).pos
  have hSPos (x : ℕ) (hx : x ∈ S) : 0 < x := (hPrimeT x (hST hx)).pos
  have hqG : q ∈ G := Finset.mem_of_mem_filter _ hqN
  have hqPrime := hPrimeG q hqG
  have hrPos := (hPrimeG r (Finset.mem_of_mem_filter _ hrN)).pos
  have hyPos := (hPrimeG y (Finset.mem_of_mem_filter _ hyE)).pos
  have hUPos (x : ℕ) (hx : x ∈ U) : 0 < x := by
    obtain rfl := Finset.mem_singleton.mp hx
    exact hqPrime.pos
  have hBEven (x : ℕ) (hx : x ∈ B) : 2 ∣ x + 1 := by
    have hxG := hBG hx
    have hxLarge := hLarge x hxG
    obtain ⟨k, hk⟩ := (hPrimeG x hxG).odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ x ∈ T, x at hXY
  change Nat.Coprime X Y at hCoprime
  obtain ⟨hPart, hBE, hBN, hEN⟩ :=
    large_seed_support_partition hPrimeG hLarge hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hCards : G.card = B.card + E.card + N.card := by
    rw [← Finset.card_union_of_disjoint hBE, ← Finset.card_union_of_disjoint hBEN, ← hPart]
  have hESet : E = {y} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hyE)
      (by rw [Finset.card_singleton]; omega)).symm
  have hRest : G \ B = E ∪ N := by
    ext x
    simp only [hPart, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · tauto
    · rintro (hxE | hxN)
      · exact ⟨Or.inl (Or.inr hxE), fun hxB => (Finset.disjoint_left.mp hBE hxB hxE).elim⟩
      · exact ⟨Or.inr hxN, fun hxB => (Finset.disjoint_left.mp hBN hxB hxN).elim⟩
  have hXProd := prime_divisor_filter_product_eq hPrimeT ((dvd_mul_right X Y).trans hXY)
  have hBSupport : B ⊆ T.filter (fun x => x ∣ X) := fun x hx => by
    obtain ⟨hxG, hxX⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hGT hxG, hxX⟩
  have hBX : (∏ x ∈ B, x) ∣ 2 ^ m + 1 := calc
    _ ∣ ∏ x ∈ T.filter (fun x => x ∣ X), x := Finset.prod_dvd_prod_of_subset _ _ id hBSupport
    _ = X := hXProd
    _ ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hULink : (∏ x ∈ U, x) ∣ ∏ x ∈ B, (x + 1) := by
    dsimp only [U]
    rw [Finset.prod_singleton]
    exact hqLink.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hpB)
  have hUCoprime : Nat.Coprime 2 (∏ x ∈ U, x) := by
    dsimp only [U]
    rw [Finset.prod_singleton]
    exact (Nat.coprime_primes (by decide) hqPrime).mpr (by
      have hqLarge := hLarge q hqG
      omega)
  let k := 379 + B.card + (∑ x ∈ S, w x) + (∑ x ∈ U, w x)
  have hM := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ x ∈ S, w x) + (G.card - N.card) + (∑ x ∈ N, w x) + 379 at hM
  rw [hG, hN, hNSet, Finset.sum_pair hqr] at hM
  have hMEq : m = k + (w r + 1) := by
    dsimp only [k, U]
    rw [hB, Finset.sum_singleton]
    omega
  have hK : k ≤ m := by omega
  have hMSub : m - k = w r + 1 := by omega
  have hwCap : w r ≤ m - 383 := by omega
  have hWPos (x : ℕ) : 0 < W x := zero_lt_one.trans_le (weight_one x)
  have hFPos : 0 < F := Finset.prod_pos fun x _ => hWPos x
  obtain ⟨A, hAPos, hALink⟩ := absorbed_binary_link_ratio
    hFPos (core45_reduced_num_dvd_379 b hb) hSPos hBPos hUPos hBEven hBX hULink hUCoprime hK
  change F * (∏ x ∈ S, W x) * (W (2 ^ m) * ∏ x ∈ B, W x) * (∏ x ∈ U, W x) =
    (A : ℚ) / (↑(D * 2 ^ (m - k) : ℕ) : ℚ) at hALink
  dsimp only [U] at hALink
  rw [Finset.prod_singleton, hMSub] at hALink
  have hCS : Disjoint C S := Finset.disjoint_left.mpr fun x hxC hxS =>
    (Finset.mem_sdiff.mp (hST hxS)).2 hxC
  have hRLink : R * W q = (A : ℚ) / (↑(D * 2 ^ (w r + 1) : ℕ) : ℚ) := by
    dsimp only [R]
    rw [Finset.prod_union hCS]
    exact hALink
  obtain ⟨hDCard, _, _, _, hBalance, _, hY, hsCap⟩ :=
    core45_four_denominator_model_with_three_binary_at_twenty h hS hm4 he4 hb hCore hCount hG hB
  change (insert Q (G \ B)).card = 4 at hDCard
  change R * (∏ x ∈ insert Q (G \ B), W x) = 2 at hBalance
  change 1 + Q = 122 * ((∏ x ∈ E, x) * s) at hY
  change s ≤ 10 ^ 503 at hsCap
  rw [hESet, Finset.prod_singleton] at hY
  have h11Out : Q ∉ G \ B := by
    intro hm
    rw [Finset.insert_eq_of_mem hm, Finset.card_sdiff_of_subset hBG, hG, hB] at hDCard
    omega
  rw [Finset.prod_insert h11Out, hRest, Finset.prod_union hEN, hESet, Finset.prod_singleton,
    hNSet, Finset.prod_pair hqr] at hBalance
  have hsPos : 0 < s := Finset.prod_pos fun x hx => hSPos x (Finset.mem_of_mem_filter _ hx)
  have hDPos : 0 < D := Nat.mul_pos (Rat.den_pos F) (Finset.prod_pos hSPos)
  have hSmall := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hDCap : D ≤ 10 ^ 697 := calc
    _ ≤ 10 ^ 194 * 10 ^ 503 := Nat.mul_le_mul (core45_den_le b hb) hSmall
    _ = _ := (pow_add (10 : ℕ) 194 503).symm
  refine ⟨r, hrN, y, hyE, A, hrPos, hyPos, hAPos, hDPos, hDCap, hsPos, hsCap,
    hry, hrDvd, hY, hwCap, ?_⟩
  have hWeight (x : ℕ) (hx : 0 < x) : W x = ((x : ℚ) + 1) / (x : ℚ) := by
    have hxRat : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [W, add_div, div_self hxRat]
  rw [← hWeight Q (Nat.pow_pos (by decide)), ← hWeight y hyPos, ← hWeight r hrPos, ← hRLink]
  calc
    _ = R * (W Q * (W y * (W q * W r))) := by ac_rfl
    _ = 2 := hBalance

#print axioms core45_three_denominator_model_of_mixed_suppliers_at_twenty

end OMA.Erdos1052Z11MixedSupplierDenominatorModel
