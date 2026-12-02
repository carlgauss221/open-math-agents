import Erdos1052Z11LargeTailAbundanceGap
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11HigherBinaryHalfIndices
import Erdos1052Z11SevenLargeBinaryBoundAtTwenty
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11FiveLargeElevenSupplier
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenLargeGapAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds
  (abundance_eq_of_balance seedRatio seedRatio_le seedRatio_nonneg)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open private W weight_one from Erdos1052Z11Without240283
open private tail_weights_le_pow from Erdos1052Z11LargeTailAbundanceGap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 6000

/-- One large nonseed must carry binary weight at least 400. Its successor
supplier is another exterior above the resulting floor. -/
private theorem two_large_exteriors_ge_1e120 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → 6 ≤ G.card → G.card ≤ 10 →
      ∃ p ∈ G, ∃ q ∈ G, p < q ∧ 10 ^ 120 ≤ p ∧ 10 ^ 120 ≤ q := by
  intro P T G hCount hGLo hGHi
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨_, hST, hTotal, hBLo, hELo, _⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount hGLo
  change S.card + G.card = T.card at hST
  change B.card + E.card + N.card = G.card at hTotal
  change 2 ≤ B.card at hBLo
  change 1 ≤ E.card at hELo
  have hLight (p : ℕ) (hp : p ∈ S) : w p ≤ 149 := by
    by_contra! hToo
    have hDvd : (2 : ℕ) ^ 150 ∣ p + 1 :=
      (pow_dvd_pow 2 hToo).trans pow_padicValNat_dvd
    have hHi : p + 1 < (2 : ℕ) ^ 150 :=
      (Nat.add_le_add_right (Finset.mem_filter.mp hp).2 1).trans_lt (by decide +kernel)
    exact hHi.not_ge (Nat.le_of_dvd (Nat.succ_pos p) hDvd)
  have hSmallBound : (∑ p ∈ S, w p) ≤ S.card * 149 := calc
    _ ≤ ∑ _p ∈ S, 149 := Finset.sum_le_sum hLight
    _ = _ := by simp
  have hHeavy : ∃ p ∈ N, 400 ≤ w p := by
    by_contra! hAllLight
    have hNBound : (∑ p ∈ N, w p) ≤ N.card * 399 := calc
      _ ≤ ∑ _p ∈ N, 399 := Finset.sum_le_sum fun p hp => Nat.le_of_lt_succ (hAllLight p hp)
      _ = _ := by simp
    have hm : 5006 ≤ m :=
      (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
    have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
    change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
    omega
  obtain ⟨p, hpN, hpWeight⟩ := hHeavy
  have hpDvd : (2 : ℕ) ^ 400 ∣ p + 1 :=
    (pow_dvd_pow 2 hpWeight).trans pow_padicValNat_dvd
  have hpFloor : (10 : ℕ) ^ 120 ≤ p := Nat.le_of_succ_le_succ
    ((by decide +kernel : (10 : ℕ) ^ 120 + 1 ≤ 2 ^ 400).trans
      (Nat.le_of_dvd (Nat.succ_pos p) hpDvd))
  obtain ⟨q, hqG, hpq, _⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hpN
  change p < q at hpq
  exact ⟨p, (Finset.mem_filter.mp hpN).1, q, hqG, hpq, hpFloor, hpFloor.trans hpq.le⟩

/-- Two very large exteriors reduce the product bound for the large factors. -/
theorem core45_large_weight_product_le_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → 6 ≤ G.card → G.card ≤ 10 →
    (∏ p ∈ G, W p) ≤ W (10 ^ 45) ^ (G.card - 2) * W (10 ^ 120) ^ 2 := by
  intro P C T G hCount hGLo hGHi
  let L : ℕ := 10 ^ 45
  let J : ℕ := 10 ^ 120
  obtain ⟨p, hpG, q, hqG, hpq, hpFloor, hqFloor⟩ :=
    two_large_exteriors_ge_1e120 h hS hm4 he4 hb hCore hCount hGLo hGHi
  let H : Finset ℕ := {p, q}
  have hHG : H ⊆ G := Finset.insert_subset hpG (Finset.singleton_subset_iff.mpr hqG)
  have hHCard : H.card = 2 := by simp [H, hpq.ne]
  have hGRest : (G \ H).card = G.card - 2 := by rw [Finset.card_sdiff_of_subset hHG, hHCard]
  have hFloorH (a : ℕ) (ha : a ∈ H) : J ≤ a := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hpFloor
    · exact (Finset.mem_singleton.mp ha).symm ▸ hqFloor
  have hHeavyBound := tail_weights_le_pow (show 0 < J by decide) hHCard.le hFloorH
  have hRestBound := tail_weights_le_pow (show 0 < L by decide) hGRest.le
    (fun a ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2.le)
  have hNonneg (a : ℕ) : 0 ≤ W a := zero_le_one.trans (weight_one a)
  rw [← Finset.prod_sdiff hHG]
  exact mul_le_mul hRestBound hHeavyBound
    (Finset.prod_nonneg fun a _ => hNonneg a) (pow_nonneg (hNonneg _) _)

/-- With ten large exteriors, two much larger factors keep the abundance
gap within the checked ninth-prime window. -/
theorem core45_raw_gap_lt_sixteen_of_ten_large {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 10 → U ⊆ T → U.card = 10 → (∀ p ∈ U, p ≤ 10 ^ 45) →
    2 - (∏ p ∈ C ∪ U, W p) < (16 : ℚ) / 10 ^ 45 := by
  intro P C T G hCount hG hU hUCard hSmall
  let D := C ∪ U
  let L : ℕ := 10 ^ 45
  let J : ℕ := 10 ^ 120
  let m := padicValNat 2 n
  let e := n.factorization 11
  let R := ∏ p ∈ D, W p
  let F := seedRatio m e * ∏ p ∈ P \ D, W p
  let K := seedRatio 5006 382 * (W L ^ 8 * W J ^ 2)
  change 2 - R < (16 : ℚ) / 10 ^ 45
  have hm : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have he : 382 ≤ e := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    omega
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hRest : P \ D = T \ U := by
    ext x
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hCard : (P \ D).card ≤ 10 := by
    rw [hRest, Finset.card_sdiff_of_subset hU, hUCard]
    omega
  have hGSub : G ⊆ P \ D := by
    rw [hRest]
    intro p hp
    obtain ⟨hpT, hpHi⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpT, fun hpU => hpHi.not_ge (hSmall p hpU)⟩
  have hEq : G = P \ D := Finset.eq_of_subset_of_card_le hGSub (hCard.trans hG.ge)
  have hGLo : 6 ≤ G.card := by rw [hG]; decide
  have hTailBound := core45_large_weight_product_le_at_twenty h hS hm4 he4 hb hCore
    hCount hGLo hG.le
  change (∏ a ∈ G, W a) ≤ W L ^ (G.card - 2) * W J ^ 2 at hTailBound
  rw [hG] at hTailBound
  rw [hEq] at hTailBound
  have hNonneg (a : ℕ) : 0 ≤ W a := zero_le_one.trans (weight_one a)
  have hFBound : F ≤ K :=
    mul_le_mul (seedRatio_le hm he) hTailBound
      (Finset.prod_nonneg fun a _ => hNonneg a) (seedRatio_nonneg _ _)
  have hRPos : 0 ≤ R := Finset.prod_nonneg fun a _ => hNonneg a
  have hKPos : 0 ≤ K :=
    mul_nonneg (seedRatio_nonneg _ _)
      (mul_nonneg (pow_nonneg (hNonneg L) _) (pow_nonneg (hNonneg J) _))
  have hBalance : F * R = 2 := by
    dsimp only [F, R]
    rw [mul_assoc, Finset.prod_sdiff hDP, abundance_eq_of_balance hP E]
  by_contra! hLarge
  have hRBound : R ≤ 2 - (16 : ℚ) / 10 ^ 45 := by linarith
  have hNumeric : K * (2 - (16 : ℚ) / 10 ^ 45) < 2 := by decide +kernel
  have hStrict : F * R < 2 := calc
    _ ≤ K * R := mul_le_mul_of_nonneg_right hFBound hRPos
    _ ≤ K * (2 - (16 : ℚ) / 10 ^ 45) := mul_le_mul_of_nonneg_left hRBound hKPos
    _ < _ := hNumeric
  exact hStrict.ne hBalance

#print axioms core45_large_weight_product_le_at_twenty
#print axioms core45_raw_gap_lt_sixteen_of_ten_large

end OMA.Erdos1052Z11NearTenLargeGapAtTwenty
