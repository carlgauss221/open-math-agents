import Erdos1052Z11FarTenSmallOfSevenLarge
import Erdos1052Z11ExcludeAtMostSixLarge
import Erdos1052Z11ExteriorCore45Certificates
import Erdos1052Z11ExteriorSeedBounds
import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTenthWeightWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarTenSmallOfSevenLarge (core45_far_ten_small_of_seven_large)
open OMA.Erdos1052Z11ExcludeAtMostSixLarge (core45_at_least_seven_large_at_eighteen)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio seedRatio_le)
open private W weight_one from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45
open private weight_product_le_of_floor from Erdos1052Z11AbundanceTailWithFourLarge

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- Ten small exteriors determine the least prime past a prefix of nine.
The remaining exteriors contribute at most the specified weight bound. -/
theorem core45_far_tenth_weight_window_of_cutoffs {n b B₀ B₁ k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hB : 52 * 10 ^ 28 ≤ B₀) (hWeight : W B₀ ^ k ≤ W B₁ ^ 8) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ C
    let G := T.filter (fun p => B₀ < p)
    T.card ≤ 10 + k → G.card = k →
    (∃ V ⊆ T, V.card = 10 ∧ ∀ p ∈ V, p < 52 * 10 ^ 28) →
    ∀ U ⊆ T, U.card = 9 → (∀ p ∈ U, p ≤ B₀) →
      let D := C ∪ U
      ∃ x ∈ P \ D, (∀ p ∈ P \ D, x ≤ p) ∧ x < 52 * 10 ^ 28 ∧
        P \ insert x D = G ∧ (∏ p ∈ D, W p) * W x < 2 ∧
        2 ≤ (W (10 ^ 60) * W B₁ ^ 8) * (∏ p ∈ D, W p) * W x := by
  intro C P T G hCount hLarge hVExists U hU hUCard hUSmall D
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCoreP
  have hDP : D ⊆ P := Finset.union_subset hCoreP
    (fun _ hp => (Finset.mem_sdiff.mp (hU hp)).1)
  have hDisjoint : Disjoint C U :=
    Finset.disjoint_left.mpr fun _ hc hu => (Finset.mem_sdiff.mp (hU hu)).2 hc
  have hDCard : D.card = C.card + 9 := by
    change (C ∪ U).card = C.card + 9
    rw [Finset.card_union_of_disjoint hDisjoint, hUCard]
  obtain ⟨V, hV, hVCard, hVShort⟩ := hVExists
  have hNotSubset : ¬ V ⊆ U := fun hSub => by
    have hLe := Finset.card_le_card hSub
    omega
  obtain ⟨z, hzV, hzNotU⟩ := Finset.not_subset.mp hNotSubset
  obtain ⟨hzP, hzNotC⟩ := Finset.mem_sdiff.mp (hV hzV)
  have hzTail : z ∈ P \ D :=
    Finset.mem_sdiff.mpr ⟨hzP, fun hzD => (Finset.mem_union.mp hzD).elim hzNotC hzNotU⟩
  let hNonempty : (P \ D).Nonempty := ⟨z, hzTail⟩
  let x := (P \ D).min' hNonempty
  have hx : x ∈ P \ D := Finset.min'_mem _ _
  have hxMin (p : ℕ) (hp : p ∈ P \ D) : x ≤ p := Finset.min'_le _ _ hp
  have hxShort : x < 52 * 10 ^ 28 := (hxMin z hzTail).trans_lt (hVShort z hzV)
  have hxSmall : x ≤ B₀ := hxShort.le.trans hB
  obtain ⟨hxP, hxNotD⟩ := Finset.mem_sdiff.mp hx
  have hDxP : insert x D ⊆ P := Finset.insert_subset hxP hDP
  have hDxCard : (insert x D).card = C.card + 10 := by
    rw [Finset.card_insert_of_notMem hxNotD, hDCard]
  have hTailCard : (P \ insert x D).card ≤ k := by
    have hAll := Finset.card_sdiff_add_card_eq_card hCoreP
    change T.card + C.card = P.card at hAll
    have hRest := Finset.card_sdiff_add_card_eq_card hDxP
    omega
  have hGTail : G ⊆ P \ insert x D := by
    intro p hp
    obtain ⟨hpT, hpBig⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hpNotC⟩ := Finset.mem_sdiff.mp hpT
    refine Finset.mem_sdiff.mpr ⟨hpP, fun hpInsert => ?_⟩
    rcases Finset.mem_insert.mp hpInsert with rfl | hpD
    · exact hxSmall.not_gt hpBig
    · exact (Finset.mem_union.mp hpD).elim hpNotC (fun hpU => (hUSmall p hpU).not_gt hpBig)
  have hTail : P \ insert x D = G :=
    (Finset.eq_of_subset_of_card_le hGTail (hTailCard.trans hLarge.ge)).symm
  have hRaw := core_prod_lt_two hP hBalance hDxP
  rw [Finset.prod_insert hxNotD, mul_comm (W x)] at hRaw
  have hTailWeight : (∏ p ∈ G, W p) ≤ W B₁ ^ 8 := by
    apply le_trans _ hWeight
    rw [← hLarge]
    exact weight_product_le_of_floor ((by decide : 0 < 52 * 10 ^ 28).trans_le hB)
      (fun _ hp => (Finset.mem_filter.mp hp).2.le)
  obtain ⟨hm, he⟩ := seed_exponents_ge hP hBalance hm4 he4 hb hCoreP
  have hSeed : seedRatio (padicValNat 2 n) (n.factorization 11) ≤ W (10 ^ 60) :=
    (seedRatio_le hm he).trans (by decide +kernel)
  have hPos (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hAbundance := abundance_eq_of_balance hP hBalance
  rw [← Finset.prod_sdiff hDxP, hTail, Finset.prod_insert hxNotD] at hAbundance
  refine ⟨x, hx, hxMin, hxShort, hTail, hRaw, ?_⟩
  have hBoth := mul_le_mul hSeed hTailWeight (Finset.prod_nonneg fun p _ => hPos p) (hPos _)
  calc
    2 = (seedRatio (padicValNat 2 n) (n.factorization 11) * (∏ p ∈ G, W p)) *
        ((∏ p ∈ D, W p) * W x) := by
      rw [← hAbundance]
      ring
    _ ≤ (W (10 ^ 60) * W B₁ ^ 8) * ((∏ p ∈ D, W p) * W x) :=
      mul_le_mul_of_nonneg_right hBoth (mul_nonneg (Finset.prod_nonneg fun p _ => hPos p) (hPos x))
    _ = _ := (mul_assoc _ _ _).symm

/-- Eight large exteriors determine the tail after the least prime beyond
nine small exteriors. Their weights give a fixed bound for the balance. -/
theorem core45_far_tenth_weight_window_at_cut {n b B : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (hB : 52 * 10 ^ 28 ≤ B) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ C
    let G := T.filter (fun p => B < p)
    T.card ≤ 18 → G.card = 8 → ∀ U ⊆ T, U.card = 9 → (∀ p ∈ U, p ≤ B) →
      let D := C ∪ U
      ∃ x ∈ P \ D, (∀ p ∈ P \ D, x ≤ p) ∧ x < 52 * 10 ^ 28 ∧
        P \ insert x D = G ∧ (∏ p ∈ D, W p) * W x < 2 ∧
        2 ≤ (W (10 ^ 60) * W B ^ 8) * (∏ p ∈ D, W p) * W x := by
  intro C P T G hCount hEight
  have hSeven := core45_at_least_seven_large_at_eighteen h hS hm4 he4 hb hCore hCount
  obtain ⟨_, V, hV, hVCard, hVShort, _⟩ :=
    core45_far_ten_small_of_seven_large h hS hm4 he4 hb hCore hAbsent hCount hSeven
  exact core45_far_tenth_weight_window_of_cutoffs (B₀ := B) (B₁ := B) (k := 8)
    h hS hm4 he4 hb hCore hB le_rfl hCount hEight ⟨V, hV, hVCard, hVShort⟩

/-- The tenth-prime window at the original large-prime threshold. -/
theorem core45_far_tenth_weight_window_at_eight {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card = 8 → ∀ U ⊆ T, U.card = 9 → (∀ p ∈ U, p ≤ 10 ^ 45) →
      let D := C ∪ U
      ∃ x ∈ P \ D, (∀ p ∈ P \ D, x ≤ p) ∧ x < 52 * 10 ^ 28 ∧
        P \ insert x D = G ∧ (∏ p ∈ D, W p) * W x < 2 ∧
        2 ≤ (W (10 ^ 60) * W (10 ^ 45) ^ 8) * (∏ p ∈ D, W p) * W x :=
  core45_far_tenth_weight_window_at_cut h hS hm4 he4 hb hCore hAbsent (by decide)

#print axioms core45_far_tenth_weight_window_of_cutoffs
#print axioms core45_far_tenth_weight_window_at_cut
#print axioms core45_far_tenth_weight_window_at_eight

end OMA.Erdos1052Z11FarTenthWeightWindow
