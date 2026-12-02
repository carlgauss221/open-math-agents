import Erdos1052Z11NineDirectElevenChildrenData
import Erdos1052Z11NineDistinctElevenSmallPrefix
import Erdos1052Z11NineDistinctElevenCongruence
import Erdos1052Z11NineTwoElevenChainClose

namespace OMA.Erdos1052Z11NineDistinctElevenChildrenClose

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineDirectElevenChildrenData (core45_nine_direct_eleven_children_data)
open OMA.Erdos1052Z11NineDistinctElevenSmallPrefix (nine_distinct_eleven_small_prefix)
open OMA.Erdos1052Z11NineDistinctElevenCongruence (nine_distinct_eleven_congruence_impossible)
open OMA.Erdos1052Z11NineElevenSideLargeFactors (nine_eleven_side_large_factors_impossible)
open OMA.Erdos1052Z11NineTwoElevenChainClose (core45_nine_four_two_three_direct_seed_edges)

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 21000000

private theorem distinct_eleven_small_leaf_impossible
    {e y z r t A D F H j k ell h alpha beta : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hH : 0 < H) (hr : 0 < r) (ht : 0 < t)
    (hCap : A * D * F * H ≤ 2 ^ 203) (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hBudget : j + k + ell + h ≤ e) (hWeight : j = padicValNat 11 (y + 1))
    (hWLo : 2743 ≤ alpha + beta) (hWHi : alpha + beta ≤ 4933)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D * t)
    (hR : r + 1 = 2 ^ alpha * 11 ^ ell * F) (hT : t + 1 = 2 ^ beta * 11 ^ h * H)
    (hSmall : t + 1 ≤ (2 : ℕ) ^ 260) : False := by
  have hBeta : beta ≤ 260 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    exact (calc
      (2 : ℕ) ^ beta ≤ 2 ^ beta * 11 ^ h * H :=
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ h)).trans
          (Nat.le_mul_of_pos_right _ hH)
      _ = t + 1 := hT.symm
      _ ≤ _ := hSmall)
  have hAlpha : 2483 ≤ alpha := by omega
  have hRDiv : (2 : ℕ) ^ 2483 ∣ r + 1 := by
    rw [hR]
    exact ((pow_dvd_pow 2 hAlpha).mul_right _).mul_right _
  have hAD : A * D ≤ (2 : ℕ) ^ 203 := calc
    _ ≤ (A * D) * (F * H) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hF hH)
    _ = A * D * F * H := by ac_rfl
    _ ≤ _ := hCap
  have hAF : A * F ≤ (2 : ℕ) ^ 203 := calc
    _ ≤ (A * F) * (D * H) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hD hH)
    _ = A * D * F * H := by ac_rfl
    _ ≤ _ := hCap
  obtain ⟨hK, _, hDvd⟩ := nine_distinct_eleven_small_prefix
    hA hD hr ht hAD heHi he4 (by omega) hWeight hRaw hy hz hRDiv hSmall
  exact nine_distinct_eleven_congruence_impossible hAlpha (by omega) hK hA hF hAF hR hDvd

private theorem distinct_eleven_children_impossible
    {e y z r t A D F H j k ell h alpha beta : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hH : 0 < H) (hr : 0 < r) (ht : 0 < t)
    (hCap : A * D * F * H ≤ 2 ^ 203) (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hBudget : j + k + ell + h ≤ e)
    (hjWeight : j = padicValNat 11 (y + 1)) (hkWeight : k = padicValNat 11 (z + 1))
    (hWLo : 2743 ≤ alpha + beta) (hWHi : alpha + beta ≤ 4933)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D * t)
    (hR : r + 1 = 2 ^ alpha * 11 ^ ell * F) (hT : t + 1 = 2 ^ beta * 11 ^ h * H) : False := by
  by_cases htSmall : t + 1 ≤ (2 : ℕ) ^ 260
  · exact distinct_eleven_small_leaf_impossible hA hD hF hH hr ht hCap heHi he4 hBudget
      hjWeight hWLo hWHi hRaw hy hz hR hT htSmall
  by_cases hrSmall : r + 1 ≤ (2 : ℕ) ^ 260
  · have hCap' : D * A * H * F ≤ (2 : ℕ) ^ 203 := by
      calc
        _ = A * D * F * H := by ac_rfl
        _ ≤ _ := hCap
    exact distinct_eleven_small_leaf_impossible hD hA hH hF ht hr hCap' heHi he4 (by omega)
      hkWeight (by omega) (by omega) (by simpa only [mul_comm z y] using hRaw)
      hz hy hT hR hrSmall
  have hyBig : (2 : ℕ) ^ 260 ≤ y + 1 := calc
    _ ≤ r := by omega
    _ ≤ y + 1 := by rw [hy]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hzBig : (2 : ℕ) ^ 260 ≤ z + 1 := calc
    _ ≤ t := by omega
    _ ≤ z + 1 := by rw [hz]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hSuccProd : (y + 1) * (z + 1) * (r + 1) * (t + 1) =
      r * t * (4 * 2 ^ (alpha + beta) * 11 ^ (j + k + ell + h) * (A * D * F * H)) := by
    rw [hy, hz, hR, hT]
    simp only [pow_add]
    ring
  exact nine_eleven_side_large_factors_impossible hyBig hzBig (by omega) (by omega) hSuccProd
    hWLo hWHi hBudget hCap hRaw

/-- The two eleven factors cannot supply distinct large terminal children
in the nine-large profile. -/
theorem core45_nine_distinct_eleven_children_impossible {n b x y z r s t : ℕ}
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
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → x ∈ B → E = {y,z} → y ≠ z →
    N = {r,s,t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = z then {t} else ∅)) → False := by
  intro P T G m e B E N C hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst hEdges
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
  have hzE : z ∈ E := hESet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨hWLo, hWHi, hBudget, heHi, hr, ht, hRaw, A, D, F, H, hA, hD, hF, hH,
      hCap, hy, hz, hR, hT⟩ := core45_nine_direct_eleven_children_data h hS hm4 he4 hb hCore
        hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst hzE hEdges
  have hyShape : y + 1 = 2 * 11 ^ j y * A * r := by
    simpa only [if_neg hyz.symm, mul_one] using hy
  have hzShape : z + 1 = 2 * 11 ^ j z * D * t := by simpa only [if_pos rfl, if_true] using hz
  change r + 1 = 2 ^ w r * 11 ^ j r * F at hR
  change t + 1 = 2 ^ w t * 11 ^ j t * H at hT
  exact distinct_eleven_children_impossible hA hD hF hH (by omega) (by omega)
    hCap heHi he4 hBudget rfl rfl hWLo hWHi hRaw hyShape hzShape hR hT

#print axioms core45_nine_distinct_eleven_children_impossible

/-- If the third seed edge is on the eleven side, both eleven-side
children have the same parent. -/
theorem core45_nine_four_two_three_shared_eleven_parent {n b : ℕ}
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
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 →
      (m = 5314 ∨ m = 5318 ∨ m = 7522) ∧
      ∃ x y z r s t a : ℕ,
        B.card = 4 ∧ x ∈ B ∧ E = {y,z} ∧ y ≠ z ∧
        N = {r,s,t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ a ≠ x ∧
        a ∈ G ∧ t + 1 ≤ a ∧ (a ∈ B ∨ a = y) ∧
        ∀ p ∈ G, C p =
          (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
            (if p = a then {t} else ∅) := by
  intro P T G m e B E N C hCount hNine
  obtain ⟨hmCases, x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst,
      hax, haG, htBefore, hKind, hEdges⟩ :=
    core45_nine_four_two_three_direct_seed_edges h hS hm4 he4 hb hCore hCount hNine
  change E = {y,z} at hESet
  have ha : a ∈ B ∨ a = y := by
    rcases hKind with haB | haE
    · exact Or.inl haB
    · change a ∈ E at haE
      rw [hESet] at haE
      rcases Finset.mem_insert.mp haE with hay | haz
      · exact Or.inr hay
      · have haz' : a = z := Finset.mem_singleton.mp haz
        subst a
        exact False.elim (core45_nine_distinct_eleven_children_impossible h hS hm4 he4 hb hCore
          hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst hEdges)
  exact ⟨hmCases, x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst,
    hax, haG, htBefore, ha, hEdges⟩

#print axioms core45_nine_four_two_three_shared_eleven_parent

end OMA.Erdos1052Z11NineDistinctElevenChildrenClose
