import Erdos1052Z11NineDirectElevenChildrenData
import Erdos1052Z11NineSharedElevenBounds
import Erdos1052Z11NineSharedElevenLarge
import Erdos1052Z11NineSharedElevenSmallIdle
import Erdos1052Z11NineSharedElevenSmallLeaf
import Erdos1052Z11NineBinary7522Close

namespace OMA.Erdos1052Z11NineSharedElevenParentClose

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineDirectElevenChildrenData (core45_nine_direct_eleven_children_data)
open OMA.Erdos1052Z11NineSharedElevenBounds (nine_shared_eleven_bounds)
open OMA.Erdos1052Z11NineSharedElevenLarge (nine_shared_eleven_large_impossible)
open OMA.Erdos1052Z11NineSharedElevenSmallIdle (nine_shared_eleven_small_idle)
open OMA.Erdos1052Z11NineSharedElevenSmallLeaf (nine_shared_eleven_small_leaf_impossible)
open OMA.Erdos1052Z11NineDistinctElevenChildrenClose (core45_nine_four_two_three_shared_eleven_parent)
open OMA.Erdos1052Z11NineBinary7522Close (core45_nine_binary_exponent_two_cases_at_twenty)

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 21000000
set_option exponentiation.threshold 8000

private theorem shared_eleven_equations_impossible
    {y z r t e j k ell h alpha beta A D F H : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hH : 0 < H)
    (hrLarge : 10 ^ 45 < r) (htLarge : 10 ^ 45 < t)
    (hCap : A * D * F * H ≤ 2 ^ 203) (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hBudget : j + k + ell + h ≤ e) (hjWeight : j = padicValNat 11 (y + 1))
    (hWLo : 2743 ≤ alpha + beta) (hWHi : alpha + beta ≤ 4933)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r * t) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ alpha * 11 ^ ell * F) (hT : t + 1 = 2 ^ beta * 11 ^ h * H) : False := by
  have hr : 0 < r := (by decide : (0 : ℕ) < 10 ^ 45).trans hrLarge
  have ht : 0 < t := (by decide : (0 : ℕ) < 10 ^ 45).trans htLarge
  obtain ⟨heLo, _, hkBound, hJKBound, hLow, hHigh, hIdleE⟩ :=
    nine_shared_eleven_bounds hA hD hF hH hr ht hCap he4 hBudget hjWeight hWLo hWHi
      hRaw hy hz hR hT
  by_cases hzSmall : z + 1 ≤ (2 : ℕ) ^ 226
  · exact nine_shared_eleven_small_idle hA hD hF hH hr ht hCap heLo (hIdleE hzSmall)
      he4 hBudget hWLo hWHi hLow hHigh hRaw hy hz hR hT hzSmall
  by_cases htSmall : t + 1 ≤ (2 : ℕ) ^ 226
  · exact nine_shared_eleven_small_leaf_impossible hA hD hF hH hCap heHi he4
      hJKBound hkBound hWLo hRaw hy hz hR hT htSmall
  by_cases hrSmall : r + 1 ≤ (2 : ℕ) ^ 226
  · have hCap' : A * D * H * F ≤ (2 : ℕ) ^ 203 :=
      (show A * D * H * F = A * D * F * H by ac_rfl).le.trans hCap
    have hyForm : y + 1 = 2 * 11 ^ j * A * t * r := by rw [hy]; ac_rfl
    exact nine_shared_eleven_small_leaf_impossible hA hD hH hF hCap' heHi he4
      hJKBound hkBound (by omega) hRaw hyForm hz hT hR hrSmall
  have hyBig : (2 : ℕ) ^ 226 ≤ y + 1 := calc
    _ ≤ 10 ^ 45 * 10 ^ 45 := by decide
    _ ≤ r * t := Nat.mul_le_mul hrLarge.le htLarge.le
    _ ≤ (2 * 11 ^ j * A) * (r * t) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    _ = _ := by rw [hy]; ring
  have hSuccProd : (y + 1) * (z + 1) * (r + 1) * (t + 1) =
      r * t * (4 * 2 ^ (alpha + beta) * 11 ^ (j + k + ell + h) * (A * D * F * H)) := by
    rw [hy, hz, hR, hT]
    simp only [pow_add]
    ring
  exact nine_shared_eleven_large_impossible hyBig (by omega) (by omega) (by omega) hSuccProd
    hWLo hWHi hBudget (by positivity) hCap hRaw

/-- A single eleven factor cannot supply both large eleven-side children. -/
theorem core45_nine_shared_eleven_children_impossible {n b x y z r s t : ℕ}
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
      (if p = y then {t} else ∅)) → False := by
  intro P T G m e B E N C hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst hEdges
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  obtain ⟨hWLo, hWHi, hBudget, heHi, hrLarge, htLarge, hRaw, A, D, F, H, hA, hD, hF, hH,
      hCap, hy, hz, hR, hT⟩ := core45_nine_direct_eleven_children_data h hS hm4 he4 hb hCore
        hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst hyE hEdges
  have hyForm : y + 1 = 2 * 11 ^ j y * A * r * t := by
    simpa only [if_pos rfl, if_true] using hy
  have hzForm : z + 1 = 2 * 11 ^ j z * D := by
    simpa only [if_neg hyz, mul_one] using hz
  change r + 1 = 2 ^ w r * 11 ^ j r * F at hR
  change t + 1 = 2 ^ w t * 11 ^ j t * H at hT
  exact shared_eleven_equations_impossible hA hD hF hH hrLarge htLarge hCap heHi he4
    hBudget rfl hWLo hWHi hRaw hyForm hzForm hR hT

#print axioms core45_nine_shared_eleven_children_impossible

/-- In the nine-large profile the large children have two distinct binary
parents and one eleven parent, with the two binary exponents specified. -/
theorem core45_nine_four_two_three_two_binary_parents {n b : ℕ}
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
      (m = 5314 ∨ m = 5318) ∧
      ∃ x y z r s t a : ℕ,
        B.card = 4 ∧ x ∈ B ∧ E = {y,z} ∧ y ≠ z ∧
        N = {r,s,t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ a ≠ x ∧
        a ∈ B ∧ t + 1 ≤ a ∧
        ∀ p ∈ G, C p =
          (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
            (if p = a then {t} else ∅) := by
  intro P T G m e B E N C hCount hNine
  obtain ⟨_, x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst,
      hax, _, htBefore, hKind, hEdges⟩ :=
    core45_nine_four_two_three_shared_eleven_parent h hS hm4 he4 hb hCore hCount hNine
  have haB : a ∈ B := by
    rcases hKind with ha | ha
    · exact ha
    · subst a
      exact False.elim (core45_nine_shared_eleven_children_impossible h hS hm4 he4 hb hCore
        hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst hEdges)
  exact ⟨core45_nine_binary_exponent_two_cases_at_twenty h hS hm4 he4 hb hCore hCount hNine,
    x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst,
    hax, haB, htBefore, hEdges⟩

#print axioms core45_nine_four_two_three_two_binary_parents

end OMA.Erdos1052Z11NineSharedElevenParentClose
