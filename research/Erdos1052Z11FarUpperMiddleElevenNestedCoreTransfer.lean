import Erdos1052Z11FarUpperMiddleElevenNestedKernel
import Erdos1052Z11FarShortElevenSlices
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarShortCappedPowers (earlierValues)
open OMA.Erdos1052Z11FarShortElevenSeedShapes
  (farShortSingleFreeMultipliers all_slice_append)
open OMA.Erdos1052Z11FarUpperMiddleElevenShapeCheck (upperMiddleElevenMultiplierCheck)
open private nestedFreeCheck predecessorGcd from Erdos1052Z11FarUpperMiddleElevenNestedKernel

private def secondExtraFactorCheck (z : ℕ) : Bool :=
  if 58922351164924629223 ≤ z ∧ z % 3 = 1 ∧ predecessorGcd z = 1 then
    if 2 * (z * 16240345087) ≤ 10 ^ 34 + 1 then
      upperMiddleElevenMultiplierCheck 13 (z * 16240345087)
    else true
  else true

/-- Check the additional small free factor of the second profile. -/
def nestedSecondExtraCheck (bases : List ℕ) : Bool :=
  bases.all fun M => (earlierValues M).all secondExtraFactorCheck

private theorem second_free_cases :
    ∀ f ∈ farShortSingleFreeMultipliers 57541523968855453,
      f ∈ farShortSingleFreeMultipliers 57541523965341613 ∨
        f = 16240345087 ∨ f = 57541523968855453 := by
  decide +kernel

/-- Every check from the first profile remains usable in the second profile
once its extra small free factor has been checked. -/
theorem nested_second_check_of_first {bases : List ℕ}
    (hFirst : nestedCoreCheck 57541523965341613 bases = true)
    (hExtra : nestedSecondExtraCheck bases = true) :
    nestedCoreCheck 57541523968855453 bases = true := by
  apply List.all_eq_true.mpr
  intro M hM
  have hFirstBase := List.all_eq_true.mp hFirst M hM
  have hExtraBase := List.all_eq_true.mp hExtra M hM
  apply List.all_eq_true.mpr
  intro z hz
  have hFirstZ := List.all_eq_true.mp hFirstBase z hz
  have hExtraZ := List.all_eq_true.mp hExtraBase z hz
  by_cases hAdmitted : 58922351164924629223 ≤ z ∧ z % 3 = 1 ∧ predecessorGcd z = 1
  · rw [nestedFreeCheck, if_pos hAdmitted] at hFirstZ ⊢
    apply List.all_eq_true.mpr
    intro f hf
    rcases second_free_cases f hf with hOld | hNew | hLarge
    · exact List.all_eq_true.mp hFirstZ f hOld
    · subst f
      simpa only [secondExtraFactorCheck, if_pos hAdmitted] using hExtraZ
    · subst f
      have hLarge :
          10 ^ 34 + 1 < 2 * (z * 57541523968855453) :=
        (by decide +kernel : 10 ^ 34 + 1 < 2 * (58922351164924629223 * 57541523968855453)).trans_le
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hAdmitted.1))
      simp only [if_neg (Nat.not_le_of_lt hLarge)]
  · rw [nestedFreeCheck, if_neg hAdmitted]

theorem nested_core_slice_append {b : ℕ} {xs : List ℕ} {offset n m : ℕ}
    (hFirst : nestedCoreCheck b ((xs.drop offset).take n) = true)
    (hSecond : nestedCoreCheck b ((xs.drop (offset + n)).take m) = true) :
    nestedCoreCheck b ((xs.drop offset).take (n + m)) = true :=
  @all_slice_append ℕ xs (nestedBaseCheck b) offset n m hFirst hSecond

theorem nested_second_extra_slice_append {xs : List ℕ} {offset n m : ℕ}
    (hFirst : nestedSecondExtraCheck ((xs.drop offset).take n) = true)
    (hSecond : nestedSecondExtraCheck ((xs.drop (offset + n)).take m) = true) :
    nestedSecondExtraCheck ((xs.drop offset).take (n + m)) = true :=
  @all_slice_append ℕ xs (fun M => (earlierValues M).all secondExtraFactorCheck) offset n m hFirst hSecond

/-- Expose the finite scan for one multiplier in independently checkable slices. -/
def nestedEarlierSliceCheck (b M start count : ℕ) : Bool :=
  (((earlierValues M).drop start).take count).all (nestedFreeCheck b)

theorem nested_earlier_slice_append {b M start n m : ℕ}
    (hFirst : nestedEarlierSliceCheck b M start n = true)
    (hSecond : nestedEarlierSliceCheck b M (start + n) m = true) :
    nestedEarlierSliceCheck b M start (n + m) = true :=
  @all_slice_append ℕ (earlierValues M) (nestedFreeCheck b) start n m hFirst hSecond

theorem nested_core_of_earlier_slices {b M count : ℕ} {xs : List ℕ}
    (hList : xs = [M]) (hLength : (earlierValues M).length ≤ count)
    (hCheck : nestedEarlierSliceCheck b M 0 count = true) : nestedCoreCheck b xs = true := by
  rw [nestedEarlierSliceCheck, List.drop_zero, List.take_of_length_le hLength] at hCheck
  simp only [hList, nestedCoreCheck, List.all_cons, nestedBaseCheck, hCheck, List.all_nil, Bool.and_true]

#print axioms nested_second_check_of_first
#print axioms nested_core_of_earlier_slices

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
