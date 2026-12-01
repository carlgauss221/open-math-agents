import Erdos1052Z11FarThreeNonseedHighShapeData
import Erdos1052Z11FarShortCappedPowers

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapeTraversal

open OMA.Erdos1052Z11FarThreeNonseedHighShapeCheck (highElevenMultiplierCheck)
open OMA.Erdos1052Z11FarShortCappedPowers (earlierValues)

/-- Multipliers of the last small prime are bounded once a prime
predecessor has been checked. -/
def nestedFreeShapeCheck (free : List ℕ) (z : ℕ) : Bool :=
  if 58922351164924629223 ≤ z ∧ z % 3 = 1 ∧ z.gcd 5431526412865007455 = 1 then
    free.all fun f =>
      if 2 * (z * f) ≤ 10 ^ 34 + 1 then highElevenMultiplierCheck 13 (z * f) else true
  else true

def baseAndNestedShapeCheck (free : List ℕ) (M : ℕ) : Bool :=
  if 2 * M ≤ 10 ^ 34 + 1 then
    highElevenMultiplierCheck 32 M && (earlierValues M).all (nestedFreeShapeCheck free)
  else true

def coreChecksWithFree (free bases : List ℕ) : Bool :=
  bases.all (baseAndNestedShapeCheck free)

def catalogChecksWithFree (free catalog : List ℕ) : Bool :=
  catalog.all fun d => free.all fun f => baseAndNestedShapeCheck free (d * f)

theorem core_checks_with_free_append {free xs ys : List ℕ}
    (hX : coreChecksWithFree free xs = true) (hY : coreChecksWithFree free ys = true) :
    coreChecksWithFree free (xs ++ ys) = true := by
  unfold coreChecksWithFree at *
  rw [List.all_append, hX, hY]
  rfl

theorem catalog_checks_with_free_append {free xs ys : List ℕ}
    (hX : catalogChecksWithFree free xs = true) (hY : catalogChecksWithFree free ys = true) :
    catalogChecksWithFree free (xs ++ ys) = true := by
  unfold catalogChecksWithFree at *
  rw [List.all_append, hX, hY]
  rfl

end OMA.Erdos1052Z11FarThreeNonseedHighShapeTraversal
