import Erdos1052Z11ElevenSeedShapeCoprimality
import Erdos1052Z11NearOneSeedShapeBelow2362Base
import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Erdos1052Z11NearTwoSeedShapeThrough1726
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSeedShapesThrough10179

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)
open private take_add_eq from Erdos1052Z11NearOneSeedShapeBelow2362Base
open private extraProducts from Erdos1052Z11NearTwoSeedShapeThrough1726

def nearExtraShapeCoefficients : List ℕ := extraProducts

def nearOneShapeParents (part : ℕ) : List ℕ := nearOneSeedParts[part]!

/-- Multiply by parent before joining a slice, so the kernel handles bounded products. -/
def seedShapeSliceProduct (cap : ℕ) (parents : List ℕ) (expand : ℕ → List ℕ)
    (start count : ℕ) : ℕ :=
  (((parents.drop start).take count).map fun d => elevenSupportShapeProduct cap (expand d)).prod

theorem seed_shape_slice_coprime_append {parents : List ℕ} {expand : ℕ → List ℕ}
    {seed cap start n m : ℕ}
    (hLeft : (seedShapeSliceProduct cap parents expand start n).Coprime seed)
    (hRight : (seedShapeSliceProduct cap parents expand (start + n) m).Coprime seed) :
    (seedShapeSliceProduct cap parents expand start (n + m)).Coprime seed := by
  have hBoth := hLeft.mul_left hRight
  unfold seedShapeSliceProduct at hBoth ⊢
  rwa [← List.prod_append, ← List.map_append, ← List.drop_drop, ← take_add_eq] at hBoth

theorem seed_shape_slice_coprime_full {parents : List ℕ} {expand : ℕ → List ℕ}
    {seed cap n : ℕ} (hLength : parents.length = n)
    (hCheck : (seedShapeSliceProduct cap parents expand 0 n).Coprime seed) :
    (elevenSupportShapeProduct cap (parents.flatMap expand)).Coprime seed := by
  rw [support_shape_product_flatmap]
  simpa only [seedShapeSliceProduct, List.drop_zero, ← hLength, List.take_length] using hCheck

theorem shape_coefficient_flatmap_singleton (xs : List ℕ) : xs.flatMap (fun x => [x]) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.singleton_append, ih]

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
