import Erdos1052Z11ElevenHalfIndicesThrough20358Data
import Erdos1052Z11NearSmallBinaryCoreOrderChecks

namespace OMA.Erdos1052Z11ElevenSeedShapesThrough10179

open OMA.Erdos1052Z11ElevenHalfIndicesThrough20358 (elevenHalvesThrough20358)

set_option maxRecDepth 44000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 25000

/-- Products of the normalized eleven seeds in an exponent window. -/
def elevenSeedProductThrough (exponentBound : ℕ) : ℕ :=
  ((elevenHalvesThrough20358.filter fun t => decide (2 * t ≤ exponentBound)).map
    fun t => (1 + 11 ^ (2 * t)) / 122).prod

/-- The bounded successor shapes for an admissible support coefficient. -/
def elevenSupportShapes (cap M : ℕ) : List ℕ :=
  (List.range (cap + 1)).filterMap fun j =>
    let x := 2 * 11 ^ j * M - 1
    if 58922351164924629223 ≤ x ∧ x < 10 ^ 45 then some x else none

def elevenSupportShapeProduct (cap : ℕ) (coefficients : List ℕ) : ℕ :=
  (coefficients.map fun M => (elevenSupportShapes cap M).prod).prod

private theorem dvd_nat_list_prod_of_mem {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ∣ xs.prod := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hx with hEq | hTail
    · subst y
      exact dvd_mul_right x ys.prod
    · exact (ih hTail).trans (dvd_mul_left ys.prod y)

theorem normalized_eleven_seed_dvd_product {exponentBound t : ℕ}
    (ht : t ∈ elevenHalvesThrough20358) (heBound : 2 * t ≤ exponentBound) :
    (1 + 11 ^ (2 * t)) / 122 ∣ elevenSeedProductThrough exponentBound := by
  apply dvd_nat_list_prod_of_mem
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨ht, decide_eq_true_eq.mpr heBound⟩

theorem defined_support_shape_mem {cap M j x : ℕ}
    (hj : j ≤ cap) (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxEq : x = 2 * 11 ^ j * M - 1) :
    x ∈ elevenSupportShapes cap M := by
  apply List.mem_filterMap.mpr
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  have hRange : 58922351164924629223 ≤ x ∧ x < 10 ^ 45 := ⟨hxLo, hxHi⟩
  simp only [← hxEq, if_pos hRange]

theorem seed_shape_dvd_support_product {coefficients : List ℕ} {cap j M x : ℕ}
    (hM : M ∈ coefficients) (hj : j ≤ cap)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxEq : x = 2 * 11 ^ j * M - 1) :
    x ∣ elevenSupportShapeProduct cap coefficients := by
  have hShape := dvd_nat_list_prod_of_mem (defined_support_shape_mem hj hxLo hxHi hxEq)
  exact hShape.trans (dvd_nat_list_prod_of_mem (List.mem_map.mpr ⟨M, hM, rfl⟩))

theorem not_dvd_seed_product_of_coprime {shapes seeds x : ℕ}
    (hCoprime : shapes.Coprime seeds) (hxDiv : x ∣ shapes) (hx : 1 < x) :
    ¬ x ∣ seeds := by
  intro hDiv
  have hxDvdGcd := Nat.dvd_gcd hxDiv hDiv
  change Nat.gcd shapes seeds = 1 at hCoprime
  rw [hCoprime] at hxDvdGcd
  exact (Nat.not_le_of_lt hx) (Nat.le_of_dvd (by decide : (0 : ℕ) < 1) hxDvdGcd)

/-- A common coprimality certificate rules out every shape and seed in its batches. -/
theorem eleven_seed_shape_excluded_by_coprime_product {coefficients : List ℕ}
    {exponentBound cap t j M x : ℕ}
    (hCoprime : (elevenSupportShapeProduct cap coefficients).Coprime
      (elevenSeedProductThrough exponentBound))
    (ht : t ∈ elevenHalvesThrough20358) (heBound : 2 * t ≤ exponentBound)
    (hM : M ∈ coefficients) (hj : j ≤ cap)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxEq : x = 2 * 11 ^ j * M - 1) :
    ¬ x ∣ (1 + 11 ^ (2 * t)) / 122 := by
  intro hDiv
  exact not_dvd_seed_product_of_coprime hCoprime
    (seed_shape_dvd_support_product hM hj hxLo hxHi hxEq) (by omega)
    (hDiv.trans (normalized_eleven_seed_dvd_product ht heBound))

theorem support_shape_product_append {cap : ℕ} (left right : List ℕ) :
    elevenSupportShapeProduct cap (left ++ right) =
      elevenSupportShapeProduct cap left * elevenSupportShapeProduct cap right := by
  simp only [elevenSupportShapeProduct, List.map_append, List.prod_append]

theorem support_shape_product_flatmap {cap : ℕ} (parents : List ℕ) (expand : ℕ → List ℕ) :
    elevenSupportShapeProduct cap (parents.flatMap expand) =
      (parents.map fun d => elevenSupportShapeProduct cap (expand d)).prod := by
  induction parents with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons, support_shape_product_append, List.map_cons, List.prod_cons, ih]

#print axioms not_dvd_seed_product_of_coprime
#print axioms eleven_seed_shape_excluded_by_coprime_product

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
