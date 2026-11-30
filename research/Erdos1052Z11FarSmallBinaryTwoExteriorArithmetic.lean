import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11FarSmallBinaryCoreOrderArithmetic

namespace OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList far_nine_prime_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarSmallBinaryCoreOrderArithmetic
  (smallCoreListCheck small_core_list_check_append)

private theorem mem_take_while_of_sorted {xs : List ℕ} {p : ℕ → Prop} [DecidablePred p]
    (hDown : ∀ {u v}, u ≤ v → p v → p u)
    (hSorted : xs.Pairwise (· < ·)) {x : ℕ} (hx : x ∈ xs) (hp : p x) :
    x ∈ xs.takeWhile (fun u => decide (p u)) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [List.takeWhile_cons_of_pos (p := fun u => decide (p u)) (a := x) (l := ys)
          (decide_eq_true hp)]
        exact List.mem_cons_self
      · have hy := hDown (hHead x hx).le hp
        rw [List.takeWhile_cons_of_pos (p := fun u => decide (p u)) (a := y) (l := ys)
          (decide_eq_true hy)]
        exact List.mem_cons_of_mem _ (ih hTail hx)

/-- It suffices to enumerate the smaller factor up to its square bound. -/
def twoExteriorLeftFactors : List ℕ :=
  farNinePrimeList.takeWhile (fun d => decide (2 * (d * d) ≤ 10 ^ 45))

/-- Bounded products with the factors in increasing order. -/
def twoExteriorProducts (lefts : List ℕ) : List ℕ :=
  lefts.flatMap fun d =>
    (((farNinePrimeList.takeWhile (fun f => decide (2 * (d * f) ≤ 10 ^ 45))).filter
      (fun f => decide (d < f))).map (fun f => d * f))

theorem two_exterior_product_mem {d f : ℕ}
    (hd : d ∈ farNinePrimeList) (hf : f ∈ farNinePrimeList)
    (hdf : d < f) (hBound : 2 * (d * f) ≤ 10 ^ 45) :
    d * f ∈ twoExteriorProducts twoExteriorLeftFactors := by
  have hSorted : farNinePrimeList.Pairwise (· < ·) :=
    (CoreTree.valid_spec far_nine_prime_tree_valid).2.1
  have hSquare : 2 * (d * d) ≤ 10 ^ 45 :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hdf.le)).trans hBound
  have hLeft : d ∈ twoExteriorLeftFactors :=
    mem_take_while_of_sorted
      (fun huv h => (Nat.mul_le_mul_left 2 (Nat.mul_le_mul huv huv)).trans h)
      hSorted hd hSquare
  have hRight : f ∈ farNinePrimeList.takeWhile (fun a => decide (2 * (d * a) ≤ 10 ^ 45)) :=
    mem_take_while_of_sorted
      (fun huv h => (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d huv)).trans h)
      hSorted hf hBound
  unfold twoExteriorProducts
  exact List.mem_flatMap.mpr ⟨d, hLeft, List.mem_map.mpr
    ⟨f, List.mem_filter.mpr ⟨hRight, decide_eq_true hdf⟩, rfl⟩⟩

/-- Compose separate checks of consecutive blocks of smaller factors. -/
theorem two_exterior_check_take_drop {lefts : List ℕ} {n : ℕ}
    (hFirst : smallCoreListCheck (twoExteriorProducts (lefts.take n)) = true)
    (hRest : smallCoreListCheck (twoExteriorProducts (lefts.drop n)) = true) :
    smallCoreListCheck (twoExteriorProducts lefts) = true := by
  unfold twoExteriorProducts at hFirst hRest ⊢
  have hBoth := small_core_list_check_append hFirst hRest
  rwa [← List.flatMap_append, List.take_append_drop] at hBoth

end OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks
