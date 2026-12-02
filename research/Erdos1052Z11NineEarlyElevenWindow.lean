import Erdos1052Z11NineSharedElevenParentClose
import Erdos1052Z11NineEarlyOppositePairElevenData
import Erdos1052Z11NineThreeElevenSuccessorsLarge
import Erdos1052Z11NineEarlyIdleGap2784
import Erdos1052Z11NineEarlyIdleSmall
import Erdos1052Z11NineEarlyIdleElevenBounds
import Erdos1052Z11NineEarlyElevenShortCatalog

namespace OMA.Erdos1052Z11NineEarlyElevenWindow

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineSharedElevenParentClose (core45_nine_four_two_three_two_binary_parents)
open OMA.Erdos1052Z11NineEarlyOppositePairElevenData (core45_nine_early_opposite_pair_eleven_data)
open OMA.Erdos1052Z11NineThreeElevenSuccessorsLarge (nine_three_eleven_successors_large_1401_impossible)
open OMA.Erdos1052Z11NineEarlyIdleGap2784 (nine_early_idle_gap_2784)
open OMA.Erdos1052Z11NineEarlyIdleSmall (nine_early_idle_small_weights)
open OMA.Erdos1052Z11NineEarlyIdleElevenBounds (nine_early_idle_eleven_bounds)
open OMA.Erdos1052Z11NineEarlyElevenShortCatalog (core45_nine_early_eleven_short_catalog)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

/-- Bounds from the three eleven-side successor equations at the two early
binary exponents. -/
theorem nine_early_eleven_equation_bounds {e y z r j k ell w A D F : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hr : 0 < r)
    (hCap : A * D * F ≤ 2 ^ 1344) (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hJ : j + k + ell ≤ e) (hj : j = padicValNat 11 (y + 1))
    (hwLo : 1472 ≤ w) (hwHi : w ≤ 4933)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hY : y + 1 = 2 * 11 ^ j * A * r) (hZ : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ ell * F) :
    z + 1 ≤ 2 ^ 1401 ∧ w ≤ 2783 ∧ e ≤ 2262 := by
  have hrBig : (2 : ℕ) ^ 1401 ≤ r + 1 := calc
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ r + 1 := by
      rw [hR]
      exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ ell)).trans
        (Nat.le_mul_of_pos_right _ hF)
  have hyBig : (2 : ℕ) ^ 1401 ≤ y + 1 := calc
    _ ≤ r + 1 := hrBig
    _ ≤ 2 * r := by
      rw [two_mul]
      exact Nat.add_le_add_left (Nat.succ_le_of_lt hr) r
    _ = (2 * 1) * r := by simp
    _ ≤ (2 * (11 ^ j * A)) * r := Nat.mul_le_mul_right r
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (by positivity)))
    _ = y + 1 := by rw [hY]; ac_rfl
  have hzSmall : z + 1 ≤ (2 : ℕ) ^ 1401 := by
    by_contra! hzLarge
    have hSuccProd : (y + 1) * (z + 1) * (r + 1) =
        r * (4 * 2 ^ w * 11 ^ (j + k + ell) * (A * D * F)) := by
      rw [hY, hZ, hR]
      simp only [pow_add]
      ring
    exact nine_three_eleven_successors_large_1401_impossible hyBig hzLarge.le hrBig hSuccProd
      hwLo hwHi hJ hCap hRaw
  obtain ⟨hw, hEll, hSmallK, hBigK⟩ := nine_early_idle_small_weights hA hD hF hCap hJ hj
    hRaw hY hZ hR hzSmall (nine_early_idle_gap_2784 heHi he4)
  exact ⟨hzSmall, hw, nine_early_idle_eleven_bounds hD hCap hJ hw hEll hSmallK hBigK
    hRaw hY hZ hR hzSmall⟩

/-- The nine-large profile leaves two binary exponents and ten eleven exponents,
with quantitative bounds on the idle eleven factor and the eleven-side child. -/
theorem core45_nine_early_eleven_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 9 →
      (m = 5314 ∨ m = 5318) ∧
      e ∈ ([898, 914, 1138, 1214, 1294, 1574, 1646, 1658, 1906, 1954] : List ℕ) ∧
      ∃ y z r : ℕ, E = {y,z} ∧ y ≠ z ∧ r ∈ G ∧
        122 * (y * z) = 1 + 11 ^ e ∧ r ∣ y + 1 ∧ z + 1 ≤ 2 ^ 1401 ∧
        1472 ≤ padicValNat 2 (r + 1) ∧ padicValNat 2 (r + 1) ≤ 2783 := by
  intro P T G m e E hCount hNine
  obtain ⟨hm, x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst,
    hax, haB, _, hEdges⟩ :=
    core45_nine_four_two_three_two_binary_parents h hS hm4 he4 hb hCore hCount hNine
  obtain ⟨hwLo, hwHi, hJ, heHi, hr, hRaw, A, D, F, hA, hD, hF, hCap, hY, hZ, hR⟩ :=
    core45_nine_early_opposite_pair_eleven_data h hS hm4 he4 hb hCore hCount hNine hFourB
      hm hxB haB hax hESet hyz hNSet hrs hrt hst hEdges
  have hrG : r ∈ G := by
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    change N = {r,s,t} at hNSet
    have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_filter.mp hrN).1
  have hrDvd : r ∣ y + 1 := by rw [hY]; exact dvd_mul_left _ _
  obtain ⟨hz, hw, he⟩ := nine_early_eleven_equation_bounds hA hD hF hr hCap heHi he4
    hJ rfl hwLo hwHi hRaw hY hZ hR
  have hCatalog := core45_nine_early_eleven_short_catalog h hS hm4 he4 hb hCore
    hCount hNine he hRaw hrDvd hwLo
  exact ⟨hm, hCatalog, y, z, r, hESet, hyz, hrG, hRaw, hrDvd, hz, hwLo, hw⟩

#print axioms nine_early_eleven_equation_bounds
#print axioms core45_nine_early_eleven_window

end OMA.Erdos1052Z11NineEarlyElevenWindow
