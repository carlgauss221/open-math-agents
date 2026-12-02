import Erdos1052Z11NineBinary7522OppositePairData
import Erdos1052Z11NineBinary7522IdleSmall
import Erdos1052Z11NineThreeElevenSuccessorsLarge
import Erdos1052Z11NineDistinctElevenChildrenClose

namespace OMA.Erdos1052Z11NineBinary7522Close

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineBinary7522OppositePairData (core45_nine_binary_7522_eleven_data)
open OMA.Erdos1052Z11NineBinary7522IdleSmall (nine_binary_7522_idle_small_impossible)
open OMA.Erdos1052Z11NineThreeElevenSuccessorsLarge (nine_three_eleven_successors_large_impossible)
open OMA.Erdos1052Z11NineNonbinaryEarlyBudget (core45_nine_eleven_side_small_cofactors)
open OMA.Erdos1052Z11NineDistinctElevenChildrenClose (core45_nine_four_two_three_shared_eleven_parent)

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 21000000
set_option exponentiation.threshold 8000

private theorem eleven_successors_impossible_for_7522
    {e y z r j k ell w A D F : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 2 ^ 1180) (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hBudget : j + k + ell ≤ e) (hj : j = padicValNat 11 (y + 1))
    (hWLo : 2576 ≤ w) (hWHi : w ≤ 7137)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ ell * F) : False := by
  by_cases hzSmall : z + 1 ≤ (2 : ℕ) ^ 1237
  · have hAD : A * D ≤ (2 : ℕ) ^ 1180 :=
      (Nat.le_mul_of_pos_right _ hF).trans hCap
    have hRDiv : (2 : ℕ) ^ 2576 ∣ r + 1 := by
      rw [hR]
      exact ((pow_dvd_pow 2 hWLo).mul_right _).mul_right _
    exact nine_binary_7522_idle_small_impossible hA hD hAD heHi he4 (by omega) hj
      hRaw hy hz hRDiv hzSmall
  have hrBig : (2 : ℕ) ^ 1237 ≤ r + 1 := calc
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ r + 1 := by
      rw [hR]
      exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ ell)).trans
        (Nat.le_mul_of_pos_right _ hF)
  have hyBig : (2 : ℕ) ^ 1237 ≤ y + 1 := calc
    _ ≤ r + 1 := hrBig
    _ ≤ 2 * r := by omega
    _ = (2 * 1) * r := by simp
    _ ≤ (2 * (11 ^ j * A)) * r := Nat.mul_le_mul_right r
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (by positivity)))
    _ = y + 1 := by rw [hy]; ac_rfl
  have hSuccProd : (y + 1) * (z + 1) * (r + 1) =
      r * (4 * 2 ^ w * 11 ^ (j + k + ell) * (A * D * F)) := by
    rw [hy, hz, hR]
    simp only [pow_add]
    ring
  exact nine_three_eleven_successors_large_impossible hyBig (by omega) hrBig hSuccProd
    hWLo hWHi hBudget hCap hRaw

/-- The two opposite binary pairs at exponent 7522 cannot meet the
eleven-side successor equations. -/
theorem core45_nine_binary_7522_opposite_pairs_impossible {n b x y z r s t a : ℕ}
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
    T.card ≤ 20 → G.card = 9 → B.card = 4 → m = 7522 → x ∈ B → a ∈ B → a ≠ x →
    E = {y,z} → y ≠ z → N = {r,s,t} → r ≠ s → r ≠ t → s ≠ t →
    (∀ p ∈ G, C p = (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
      (if p = a then {t} else ∅)) → False := by
  intro P T G m e B E N C hCount hNine hFourB hm7522 hxB haB hax hESet hyz hNSet hrs hrt hst hEdges
  obtain ⟨hwLo, hwHi, hJLe, heHi, _, hRaw, A, D, F, hA, hD, hF, hCap, hY, hZ, hR⟩ :=
    core45_nine_binary_7522_eleven_data h hS hm4 he4 hb hCore hCount hNine hFourB hm7522
      hxB haB hax hESet hyz hNSet hrs hrt hst hEdges
  exact eleven_successors_impossible_for_7522 hA hD hF hCap heHi he4 hJLe rfl
    hwLo hwHi hRaw hY hZ hR

#print axioms core45_nine_binary_7522_opposite_pairs_impossible

/-- Exactly two binary exponents remain in the nine-large profile. -/
theorem core45_nine_binary_exponent_two_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    T.card ≤ 20 → G.card = 9 → m = 5314 ∨ m = 5318 := by
  intro P T G m hCount hNine
  obtain ⟨hmCases, x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst,
      hax, _, _, hKind, hEdges⟩ :=
    core45_nine_four_two_three_shared_eleven_parent h hS hm4 he4 hb hCore hCount hNine
  change m = 5314 ∨ m = 5318 ∨ m = 7522 at hmCases
  rcases hmCases with hm | hm | hm
  · exact Or.inl hm
  · exact Or.inr hm
  rcases hKind with haB | haY
  · exact False.elim (core45_nine_binary_7522_opposite_pairs_impossible h hS hm4 he4 hb hCore
      hCount hNine hFourB hm hxB haB hax hESet hyz hNSet hrs hrt hst hEdges)
  · subst a
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    change E = {y,z} at hESet
    have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
    exact (core45_nine_eleven_side_small_cofactors h hS hm4 he4 hb hCore
      hCount hNine hFourB hxB hESet hyz hNSet hrs hrt hst (Or.inl hyE) hEdges).1

#print axioms core45_nine_binary_exponent_two_cases_at_twenty

end OMA.Erdos1052Z11NineBinary7522Close
