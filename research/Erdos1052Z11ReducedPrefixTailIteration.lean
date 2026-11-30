import Erdos1052Z11LargeTailAbundanceGap
import Erdos1052Z11Core45ReducedDenominator
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ReducedPrefixTailIteration

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_at_seven_reduced)
open private W from Erdos1052Z11Without240283
open private den_weight_product_dvd from Erdos1052Z11Core45ReducedDenominator

/-- Repeatedly moving a small unmarked prime into the prefix exhausts the
unmarked tail before reaching any marked prime or seed power. -/
theorem no_abundance_balance_with_marked_tail {P D H : Finset ℕ} {m e a k : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P) (hH : H ⊆ P \ D)
    (hTail : (P \ D).card ≤ 7) (hUnmarked : ((P \ D) \ H).card ≤ k) (ha : 4 ≤ a)
    (hDen : (∏ p ∈ D, W p).den ≤ 10 ^ (a - 4))
    (hHuge : ∀ p ∈ H, 10 ^ (a * 2 ^ k) ≤ p)
    (hm : 10 ^ (a * 2 ^ k) ≤ 2 ^ m) (he : 10 ^ (a * 2 ^ k) ≤ 11 ^ e)
    (hBal : seedRatio m e * ∏ p ∈ P, W p = 2) : False := by
  have find_small {D : Finset ℕ} {a k : ℕ}
      (hD : D ⊆ P) (hTail : (P \ D).card ≤ 7) (ha : 4 ≤ a)
      (hDen : (∏ p ∈ D, W p).den ≤ 10 ^ (a - 4))
      (hHuge : ∀ p ∈ H, 10 ^ (a * 2 ^ k) ≤ p)
      (hm : 10 ^ (a * 2 ^ k) ≤ 2 ^ m) (he : 10 ^ (a * 2 ^ k) ≤ 11 ^ e) :
      ∃ p ∈ (P \ D) \ H, p < 10 ^ a := by
    by_contra! hLow
    have hFloorLe : (10 : ℕ) ^ a ≤ 10 ^ (a * 2 ^ k) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right a (Nat.pow_pos (by decide)))
    have hFloor (p : ℕ) (hp : p ∈ P \ D) : 10 ^ a ≤ p := by
      by_cases hpH : p ∈ H
      · exact hFloorLe.trans (hHuge p hpH)
      · exact hLow p (Finset.mem_sdiff.mpr ⟨hp, hpH⟩)
    have hScale : 1022 * (10 : ℕ) ^ (a - 4) < 10 ^ a := calc
      _ < 10 ^ 4 * 10 ^ (a - 4) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      _ = 10 ^ a := by rw [← pow_add, show 4 + (a - 4) = a by omega]
    exact no_abundance_balance_of_large_tail_at_seven_reduced
      hP hD hDen hTail hFloor (hFloorLe.trans hm) (hFloorLe.trans he) hScale hBal
  induction k generalizing a D with
  | zero =>
    obtain ⟨p, hp, _⟩ := find_small hD hTail ha hDen hHuge hm he
    have hNonempty := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  | succ k ih =>
    obtain ⟨p, hp, hpSmall⟩ := find_small hD hTail ha hDen hHuge hm he
    obtain ⟨hpTail, hpH⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP, hpD⟩ := Finset.mem_sdiff.mp hpTail
    have hTailSet : P \ insert p D = (P \ D).erase p := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    have hD' : insert p D ⊆ P := Finset.insert_subset hpP hD
    have hH' : H ⊆ P \ insert p D := by
      rw [hTailSet]
      intro q hq
      exact Finset.mem_erase.mpr ⟨fun hqp => hpH (hqp ▸ hq), hH hq⟩
    have hTail' : (P \ insert p D).card ≤ 7 := by
      rw [hTailSet]
      exact (Finset.card_le_card (Finset.erase_subset _ _)).trans hTail
    have hUnmarked' : ((P \ insert p D) \ H).card ≤ k := by
      have hErase : (P \ insert p D) \ H = ((P \ D) \ H).erase p := by
        rw [hTailSet]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [hErase]
      have hSize := Finset.card_erase_add_one hp
      omega
    have hpPos : 0 < p := hP p hpP
    have hWeightDiv : (W p).den ∣ p := by
      simpa only [Finset.prod_singleton] using den_weight_product_dvd (U := {p})
        (fun q hq => (Finset.mem_singleton.mp hq).symm ▸ hpPos)
    have hDen' : (∏ q ∈ insert p D, W q).den ≤ 10 ^ (2 * a - 4) := by
      rw [Finset.prod_insert hpD]
      calc
        _ ≤ (W p).den * (∏ q ∈ D, W q).den :=
          Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.mul_den_dvd _ _)
        _ ≤ 10 ^ a * 10 ^ (a - 4) :=
          Nat.mul_le_mul ((Nat.le_of_dvd hpPos hWeightDiv).trans hpSmall.le) hDen
        _ = _ := by rw [← pow_add, show a + (a - 4) = 2 * a - 4 by omega]
    have hExp : a * 2 ^ (k + 1) = (2 * a) * 2 ^ k := by
      rw [pow_succ]
      ac_rfl
    rw [hExp] at hHuge hm he
    exact ih hD' hH' hTail' hUnmarked' (by omega) hDen' hHuge hm he

#print axioms no_abundance_balance_with_marked_tail

end OMA.Erdos1052Z11ReducedPrefixTailIteration
