import Erdos1052Z11Without240283
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CoreSupportedRoots

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts B_anti B_nonneg one_add_le_B)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private B weight_one from Erdos1052Z11Without240283

/-- Distinct roots need distinct selectable core factors in their successors. -/
theorem core_supported_prod_le {P S R : Finset ℕ} {m e L : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hL : 3 ≤ L) (hRP : R ⊆ P) (hLow : ∀ p ∈ R, L ≤ p)
    (hSupplier : ∀ p ∈ R, ∃ c ∈ S, c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ p + 1) :
    (∏ p ∈ R, B p) ≤ B L ^ S.card := by
  classical
  let f : R → S := fun p =>
    ⟨Classical.choose (hSupplier p p.2), (Classical.choose_spec (hSupplier p p.2)).1⟩
  have hChoice (p : R) :
      (f p : ℕ).Prime ∧ (f p : ℕ) ≠ 2 ∧ (f p : ℕ) ≠ 11 ∧ (f p : ℕ) ∣ (p : ℕ) + 1 :=
    (Classical.choose_spec (hSupplier p p.2)).2
  have hCard : R.card ≤ S.card := by
    apply Finset.card_le_card_of_injective (f := f)
    intro p q hEq
    apply Subtype.ext
    have hF := (facts hP (supported_eleven (e := e)) E).2.2.1
    obtain ⟨hPrime, hTwo, hEleven, hd⟩ := hChoice p
    have hEq' : (f p : ℕ) = (f q : ℕ) := congrArg Subtype.val hEq
    exact hF _ hPrime hTwo (by simpa using hEleven) p (hRP p.2) q (hRP q.2) hd
      (hEq'.symm ▸ (hChoice q).2.2.2)
  have hL2 : 2 ≤ L := (by decide : 2 ≤ 3).trans hL
  have hBase : 1 ≤ B L := (weight_one L).trans (one_add_le_B hL2)
  calc
    (∏ p ∈ R, B p) ≤ ∏ _p ∈ R, B L :=
      Finset.prod_le_prod
        (fun p hp => B_nonneg ((by decide : 1 ≤ 3).trans (hL.trans (hLow p hp))))
        (fun p hp => B_anti hL2 (hLow p hp))
    _ = B L ^ R.card := Finset.prod_const _
    _ ≤ B L ^ S.card := pow_le_pow_right₀ hBase hCard

end OMA.Erdos1052Z11CoreSupportedRoots
