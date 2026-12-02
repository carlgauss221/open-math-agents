/-
An elementary size bound and the local primality step for the
arithmetic replay in Erdos1052ElementaryECPPBase.
-/

import Erdos1052ElementaryECPPBase

namespace OMA.Erdos1052ElementaryECPP

open WeierstrassCurve

private theorem card_square_fiber_le_two {F : Type*} [Field F] [Fintype F]
    (c : F) [DecidablePred (fun y : F => y ^ 2 = c)] :
    Fintype.card {y : F // y ^ 2 = c} ≤ 2 := by
  classical
  let T := {y : F // y ^ 2 = c}
  by_cases h : Nonempty T
  · let x : T := h.some
    let code (y : T) : Bool := decide (y.val = x.val)
    have code_inj : Function.Injective code := by
      intro y z heq
      have hroot (w : T) : w.val = x.val ∨ w.val = - x.val :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (w.prop.trans x.prop.symm)
      apply Subtype.ext
      by_cases hy : y.val = x.val <;> by_cases hz : z.val = x.val
      · exact hy.trans hz.symm
      · simp [code, hy, hz] at heq
      · simp [code, hy, hz] at heq
      · exact ((hroot y).resolve_left hy).trans (((hroot z).resolve_left hz).symm)
    exact (Fintype.card_le_of_injective code code_inj).trans_eq Fintype.card_bool
  · let : IsEmpty T := not_nonempty_iff.mp h
    change Fintype.card T ≤ 2
    simp

private def shortPointEquivSigma (p a b : ℕ) [Fact p.Prime]
    [(shortCurve p a b).toAffine.IsElliptic] :
    (shortCurve p a b).toAffine.Point ≃
      Option (Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 + (a : ZMod p) * x + b}) := by
  let W := (shortCurve p a b).toAffine
  let e : {xy : ZMod p × ZMod p // W.Equation xy.fst xy.snd} ≃
      (Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 + (a : ZMod p) * x + b}) :=
    { toFun := fun xy => ⟨xy.val.fst, ⟨xy.val.snd, by
        simpa [W, shortCurve, Affine.equation_iff] using xy.prop⟩⟩
      invFun := fun xy => ⟨⟨xy.fst, xy.snd.val⟩, by
        simpa [W, shortCurve, Affine.equation_iff] using xy.snd.prop⟩
      left_inv := by rintro ⟨⟨x,y⟩,h⟩; rfl
      right_inv := by rintro ⟨x,⟨y,h⟩⟩; rfl }
  exact W.pointEquiv.trans e.optionCongr

@[instance_reducible] private noncomputable def shortPointFintype (p a b : ℕ) [Fact p.Prime]
    [(shortCurve p a b).toAffine.IsElliptic] :
    Fintype (shortCurve p a b).toAffine.Point :=
  Fintype.ofEquiv _ (shortPointEquivSigma p a b).symm

private theorem card_short_point_le (p a b : ℕ) [Fact p.Prime]
    [(shortCurve p a b).toAffine.IsElliptic] :
    letI := shortPointFintype p a b
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  let := shortPointFintype p a b
  change Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1
  rw [Fintype.card_congr (shortPointEquivSigma p a b), Fintype.card_option, Fintype.card_sigma]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ : ZMod p, (2 : ℕ) :=
      Finset.sum_le_sum fun x _ => card_square_fiber_le_two (x ^ 3 + (a : ZMod p) * x + b)
    _ = 2 * p := by rw [Finset.sum_const, Finset.card_univ, ZMod.card]; simp [mul_comm]

set_option linter.style.haveILetI false in
/-- A modular elliptic curve witness with sufficiently large certified
auxiliary prime proves the subject prime. -/
theorem natPrime_of_elementary_step {n a b x y discrInv q : ℕ}
    {inverses : List ℕ} (hq : q.Prime)
    (h : checkStep n a b x y discrInv inverses q = true) : n.Prime := by
  obtain ⟨hn3, hmod, _, _, hcurve, hdisc, hsize, hreplay⟩ := checkStep_facts h
  by_contra hnp
  let p := Nat.minFac n
  have hpPrime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hpDiv : p ∣ n := Nat.minFac_dvd n
  have hpSq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  letI : Fact p.Prime := ⟨hpPrime⟩
  have hp3 : 3 < p := prime_divisor_gt_three hpPrime hpDiv hmod
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic hpPrime hp3 hpDiv hdisc
  letI := shortPointFintype p a b
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hpPrime hp3 hpDiv hdisc hcurve
  have hzero : q • P = 0 :=
    replay_zero hpDiv (by omega) _ P hP hreplay
  have horder : q ≤ 2 * p + 1 :=
    (prime_order_le_card hq hP0 hzero).trans (card_short_point_le p a b)
  have hcontra : (q - 1) ^ 2 ≤ 4 * n := calc
    _ ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 4 * p ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 hpSq
  exact (of_decide_eq_true hsize : 4 * n < (q - 1) ^ 2).not_ge hcontra

#print axioms natPrime_of_elementary_step

end OMA.Erdos1052ElementaryECPP
