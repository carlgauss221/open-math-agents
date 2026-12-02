import Erdos1052Z11NineTwoElevenOccupiedPairCost
import Erdos1052Z11EarlyBinarySophieComposites
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOppositePairOccupiedBudget

open OMA.Erdos1052Z11NineTwoElevenOccupiedPairCost
  (PairMargins occupiedSophieRaw occupiedSophieNormalizer)
open private signedQuadratic from Erdos1052Z11NineTwoElevenOccupiedPairCost
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 18000

structure OccupiedPairBudgetRow where
  index : ℕ
  sign : Bool
  lowerExponent : ℕ
  childExponent : ℕ
  companionExponent : ℕ
  binaryExponent : ℕ

def occupiedPairBudget (u : ℕ) : ℕ :=
  if u = 4657 then 2 ^ 318 else 2 ^ 340

private instance decidableSignedQuadratic (sign : Bool) (R t : ℕ) :
    Decidable (signedQuadratic sign R t) := by
  cases sign <;> unfold signedQuadratic <;> infer_instance

private def rowConditions (row : OccupiedPairBudgetRow) : Prop :=
  let u := row.index
  let sign := row.sign
  let h := (u - 1) / 2
  let R := occupiedSophieRaw u sign
  let c := occupiedSophieNormalizer u sign
  let Q := if sign then plusBlock u else minusBlock u
  let L := row.lowerExponent
  let D := row.childExponent
  let K := row.companionExponent
  let V := row.binaryExponent
  let budget := occupiedPairBudget u
  0 < c ∧ signedQuadratic sign R (2 ^ h) ∧ 4 ≤ L ∧ 1 ≤ V ∧ V < h ∧
    R % 11 ^ L + 2 * c * 11 ^ 3 * budget < 11 ^ L ∧
    c * (2 * 11 ^ 3 * budget + 1) < R % 11 ^ L ∧
    R % 11 ^ D + c * (2 * 11 ^ 3 + 1) * 2 * 11 ^ (L - 1) * budget < 11 ^ D ∧
    4 * c * 2 ^ (h + 5) * 11 ^ (L + D + 1) * budget < R ∧
    46 * 2 ^ (2 * h) * 11 ^ 3 * budget < 2 ^ (3 * (V + 1)) ∧
    20 * 11 ^ (L + 2) * budget < 2 ^ (V + 1) ∧
    640 * 11 ^ (L + 2) * budget < 2 ^ h ∧
    4 * c * 2 ^ V * 11 ^ (L + 1 + K) * budget < R ∧
    R % 11 ^ K + 2 * c * 2 ^ V * 11 ^ (L + 2) * budget < 11 ^ K ∧ c * Q = R

private instance decidableRowConditions (row : OccupiedPairBudgetRow) :
    Decidable (rowConditions row) := by
  unfold rowConditions
  infer_instance

def checkOccupiedPairBudgetRow (row : OccupiedPairBudgetRow) : Bool :=
  decide (rowConditions row)

theorem occupied_pair_margins_of_check (row : OccupiedPairBudgetRow)
    (hCheck : checkOccupiedPairBudgetRow row = true) :
    PairMargins (occupiedPairBudget row.index) ((row.index - 1) / 2)
        (occupiedSophieRaw row.index row.sign) (occupiedSophieNormalizer row.index row.sign)
        row.lowerExponent row.childExponent row.companionExponent row.binaryExponent row.sign ∧
      occupiedSophieNormalizer row.index row.sign *
        (if row.sign then plusBlock row.index else minusBlock row.index) =
        occupiedSophieRaw row.index row.sign := by
  unfold checkOccupiedPairBudgetRow at hCheck
  have h := of_decide_eq_true hCheck
  unfold rowConditions at h
  obtain ⟨hPos, hQuadratic, hL, hV, hVLo, hlSupplier, hlOther, hlChild, hSize,
    hFirst, hSecond, hTruncated, hHigh, hGap, hNorm⟩ := h
  exact ⟨⟨hPos, hQuadratic, hL, hV, hVLo, hlSupplier, hlOther, hlChild, hSize,
    hFirst, hSecond, hTruncated, hHigh, hGap⟩, hNorm⟩

end OMA.Erdos1052Z11NineOppositePairOccupiedBudget
