import Erdos1052Z11FarEightPrefixPieces
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEightReducedHeads

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts tenPrefixFeasible)
open OMA.Erdos1052Z11TenPrefixTraversal (Stage initialUsed)
open OMA.Erdos1052Z11TwelvePrefixStages
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11TwelvePrefixHeadPieces (fourthPieces)
open OMA.Erdos1052Z11TwelvePrefixFifthPieces (fifthPieces)
open OMA.Erdos1052Z11TwelveRoundedBounds (initialRound)
open OMA.Erdos1052Z11FarEightPrefixTraversal (farHeadAt farHeadCheck checkFarTwelveTail)
open private checked_stage_of_entries from Erdos1052Z11FarEightPrefixPieces

/-- Retain the checked candidate table and lower its remaining exponent. -/
def reduceFarStage (cut : ℕ) (stage : Stage) : Stage :=
  {stage with remaining := stage.remaining - cut}

def reducedFarStages (cut b : ℕ) : List Stage := (stages b).map (reduceFarStage cut)

def farHeadFeasibleUnder (cut b : ℕ) (head : ℕ × ℕ × ℕ) : Prop :=
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  tenPrefixFeasible (prefixProducts b [p]) p (11 - cut) ∧
    tenPrefixFeasible (prefixProducts b [p,q]) q (10 - cut) ∧
    tenPrefixFeasible (prefixProducts b [p,q,r]) r (9 - cut)

instance (cut b : ℕ) (head : ℕ × ℕ × ℕ) : Decidable (farHeadFeasibleUnder cut b head) := by
  unfold farHeadFeasibleUnder
  infer_instance

/-- Before continuing, discard heads that fail one of the stronger feasibility checks. -/
def farReducedHeadCheck (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (cut b : ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  if farHeadFeasibleUnder cut b head then
    checkFarTwelveTail leaf skip (reducedFarStages cut b) (initialRound (prefixProducts b [p,q,r]))
      r [r,q,p] (initialUsed b [r,q,p])
  else true

def farReducedHeadAt (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (cut b i : ℕ) : Bool :=
  farReducedHeadCheck leaf skip cut b ((twelvePrefixHeads b)[i]?.getD (0,0,0))

theorem far_reduced_head_at_index (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (cut b : ℕ) (i : Fin (twelvePrefixHeads b).length) :
    farReducedHeadAt leaf skip cut b i.val =
      farReducedHeadCheck leaf skip cut b ((twelvePrefixHeads b).get i) := by
  unfold farReducedHeadAt
  rw [List.getElem?_eq_getElem i.isLt]
  rfl

private theorem reduce_zero (stage : Stage) : reduceFarStage 0 stage = stage := by
  cases stage
  rfl

theorem far_reduced_head_at_zero {leaf : (ℕ × ℕ) → ℕ → Bool} {skip : (ℕ × ℕ) → ℕ → ℕ → Bool}
    {b i : ℕ} (h : farHeadAt leaf skip b i = true) : farReducedHeadAt leaf skip 0 b i = true := by
  unfold farReducedHeadAt farReducedHeadCheck
  split
  · have hStages : reducedFarStages 0 b = stages b := by
      unfold reducedFarStages
      rw [show reduceFarStage 0 = id from funext reduce_zero]
      simp
    simpa only [hStages, farHeadAt, farHeadCheck] using h
  · rfl

def farReducedFourthAt (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (cut b i j : ℕ) : Bool :=
  let head := (twelvePrefixHeads b)[i]?.getD (0,0,0)
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  let fourth := (fourthPieces b)[j]?.getD ⟨0, 0, []⟩
  if farHeadFeasibleUnder cut b head then
    checkFarTwelveTail leaf skip (reduceFarStage cut {stageFour b with blocks := [fourth]} ::
      ([stageFive b,stageSix b,stageSeven b,stageEight b,stageNine b].map (reduceFarStage cut)))
      (initialRound (prefixProducts b [p,q,r])) r [r,q,p] (initialUsed b [r,q,p])
  else true

def farReducedFifthAt (leaf : (ℕ × ℕ) → ℕ → Bool) (skip : (ℕ × ℕ) → ℕ → ℕ → Bool)
    (cut b i j k : ℕ) : Bool :=
  let head := (twelvePrefixHeads b)[i]?.getD (0,0,0)
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  let fourth := (fourthPieces b)[j]?.getD ⟨0, 0, []⟩
  let fifth := (fifthPieces b)[k]?.getD ⟨0, 0, []⟩
  if farHeadFeasibleUnder cut b head then
    checkFarTwelveTail leaf skip (reduceFarStage cut {stageFour b with blocks := [fourth]} ::
      reduceFarStage cut {stageFive b with blocks := [fifth]} ::
      ([stageSix b,stageSeven b,stageEight b,stageNine b].map (reduceFarStage cut)))
      (initialRound (prefixProducts b [p,q,r])) r [r,q,p] (initialUsed b [r,q,p])
  else true

theorem far_reduced_head_of_fourths {leaf : (ℕ × ℕ) → ℕ → Bool}
    {skip : (ℕ × ℕ) → ℕ → ℕ → Bool} {cut b i : ℕ}
    (h : ∀ j < (fourthPieces b).length, farReducedFourthAt leaf skip cut b i j = true) :
    farReducedHeadAt leaf skip cut b i = true := by
  unfold farReducedHeadAt farReducedHeadCheck
  split
  next hHead =>
    unfold reducedFarStages stages
    apply checked_stage_of_entries [] (by simp) (by simp)
    intro block hb e he
    have hMem : {block with entries := [e]} ∈ fourthPieces b :=
      List.mem_flatMap.mpr ⟨block, hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hMem
    have hChecked := h j.val j.isLt
    unfold farReducedFourthAt at hChecked
    rw [List.getElem?_eq_getElem j.isLt, if_pos hHead] at hChecked
    change checkFarTwelveTail leaf skip
      (reduceFarStage cut {stageFour b with blocks := [(fourthPieces b).get j]} :: _)
      _ _ _ _ = true at hChecked
    rw [hj] at hChecked
    exact hChecked
  · rfl

theorem far_reduced_fourth_of_fifths {leaf : (ℕ × ℕ) → ℕ → Bool}
    {skip : (ℕ × ℕ) → ℕ → ℕ → Bool} {cut b i j : ℕ}
    (h : ∀ k < (fifthPieces b).length, farReducedFifthAt leaf skip cut b i j k = true) :
    farReducedFourthAt leaf skip cut b i j = true := by
  by_cases hHead : farHeadFeasibleUnder cut b ((twelvePrefixHeads b)[i]?.getD (0,0,0))
  · simp only [farReducedFourthAt, if_pos hHead]
    apply checked_stage_of_entries [_] (by simp) (by simp [reduceFarStage])
    intro block hb e he
    have hMem : {block with entries := [e]} ∈ fifthPieces b :=
      List.mem_flatMap.mpr ⟨block, hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hMem
    have hChecked := h k.val k.isLt
    unfold farReducedFifthAt at hChecked
    rw [List.getElem?_eq_getElem k.isLt, if_pos hHead] at hChecked
    change checkFarTwelveTail leaf skip
      (_ :: reduceFarStage cut {stageFive b with blocks := [(fifthPieces b).get k]} :: _)
      _ _ _ _ = true at hChecked
    rw [hk] at hChecked
    exact hChecked
  · simp only [farReducedFourthAt, if_neg hHead]

#print axioms far_reduced_head_of_fourths
#print axioms far_reduced_fourth_of_fifths

end OMA.Erdos1052Z11FarEightReducedHeads
