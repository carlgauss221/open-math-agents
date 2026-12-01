import Erdos1052Z11FarEightPrefixWindowCheck
import Erdos1052Z11FarTenthRoundedWindowAt
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEightPrefixWindowAt

open OMA.Erdos1052Z11FarEightPrefixTraversal (checkFarTwelveTail)
open OMA.Erdos1052Z11FarEightReducedHeads
open OMA.Erdos1052Z11FarEightPrefixWindowCheck (skipFarEightWindow)
open OMA.Erdos1052Z11FarTenthRoundedWindow (farTenthLower)
open OMA.Erdos1052Z11FarTenthRoundedWindowAt (farTenthUpperAt)
open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeWindowEmpty)
open OMA.Erdos1052Z11TwelveRoundedBounds (advanceRound initialRound)
open OMA.Erdos1052Z11TwelvePrefixStages
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11TwelvePrefixHeadPieces (fourthPieces)
open OMA.Erdos1052Z11TwelvePrefixFifthPieces (fifthPieces)
open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)
open OMA.Erdos1052Z11TenPrefixTraversal (initialUsed)
open OMA.Erdos1052Z11TenPrefixTables (Block)
open private checked_stage_of_entries from Erdos1052Z11FarEightPrefixPieces

/-- Check a tenth-exterior interval using the given lower bound on the eight large exteriors. -/
def farEightWindowLeafAt (B : ℕ) (I : ℕ × ℕ) (y : ℕ) : Bool :=
  farTenthShapeWindowEmpty (farTenthLower I y) (farTenthUpperAt B I)

theorem far_eight_window_skip_at_sound {B : ℕ} {I : ℕ × ℕ} {lo hi y : ℕ}
    (_hy : 0 < y) (_hLo : lo ≤ y) (_hHi : y ≤ hi) (h : skipFarEightWindow I lo hi = true) :
    farEightWindowLeafAt B (advanceRound I y) y = true := by
  contradiction

def farEightTightWindowHeadAtB (B b i : ℕ) : Bool :=
  farReducedHeadAt (farEightWindowLeafAt B) skipFarEightWindow 1 b i

def farEightTightWindowFourthAtB (B b i j : ℕ) : Bool :=
  farReducedFourthAt (farEightWindowLeafAt B) skipFarEightWindow 1 b i j

def farEightTightWindowFifthAtB (B b i j k : ℕ) : Bool :=
  farReducedFifthAt (farEightWindowLeafAt B) skipFarEightWindow 1 b i j k

theorem far_eight_tight_window_head_of_fourths_at {B b i : ℕ}
    (h : ∀ j < (fourthPieces b).length, farEightTightWindowFourthAtB B b i j = true) :
    farEightTightWindowHeadAtB B b i = true :=
  far_reduced_head_of_fourths h

theorem far_eight_tight_window_fourth_of_fifths_at {B b i j : ℕ}
    (h : ∀ k < (fifthPieces b).length, farEightTightWindowFifthAtB B b i j k = true) :
    farEightTightWindowFourthAtB B b i j = true :=
  far_reduced_fourth_of_fifths h

/-- Isolate a sixth exterior when a check of the preceding stage exceeds the memory limit. -/
def sixthPieces (b : ℕ) : List Block :=
  (stageSix b).blocks.flatMap fun block => block.entries.map fun e => {block with entries := [e]}

def farEightTightWindowSixthAtB (B b i j k l : ℕ) : Bool :=
  let head := (twelvePrefixHeads b)[i]?.getD (0,0,0)
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  let fourth := (fourthPieces b)[j]?.getD ⟨0, 0, []⟩
  let fifth := (fifthPieces b)[k]?.getD ⟨0, 0, []⟩
  let sixth := (sixthPieces b)[l]?.getD ⟨0, 0, []⟩
  if farHeadFeasibleUnder 1 b head then
    checkFarTwelveTail (farEightWindowLeafAt B) skipFarEightWindow
      ([{stageFour b with blocks := [fourth]}, {stageFive b with blocks := [fifth]},
        {stageSix b with blocks := [sixth]}, stageSeven b, stageEight b, stageNine b].map (reduceFarStage 1))
      (initialRound (prefixProducts b [p,q,r])) r [r,q,p] (initialUsed b [r,q,p])
  else true

theorem far_eight_tight_window_fifth_of_sixths_at {B b i j k : ℕ}
    (h : ∀ l < (sixthPieces b).length, farEightTightWindowSixthAtB B b i j k l = true) :
    farEightTightWindowFifthAtB B b i j k = true := by
  by_cases hHead : farHeadFeasibleUnder 1 b ((twelvePrefixHeads b)[i]?.getD (0,0,0))
  · simp only [farEightTightWindowFifthAtB, farReducedFifthAt, if_pos hHead]
    apply checked_stage_of_entries [_,_] (by simp)
    · intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl <;> simp [reduceFarStage]
    intro block hb e he
    have hMem : {block with entries := [e]} ∈ sixthPieces b :=
      List.mem_flatMap.mpr ⟨block, hb, List.mem_map.mpr ⟨e, he, rfl⟩⟩
    obtain ⟨l, hl⟩ := List.mem_iff_get.mp hMem
    have hChecked := h l.val l.isLt
    unfold farEightTightWindowSixthAtB at hChecked
    rw [List.getElem?_eq_getElem l.isLt, if_pos hHead] at hChecked
    change checkFarTwelveTail (farEightWindowLeafAt B) skipFarEightWindow
      (_ :: _ :: reduceFarStage 1 {stageSix b with blocks := [(sixthPieces b).get l]} :: _)
      _ _ _ _ = true at hChecked
    rw [hl] at hChecked
    exact hChecked
  · simp only [farEightTightWindowFifthAtB, farReducedFifthAt, if_neg hHead]

#print axioms far_eight_tight_window_head_of_fourths_at
#print axioms far_eight_tight_window_fourth_of_fifths_at
#print axioms far_eight_tight_window_fifth_of_sixths_at

end OMA.Erdos1052Z11FarEightPrefixWindowAt
