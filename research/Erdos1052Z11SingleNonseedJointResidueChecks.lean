import Erdos1052Z11SingleNonseedJointResidueData

namespace OMA.Erdos1052Z11SingleNonseedJointResidueCases

def elevenExponents : List ℕ := elevenCutoffRows.map Prod.fst

def elevenPowerResidueCheck (es : List ℕ) : Bool :=
  es.all fun e => decide (SingleNonseedTerminalResidue (singleNonseedElevenSeed e)
    (2 ^ singleNonseedBinaryCutoff e))

def sophieResidueCheck (ss : List ℕ) : Bool :=
  ss.all fun s => decide (SingleNonseedSophieResidues s)

def jointResiduePairCheck (e s : ℕ) : Bool :=
  if 2 * s ≤ 1408 + (singleNonseedBinaryCutoff e - 1) then
    decide (SingleNonseedTerminalResidue (singleNonseedElevenSeed e) (singleNonseedJointModulus e s))
  else true

def jointResidueCheck (es : List ℕ) : Bool :=
  es.all fun e => sophieBinaryIndices.all (jointResiduePairCheck e)

/-- Join checks of contiguous slices without evaluating either slice again. -/
theorem all_of_adjacent_slices {α : Type} {xs : List α} {test : α → Bool} {start n m : ℕ}
    (hFirst : ((xs.drop start).take n).all test = true)
    (hSecond : ((xs.drop (start + n)).take m).all test = true) :
    ((xs.drop start).take (n + m)).all test = true := by
  rw [List.take_add, List.all_append, List.drop_drop, hFirst, hSecond]
  rfl

theorem joint_residue_of_check {es : List ℕ} {e s : ℕ}
    (hCheck : jointResidueCheck es = true)
    (he : e ∈ es) (hs : s ∈ sophieBinaryIndices)
    (hmHi : 2 * s ≤ 1408 + (singleNonseedBinaryCutoff e - 1)) :
    SingleNonseedTerminalResidue (singleNonseedElevenSeed e) (singleNonseedJointModulus e s) := by
  have hRows := List.all_eq_true.mp hCheck e he
  have hPair := List.all_eq_true.mp hRows s hs
  unfold jointResiduePairCheck at hPair
  rw [if_pos hmHi] at hPair
  exact of_decide_eq_true hPair

end OMA.Erdos1052Z11SingleNonseedJointResidueCases
