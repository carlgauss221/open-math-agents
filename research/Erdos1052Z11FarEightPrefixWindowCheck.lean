import Erdos1052Z11FarEightReducedHeads
import Erdos1052Z11FarTenthRoundedWindow
import Erdos1052Z11FarTenthShapeData

namespace OMA.Erdos1052Z11FarEightPrefixWindowCheck

open OMA.Erdos1052Z11FarEightPrefixTraversal (farHeadAt)
open OMA.Erdos1052Z11FarEightPrefixPieces
open OMA.Erdos1052Z11FarEightReducedHeads
open OMA.Erdos1052Z11FarTenthRoundedWindow (farTenthLower farTenthUpper)
open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeWindowEmpty)
open OMA.Erdos1052Z11TwelveRoundedBounds (advanceRound)
open OMA.Erdos1052Z11TwelvePrefixHeadPieces (fourthPieces)
open OMA.Erdos1052Z11TwelvePrefixFifthPieces (fifthPieces)

/-- Test the closed rounded window against the catalog of tenth-exterior shapes. -/
def farEightWindowLeaf (I : ℕ × ℕ) (y : ℕ) : Bool :=
  farTenthShapeWindowEmpty (farTenthLower I y) (farTenthUpper I)

def skipFarEightWindow (_I : ℕ × ℕ) (_lo _hi : ℕ) : Bool := false

theorem far_eight_window_skip_sound {I : ℕ × ℕ} {lo hi y : ℕ}
    (_hy : 0 < y) (_hLo : lo ≤ y) (_hHi : y ≤ hi) (h : skipFarEightWindow I lo hi = true) :
    farEightWindowLeaf (advanceRound I y) y = true := by
  contradiction

def farEightWindowHeadAt (b i : ℕ) : Bool := farHeadAt farEightWindowLeaf skipFarEightWindow b i

def farEightWindowFourthAt (b i j : ℕ) : Bool :=
  farHeadPieceAt farEightWindowLeaf skipFarEightWindow b i j

def farEightWindowFifthAt (b i j k : ℕ) : Bool :=
  farHeadFifthPieceAt farEightWindowLeaf skipFarEightWindow b i j k

theorem far_eight_window_head_of_fourths {b i : ℕ}
    (h : ∀ j < (fourthPieces b).length, farEightWindowFourthAt b i j = true) :
    farEightWindowHeadAt b i = true :=
  far_head_checked_of_pieces h

theorem far_eight_window_fourth_of_fifths {b i j : ℕ}
    (h : ∀ k < (fifthPieces b).length, farEightWindowFifthAt b i j k = true) :
    farEightWindowFourthAt b i j = true :=
  far_fourth_piece_checked_of_fifth_pieces h

#print axioms far_eight_window_head_of_fourths
#print axioms far_eight_window_fourth_of_fifths


/-- The same window check under the exponent bound (11-j) after j exteriors. -/
def farEightTightWindowHeadAt (b i : ℕ) : Bool :=
  farReducedHeadAt farEightWindowLeaf skipFarEightWindow 1 b i

def farEightTightWindowFourthAt (b i j : ℕ) : Bool :=
  farReducedFourthAt farEightWindowLeaf skipFarEightWindow 1 b i j

def farEightTightWindowFifthAt (b i j k : ℕ) : Bool :=
  farReducedFifthAt farEightWindowLeaf skipFarEightWindow 1 b i j k

theorem far_eight_tight_window_head_of_fourths {b i : ℕ}
    (h : ∀ j < (fourthPieces b).length, farEightTightWindowFourthAt b i j = true) :
    farEightTightWindowHeadAt b i = true :=
  far_reduced_head_of_fourths h

theorem far_eight_tight_window_fourth_of_fifths {b i j : ℕ}
    (h : ∀ k < (fifthPieces b).length, farEightTightWindowFifthAt b i j k = true) :
    farEightTightWindowFourthAt b i j = true :=
  far_reduced_fourth_of_fifths h

#print axioms far_eight_tight_window_head_of_fourths
#print axioms far_eight_tight_window_fourth_of_fifths

end OMA.Erdos1052Z11FarEightPrefixWindowCheck
