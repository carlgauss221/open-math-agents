import Erdos1052Z11NearPrefixScoreTrees488Data
import Erdos1052Z11NearPrefixHeads488
import Erdos1052Z11FarPrefixAbundanceGate361Data
import Erdos1052Z11NearExactTenPrefixCuts

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearPrefixRankData488
  (nearPrefixHeadFirsts488 nearPrefixHeadSeconds488)
open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
  (exactThirdChoicesAt2446 exactFourthChoicesAt2446)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361
  (farPrefixAlpha361 farPrefixBeta361 farPrefixGate361)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

def nearPrefixWeight488 (x : ℕ) : ℕ := padicValNat 2 (x + 1)

def nearPrefixFirstChoices488 (b c : ℕ) : List ℕ :=
  (nearPrefixHeadFirsts488 b c).filter fun p =>
    decide (farPrefixGate361 (nearPrefixProducts b c []) 13 p)

def nearPrefixSecondChoices488 (b c p : ℕ) : List ℕ :=
  (nearPrefixHeadSeconds488 b c p).filter fun q =>
    decide (p < q ∧ farPrefixGate361 (nearPrefixProducts b c [p]) 12 q)

def nearPrefixThirdChoices488 (b c p q : ℕ) : List ℕ :=
  ((exactThirdChoicesAt2446 b c p q).insertionSort (· ≤ ·)).filter fun r =>
    decide (q < r ∧ farPrefixGate361 (nearPrefixProducts b c [p,q]) 11 r)

def nearPrefixFourthChoices488 (b c p q r : ℕ) : List ℕ :=
  ((exactFourthChoicesAt2446 b c p q r).insertionSort (· ≤ ·)).filter fun s =>
    decide (r < s ∧ farPrefixGate361 (nearPrefixProducts b c [p,q,r]) 10 s)

/-- Candidates in the current abundance window with sufficient remaining weight. -/
def nearPrefixLateChoices488 (k prev : ℕ) (R : ℕ × ℕ) (acc : ℕ) : List ScoredRow488 :=
  if R.1 < 2 * R.2 then
    let tree := nearPrefixScoreTree488 k
    let lower := max prev (lowerThreshold R)
    let alpha := farPrefixAlpha361 R
    let gap := alpha - farPrefixBeta361 R
    let upper := if gap = 0 then tree.box.high + 1 else ((14 - k) * alpha) / gap
    tree.select lower upper (489 - (acc + 125))
  else []

def nearPrefixLeafCheck488 (R : ℕ × ℕ) (acc : ℕ) : Bool :=
  decide (5 * farPrefixAlpha361 R <
    (farPrefixAlpha361 R - farPrefixBeta361 R) * 2 ^ (489 - acc))

def nearPrefixLateCheck488 : ℕ → ℕ → ℕ → (ℕ × ℕ) → ℕ → Bool
  | 0, _, _, R, acc => nearPrefixLeafCheck488 R acc
  | fuel + 1, k, prev, R, acc =>
    (nearPrefixLateChoices488 k prev R acc).all fun row =>
      nearPrefixLateCheck488 fuel (k + 1) row.1 (extendProducts R row.1) (acc + row.2.1)

def nearPrefixHeadCheck488 (b c p q r s : ℕ) : Bool :=
  nearPrefixLateCheck488 4 5 s (nearPrefixProducts b c [p,q,r,s])
    (([p,q,r,s].map nearPrefixWeight488).sum + nearPrefixWeight488 c)

def nearPrefixAtThirdCheck488 (b c p q r : ℕ) : Bool :=
  (nearPrefixFourthChoices488 b c p q r).all (nearPrefixHeadCheck488 b c p q r)

def nearPrefixAtSecondCheck488 (b c p q : ℕ) : Bool :=
  (nearPrefixThirdChoices488 b c p q).all (nearPrefixAtThirdCheck488 b c p q)

def nearPrefixAtFirstCheck488 (b c p : ℕ) : Bool :=
  (nearPrefixSecondChoices488 b c p).all (nearPrefixAtSecondCheck488 b c p)

def nearPrefixProfileCheck488 (b c : ℕ) : Bool :=
  (nearPrefixFirstChoices488 b c).all (nearPrefixAtFirstCheck488 b c)

theorem near_prefix_late_check_of_choices_488 {fuel k prev acc : ℕ} {R : ℕ × ℕ}
    {rows : List ScoredRow488} (hRows : nearPrefixLateChoices488 k prev R acc = rows)
    (hCheck : rows.all (fun row => nearPrefixLateCheck488 fuel (k + 1) row.1
      (extendProducts R row.1) (acc + row.2.1)) = true) :
    nearPrefixLateCheck488 (fuel + 1) k prev R acc = true := by
  unfold nearPrefixLateCheck488
  rw [hRows]
  exact hCheck

theorem near_prefix_checks_append_488 {α : Type} {check : α → Bool} {xs ys : List α}
    (left : xs.all check = true) (right : ys.all check = true) :
    (xs ++ ys).all check = true := by
  rw [List.all_append, left, right]
  rfl

#print axioms near_prefix_late_check_of_choices_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
