import Erdos1052Z11NearPrefixWeightTraversal488
import Erdos1052Z11NearNineCatalogData

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearPrefixWeightCheck488
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixAlpha361 farPrefixBeta361)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

def nearPrefixVeto457 (p q : ℕ) : Bool :=
  decide (p = 117845041088275939327 ∧ q = 1684930904856882839551)

def nearPrefixLateChoices457 (veto : Bool) (k prev : ℕ) (R : ℕ × ℕ) (acc : ℕ) :
    List ScoredRow488 :=
  (nearPrefixLateChoices488 k prev R acc).filter fun row =>
    !(veto && decide (k = 6 ∧ row.1 = 1915688278889500021618687))

/-- The possible successors are multiples of the power required by the weight. -/
def nearPrefixLeafCheck457 (prev : ℕ) (R : ℕ × ℕ) (acc : ℕ) : Bool :=
  if R.1 < 2 * R.2 then
    let alpha := farPrefixAlpha361 R
    let gap := alpha - farPrefixBeta361 R
    if gap = 0 then false else
      let lo := max prev (lowerThreshold R)
      let hi := (5 * alpha) / gap
      let pow := (2 : ℕ) ^ (489 - acc)
      decide (hi / pow ≤ (lo + 1) / pow) ||
        (decide (hi ≤ 10 ^ 30) && nearNinePrimeList.all (fun z =>
          decide (z ≤ lo ∨ hi < z + 1 ∨ ¬ pow ∣ z + 1)))
  else true

def nearPrefixLateCheck457 (veto : Bool) : ℕ → ℕ → ℕ → (ℕ × ℕ) → ℕ → Bool
  | 0, _, prev, R, acc => nearPrefixLeafCheck457 prev R acc
  | fuel + 1, k, prev, R, acc =>
    (nearPrefixLateChoices457 veto k prev R acc).all fun row =>
      nearPrefixLateCheck457 veto fuel (k + 1) row.1 (extendProducts R row.1) (acc + row.2.1)

def nearPrefixHeadCheck457 (b c p q r s : ℕ) : Bool :=
  nearPrefixLateCheck457 (nearPrefixVeto457 p q) 4 5 s (nearPrefixProducts b c [p,q,r,s])
    (([p,q,r,s].map nearPrefixWeight488).sum + nearPrefixWeight488 c + 31)

def nearPrefixAtThirdCheck457 (b c p q r : ℕ) : Bool :=
  (nearPrefixFourthChoices488 b c p q r).all (nearPrefixHeadCheck457 b c p q r)

def nearPrefixAtSecondCheck457 (b c p q : ℕ) : Bool :=
  (nearPrefixThirdChoices488 b c p q).all (nearPrefixAtThirdCheck457 b c p q)

def nearPrefixAtFirstCheck457 (b c p : ℕ) : Bool :=
  (nearPrefixSecondChoices488 b c p).all (nearPrefixAtSecondCheck457 b c p)

def nearPrefixProfileCheck457 (b c : ℕ) : Bool :=
  (nearPrefixFirstChoices488 b c).all (nearPrefixAtFirstCheck457 b c)

theorem near_prefix_late_check_of_choices_457 {veto : Bool} {fuel k prev acc : ℕ} {R : ℕ × ℕ}
    {rows : List ScoredRow488} (hRows : nearPrefixLateChoices457 veto k prev R acc = rows)
    (hCheck : rows.all (fun row => nearPrefixLateCheck457 veto fuel (k + 1) row.1
      (extendProducts R row.1) (acc + row.2.1)) = true) :
    nearPrefixLateCheck457 veto (fuel + 1) k prev R acc = true := by
  unfold nearPrefixLateCheck457
  rw [hRows]
  exact hCheck

#print axioms near_prefix_late_check_of_choices_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
