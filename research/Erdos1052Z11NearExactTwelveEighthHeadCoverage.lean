import Erdos1052Z11NearExactTenSeedHeadCoverage
import Erdos1052Z11NearExactTenSeventhArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedPairRow SeedHeadRow seedPairRows seedHeadRows rawList raw_list_mem)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds (scaledCritical)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private secondRaw second_mem_raw from Erdos1052Z11NearExactTenSeedHeadCoverage

def eighthMaximum : ℕ := 5 * 10 ^ 30

def eighthAdmitted (count scale : ℕ) (R : ℕ × ℕ) (x : ℕ) : Prop :=
  x < remainingCountCutoff count R ∧ x ≤ scaledCritical R eighthMaximum scale

instance (count scale : ℕ) (R : ℕ × ℕ) (x : ℕ) : Decidable (eighthAdmitted count scale R x) := by
  unfold eighthAdmitted
  infer_instance

private def secondAdmitted (b c p q : ℕ) : Prop :=
  let R := nearPrefixProducts b c [p]
  let used := (availableFactors b c).filter fun d => d ∣ p + 1
  eighthAdmitted 10 6 R q ∧
    (p < q ∧ lowerThreshold R < q ∧ q < closeSecondLimit b c p ∧ ¬ excludedFactor c ∣ q + 1 ∧
      ∀ d ∈ used, ¬ d ∣ q + 1)

instance (b c p q : ℕ) : Decidable (secondAdmitted b c p q) := by
  unfold secondAdmitted
  infer_instance

private def thirdAdmitted (b c p q r : ℕ) : Prop :=
  let R := nearPrefixProducts b c [p,q]
  let T := lowerThreshold R
  let used := (insert p (availableFactors b c)).filter fun d => d ∣ p + 1 ∨ d ∣ q + 1
  eighthAdmitted 9 5 R r ∧
    (q < r ∧ T < r ∧ r < 256 * T + 1 ∧ ¬ excludedFactor c ∣ r + 1 ∧
      ∀ d ∈ used, ¬ d ∣ r + 1)

instance (b c p q r : ℕ) : Decidable (thirdAdmitted b c p q r) := by
  unfold thirdAdmitted
  infer_instance

/-- Check that every admitted second prime enters the earlier pair table. -/
def eighthSecondRowsCheck (b c p : ℕ) : Bool :=
  if eighthAdmitted 11 7 (nearPrefixProducts b c []) p then
    (secondRaw b c p).all fun q =>
      if secondAdmitted b c p q then
        (seedPairRows b c).any fun row => decide (row.p = p ∧ row.q = q)
      else true
  else true

/-- The earlier pair table also contains the admitted third primes. -/
def eighthThirdRowsCheck (b c : ℕ) (row : SeedPairRow) : Bool :=
  (rawList b c (fun d => d = row.p ∨ d = row.q)).all fun r =>
    if thirdAdmitted b c row.p row.q r then
      row.thirds.any fun choice => decide (choice.value = r)
    else true

theorem eighth_head_of_checks {b c p q r : ℕ}
    (hSecond : eighthSecondRowsCheck b c p = true)
    (hThird : ∀ row ∈ seedPairRows b c, eighthThirdRowsCheck b c row = true)
    (hq : q ∈ nearSecondCandidates b c p) (hr : r ∈ nearThirdCandidates b c p q)
    (hpAdmitted : eighthAdmitted 11 7 (nearPrefixProducts b c []) p)
    (hqAdmitted : eighthAdmitted 10 6 (nearPrefixProducts b c [p]) q)
    (hrAdmitted : eighthAdmitted 9 5 (nearPrefixProducts b c [p,q]) r) :
    ∃ row ∈ seedHeadRows b c, row.p = p ∧ row.q = q ∧ row.r = r := by
  have hqTest : secondAdmitted b c p q := ⟨hqAdmitted,(Finset.mem_filter.mp hq).2⟩
  unfold eighthSecondRowsCheck at hSecond
  rw [if_pos hpAdmitted] at hSecond
  have hAny := List.all_eq_true.mp hSecond q (second_mem_raw hq)
  rw [if_pos hqTest] at hAny
  obtain ⟨pair,hPair,hFields⟩ := List.any_eq_true.mp hAny
  obtain ⟨hP,hQ⟩ := of_decide_eq_true hFields
  have hPairCheck := hThird pair hPair
  unfold eighthThirdRowsCheck at hPairCheck
  simp only [hP,hQ] at hPairCheck
  unfold nearThirdCandidates at hr
  obtain ⟨hRaw,hGuard⟩ := Finset.mem_filter.mp hr
  have hrTest : thirdAdmitted b c p q r := ⟨hrAdmitted,hGuard⟩
  have hAnyR := List.all_eq_true.mp hPairCheck r (raw_list_mem hRaw)
  rw [if_pos hrTest] at hAnyR
  obtain ⟨third,hThirdMem,hR⟩ := List.any_eq_true.mp hAnyR
  refine ⟨⟨pair.p,pair.q,third.value,third.floor⟩,?_,hP,hQ,of_decide_eq_true hR⟩
  unfold seedHeadRows
  exact List.mem_flatMap.mpr ⟨pair,hPair,List.mem_map.mpr ⟨third,hThirdMem,rfl⟩⟩

#print axioms eighth_head_of_checks

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
