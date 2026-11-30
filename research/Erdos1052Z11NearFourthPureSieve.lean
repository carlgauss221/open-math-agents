import Erdos1052PrimeIndexCertificates
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourthPureSieve

open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

/-- The pure successor candidates between 10^25 and 1.2·10^27. -/
def nearFourthPureCandidates : Finset ℕ :=
  {16032488606509182822907903, 20077023960127395231432703,
    433388237735534888167321003, 553121341405555804589785087, 618970019642690137449562111}

private def extraDivisor : ℕ → ℕ
  | 11883466319259987989233663 => 19
  | 19699465351615222189423681 => 601
  | 22044671833950126381498367 => 281
  | 24669073378009621653880831 => 1039
  | 25141879154797991117717503 => 739
  | 27605907945175168443219967 => 71
  | 30892370451045007839199231 => 89
  | 38685626227668133590597631 => 31
  | 41678207686061957690020351 => 409
  | 46639966855299440939368447 => 17
  | 58405887884006967945986047 => 17
  | 65359064755929933940785151 => 7873
  | 71764577099664353902198783 => 269
  | 73140012086685065069723647 => 17
  | 89868714039403659168579583 => 53
  | 121245695086725695098241023 => 43
  | 151832493698463426437709823 => 19
  | 166712830744247830760081407 => 23
  | 186559867421197763757473791 => 127
  | 190135461108159807827738623 => 229
  | 208769678835387211351851007 => 2081
  | 233623551536027871783944191 => 151
  | 261436259023719735763140607 => 41
  | 292560048346740260278894591 => 47
  | 394705174048153946462093311 => 337
  | 441694527122802695091519487 => 89
  | 542719614316211676385378303 => 19
  | 679632149922990172462383103 => 127
  | 851083777008698938993147903 => 43
  | 916920569093363069180447743 => 1531
  | 1148233233594629662435180543 => 641
  | _ => 1

private def divisor (p : ℕ) : ℕ :=
  if 3 ∣ p then 3 else if 5 ∣ p then 5 else if 7 ∣ p then 7 else extraDivisor p

private def fermatBase : ℕ → ℕ
  | 34570083837847237786861567 => 2
  | 52192419708846802837962751 => 2
  | 57307535568335191823777983 => 2
  | 315191445625843555030778911 => 2
  | 352714749343202022103973887 => 2
  | 494277927216720125427187711 => 2
  | _ => 0

private def compositeCheck (p : ℕ) : Prop :=
  (2 ≤ divisor p ∧ divisor p < p ∧ divisor p ∣ p) ∨
    (0 < fermatBase p ∧ fermatBase p < p ∧ squarePower p (fermatBase p) 90 (p - 1) % p ≠ 1 % p)

private instance (p : ℕ) : Decidable (compositeCheck p) := by
  unfold compositeCheck
  infer_instance

private theorem not_prime_of_check {p : ℕ} (hHi : p < 12 * 10 ^ 26) (hCheck : compositeCheck p) : ¬ p.Prime := by
  intro hp
  rcases hCheck with ⟨hdLo, hdHi, hd⟩ | ⟨hBaseLo, hBaseHi, hBad⟩
  · exact Nat.not_prime_of_dvd_of_lt hd hdLo hdHi hp
  · have hNo : ¬ p ∣ fermatBase p := fun h => (not_le_of_gt hBaseHi) (Nat.le_of_dvd hBaseLo h)
    have hCoprime := (hp.coprime_iff_not_dvd.mpr hNo).symm
    have hBits : p - 1 < (2 : ℕ) ^ 90 := (Nat.sub_le p 1).trans_lt
      (hHi.trans (by decide +kernel))
    exact hBad ((squarePower_modEq p (fermatBase p) 90 (p - 1) hBits).trans
      (Nat.ModEq.pow_card_sub_one_eq_one hp hCoprime))

private def row (a j : ℕ) : Bool :=
  if 0 < a then
    let p := 2 ^ a * 11 ^ j - 1
    if 10 ^ 25 ≤ p ∧ p < 12 * 10 ^ 26 ∧ p ∉ nearFourthPureCandidates then
      decide (compositeCheck p)
    else true
  else true

private theorem checked : ∀ (a : Fin 90) (j : Fin 26), row a j = true := by
  decide +kernel

theorem near_fourth_pure_candidate_count : nearFourthPureCandidates.card = 5 := by
  decide +kernel

/-- The tested interval retains only the five listed pure successor candidates. -/
theorem near_fourth_pure_candidate {p : ℕ} (hp : p.Prime) (hLo : 10 ^ 25 ≤ p)
    (hHi : p < 12 * 10 ^ 26) (hShape : ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) :
    p ∈ nearFourthPureCandidates := by
  obtain ⟨a, j, hEq⟩ := hShape
  have ha : 0 < a := by
    by_contra! h
    have haZero : a = 0 := by omega
    have hpOdd := hp.eq_two_or_odd.resolve_left (ne_of_gt ((by decide : 2 < (10 : ℕ) ^ 25).trans_le hLo))
    have hOdd := Nat.odd_iff.mp ((show Odd (11 : ℕ) by decide).pow (n := j))
    rw [haZero, pow_zero, one_mul] at hEq
    rw [← hEq] at hOdd
    omega
  have hCap : p + 1 ≤ 12 * 10 ^ 26 := Nat.succ_le_of_lt hHi
  have ha90 : a < 90 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := hEq ▸ Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ j)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    exact (by decide +kernel : ¬ 2 ^ 90 ≤ (12 * 10 ^ 26 : ℕ)) (hPow.trans (hA.trans hCap))
  have hj26 : j < 26 := by
    by_contra! h
    have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hJ : 2 * 11 ^ j ≤ p + 1 := hEq ▸ Nat.mul_le_mul_right (11 ^ j) hTwo
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide +kernel : ¬ 2 * 11 ^ 26 ≤ (12 * 10 ^ 26 : ℕ))
      ((Nat.mul_le_mul_left 2 hPow).trans (hJ.trans hCap))
  have hRow := checked ⟨a, ha90⟩ ⟨j, hj26⟩
  change row a j = true at hRow
  simp only [row, if_pos ha] at hRow
  rw [← hEq, Nat.add_sub_cancel] at hRow
  by_contra hOut
  have hCondition : 10 ^ 25 ≤ p ∧ p < 12 * 10 ^ 26 ∧ p ∉ nearFourthPureCandidates := ⟨hLo, hHi, hOut⟩
  exact not_prime_of_check hHi (of_decide_eq_true (by simpa only [if_pos hCondition] using hRow)) hp

end OMA.Erdos1052Z11NearFourthPureSieve
