import Erdos1052Z11HighSmallExteriorShapeData
import Erdos1052PrimeIndexCertificates
import Mathlib.Data.Finset.Dedup
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11HighSmallExteriorCatalog

open OMA.Erdos1052Z11HighSmallExteriorShape (highSmallCoreMultipliers)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512

/-- The candidates that pass the two Fermat tests in the successor window. -/
def highSmallExteriorCatalog : List ℕ :=
  [299581489507062026525588062207, 162259276829213363391578010288127, 24123949233300923216986241503330303,
   2122907532530481243094789252293066751, 2375638072056512853416093648628482047, 12351460768272093362431300475681767423,
   20104573436246852577670081786740211711, 98811696059600581496775645197640925183, 152040836611616822618629993512222851071,
   170141183460469231731687303715884105727, 340282366762482138434845932244680310783, 935776509032580774524280170437362581503,
   3137270188714465133150211921845770256383, 3344898405455570097609859857268902723583, 3538394799674054438741092895903744786431,
   5651179851596141069118328989604143693823, 8989110753904494295142669345928802992127, 32879591862633767535023847833412665606143,
   65759182864869497205765555485336416550911, 239558786312340678278215723631964820865023, 311379633380432796397925698037845311094783,
   1673608983999673119677471529132926229807103, 1811663321487076379479006409966733957791743, 2354808477295723907795923318678922895294463,
   3237861656479344156294055500690407102087167, 4350729604889775238849051963429540648189951, 8166498122891244268253873894352424861171711,
   9204849411998202158226093410231094263939071, 31827444924189466501274428869450537283616767, 79713186140523017572992577795941059331620863,
   103611573007391739343563018938761530765737983, 131609570547915700975183821893743604607746047, 179662958703607373901585225675753346945777663,
   278446694712945615286339325659490601484156927, 301415484703954541560185126756485881747472383, 337298771127775675015727738873806467777953791,
   509239118787031464020390861911208596537868287]

/-- The same candidates with the binary exponent at least 94. -/
def highSmallExteriorCatalogAtLeast94 : List ℕ :=
  [162259276829213363391578010288127, 2375638072056512853416093648628482047, 20104573436246852577670081786740211711,
   98811696059600581496775645197640925183, 152040836611616822618629993512222851071, 170141183460469231731687303715884105727,
   340282366762482138434845932244680310783, 935776509032580774524280170437362581503, 3344898405455570097609859857268902723583,
   5651179851596141069118328989604143693823, 65759182864869497205765555485336416550911, 239558786312340678278215723631964820865023,
   311379633380432796397925698037845311094783, 1673608983999673119677471529132926229807103, 1811663321487076379479006409966733957791743,
   4350729604889775238849051963429540648189951, 9204849411998202158226093410231094263939071, 31827444924189466501274428869450537283616767,
   79713186140523017572992577795941059331620863, 103611573007391739343563018938761530765737983, 278446694712945615286339325659490601484156927,
   337298771127775675015727738873806467777953791, 509239118787031464020390861911208596537868287]

theorem high_small_exterior_catalog_card : highSmallExteriorCatalog.toFinset.card = 37 := by
  decide +kernel

theorem high_small_exterior_catalog_at_least_94_card :
    highSmallExteriorCatalogAtLeast94.toFinset.card = 23 := by
  decide +kernel

private def smallPrimeProduct : ℕ := 32589158477190044730 * 70746471270782959

private def highSmallPrimeTests (p : ℕ) : Bool :=
  decide (p.Coprime smallPrimeProduct) &&
    decide (squarePower p 2 150 (p - 1) % p = 1 % p) &&
    decide (squarePower p 3 150 (p - 1) % p = 1 % p)

private theorem fermat_test_of_prime {p base : ℕ} (hpPrime : p.Prime) (hBase : 0 < base)
    (hBaseLt : base < p) (hBits : p - 1 < 2 ^ 150) :
    squarePower p base 150 (p - 1) % p = 1 % p := by
  have hNotDvd : ¬ p ∣ base := fun h => hBaseLt.not_ge (Nat.le_of_dvd hBase h)
  have hCoprime := (hpPrime.coprime_iff_not_dvd.mpr hNotDvd).symm
  exact (squarePower_modEq p base 150 (p - 1) hBits).trans
    (Nat.ModEq.pow_card_sub_one_eq_one hpPrime hCoprime)

private theorem high_small_prime_tests_of_prime {p : ℕ} (hpPrime : p.Prime)
    (hLower : 2 ^ 90 ≤ p + 1) (hpHi : p ≤ 10 ^ 45) : highSmallPrimeTests p = true := by
  have hBelow {b : ℕ} (hb : b + 1 < 2 ^ 90) : b < p :=
    Nat.lt_of_succ_lt_succ (hb.trans_le hLower)
  have hCoprime {b : ℕ} (hPos : 0 < b) (hb : b + 1 < 2 ^ 90) : p.Coprime b :=
    hpPrime.coprime_iff_not_dvd.mpr (fun h => (hBelow hb).not_ge (Nat.le_of_dvd hPos h))
  have hG : p.Coprime smallPrimeProduct :=
    (hCoprime (b := 32589158477190044730) (by decide) (by decide +kernel)).mul_right
      (hCoprime (b := 70746471270782959) (by decide) (by decide +kernel))
  have hBits : p - 1 < 2 ^ 150 := ((Nat.sub_le p 1).trans hpHi).trans_lt (by decide +kernel)
  simp only [highSmallPrimeTests, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hG, fermat_test_of_prime hpPrime (by decide) (hBelow (by decide +kernel)) hBits⟩,
    fermat_test_of_prime hpPrime (by decide) (hBelow (by decide +kernel)) hBits⟩

private def highSmallCandidateCheck (a p : ℕ) : Bool :=
  if p ≤ 10 ^ 45 ∧ p % 3 = 1 then
    !highSmallPrimeTests p ||
      (highSmallExteriorCatalog.contains p && (if 94 ≤ a then highSmallExteriorCatalogAtLeast94.contains p else true))
  else true

/-- Each row fixes the multiplier and the exponent of eleven. -/
def highSmallExteriorRows : List (ℕ × ℕ) :=
  highSmallCoreMultipliers.flatMap fun A => (List.range 18).map fun j => (A, j)

def highSmallExteriorRowCheck (row : ℕ × ℕ) : Bool :=
  let base := 11 ^ row.2 * row.1
  let upper := min 149 (((10 : ℕ) ^ 45 + 1) / base).log2
  (List.range' 90 (upper + 1 - 90)).all fun a => highSmallCandidateCheck a (2 ^ a * base - 1)

def highSmallExteriorRowSlice (start len : ℕ) : Bool :=
  ((highSmallExteriorRows.drop start).take len).all highSmallExteriorRowCheck

theorem join_high_small_exterior_row_slices {i n m : ℕ}
    (hLeft : highSmallExteriorRowSlice i n = true)
    (hRight : highSmallExteriorRowSlice (i + n) m = true) :
    highSmallExteriorRowSlice i (n + m) = true := by
  unfold highSmallExteriorRowSlice at *
  simp only [List.take_add, List.all_append, List.drop_drop, hLeft, hRight, Bool.and_self]

theorem high_small_exterior_rows_of_full_slice {n : ℕ} (hLength : highSmallExteriorRows.length = n)
    (hSlice : highSmallExteriorRowSlice 0 n = true) :
    highSmallExteriorRows.all highSmallExteriorRowCheck = true := by
  simpa only [highSmallExteriorRowSlice, List.drop_zero, ← hLength, List.take_length] using hSlice

/-- A prime of the required successor shape occurs in the checked lists. -/
theorem small_high_exterior_mem_catalog_of_checks {p a j A : ℕ}
    (hCheck : highSmallExteriorRows.all highSmallExteriorRowCheck = true)
    (hPrime : p.Prime) (hpHi : p ≤ 10 ^ 45) (hpMod : p % 3 = 1)
    (ha : 90 ≤ a) (haHi : a ≤ 149) (hj : j ≤ 17) (hA : A ∈ highSmallCoreMultipliers)
    (hEq : p + 1 = 2 ^ a * 11 ^ j * A) :
    p ∈ highSmallExteriorCatalog ∧ (94 ≤ a → p ∈ highSmallExteriorCatalogAtLeast94) := by
  let base := 11 ^ j * A
  have hPower : p + 1 = 2 ^ a * base := by simpa only [base, Nat.mul_assoc] using hEq
  have hBase : 0 < base := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero p (by simpa only [hZero, Nat.mul_zero] using hPower)
  have hLower : (2 : ℕ) ^ 90 ≤ p + 1 := calc
    _ ≤ 2 ^ a := Nat.pow_le_pow_right Nat.zero_lt_two ha
    _ ≤ 2 ^ a * base := Nat.le_mul_of_pos_right _ hBase
    _ = p + 1 := hPower.symm
  have hPowCap : (2 : ℕ) ^ a ≤ (10 ^ 45 + 1) / base :=
    (Nat.le_div_iff_mul_le hBase).mpr (hPower ▸ Nat.succ_le_succ hpHi)
  have hDivPos : 0 < ((10 : ℕ) ^ 45 + 1) / base := (Nat.pow_pos Nat.zero_lt_two).trans_le hPowCap
  have haLog : a ≤ (((10 : ℕ) ^ 45 + 1) / base).log2 := (Nat.le_log2 hDivPos.ne').mpr hPowCap
  let upper := min 149 (((10 : ℕ) ^ 45 + 1) / base).log2
  have haUpper : a ≤ upper := le_min haHi haLog
  have haMem : a ∈ List.range' 90 (upper + 1 - 90) :=
    List.mem_range'_1.mpr ⟨ha, by omega⟩
  have hRow : (A, j) ∈ highSmallExteriorRows :=
    List.mem_flatMap.mpr ⟨A, hA, List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩⟩
  have hRowChecked := List.all_eq_true.mp hCheck (A, j) hRow
  have hEntry := List.all_eq_true.mp hRowChecked a haMem
  change highSmallCandidateCheck a (2 ^ a * base - 1) = true at hEntry
  rw [← hPower, Nat.add_sub_cancel] at hEntry
  have hEligible : p ≤ (10 : ℕ) ^ 45 ∧ p % 3 = 1 := ⟨hpHi, hpMod⟩
  simp only [highSmallCandidateCheck, if_pos hEligible,
    high_small_prime_tests_of_prime hPrime hLower hpHi, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hEntry
  refine ⟨List.contains_iff_mem.mp hEntry.1, fun ha94 => List.contains_iff_mem.mp ?_⟩
  simpa only [if_pos ha94] using hEntry.2

#print axioms high_small_exterior_catalog_card
#print axioms high_small_exterior_catalog_at_least_94_card
#print axioms small_high_exterior_mem_catalog_of_checks

end OMA.Erdos1052Z11HighSmallExteriorCatalog
