import Erdos1052Z11FarTwoBinaryIndexCatalogs
import Erdos1052Z11NearSixthNestedArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSmallBinaryCoreOrderArithmetic

open OMA.Erdos1052Z11FarTwoBinaryIndexCatalogs (farSingleSophieTwoBinaryIndexList)
open private mod_eq_inverse_of_order from Erdos1052Z11NearSixthNestedArithmetic

private def exteriorFloor : ℕ := 58922351164924629223
private def exteriorCutoff : ℕ := 10 ^ 45

private structure IndexRow where
  index : ℕ
  period : ℕ
  slots : ℕ
  packed : ℕ
  inverses : List ℕ

/-- A nonzero tag is the first exponent associated with this slot, plus one.
For the index 2591, its repeat after 37 steps must also be checked. -/
private def exponentTag (row : IndexRow) (M : ℕ) : ℕ :=
  (row.packed >>> (6 * (M % row.index % row.slots))) % 64

private def indexRows : List IndexRow :=
  [ ⟨2557, 43, 212,
      47329795937295801668359056487691678593766173414800941275230477485832926313640373197160632785938713583333978811812338183852333076773539154747498039846230832299675592023488857935600905879385863859977508978949112974313751414151611207409472978900403713027814676497861957757548426382960142470257207868169855264486738338829836800763130653479695353328040959359275796985420731121728,
      [1, 465, 1437, 828, 1470, 831, 308, 28, 235, 1881, 171, 248, 255, 953,
       784, 1466, 1528, 2231, 1830, 2026, 1114, 1496, 136, 1872, 1100, 100, 474, 508,
       976, 1251, 1276, 116, 243, 487, 1439, 1758, 1787, 2487, 691, 1690, 851, 1937,
       641]⟩,
    ⟨2591, 37, 101,
      8299031137770478138708097657344908066549911678710131005512229968269632952694529103596064080329268045970324408617482952317029976558232411955518744260960749216408798863302509819912256,
      [1, 2120, 1606, 146, 1191, 1286, 588, 289, 1204, 345, 738, 2187, 1141, 1517,
       609, 762, 1247, 820, 2430, 692, 534, 2404, 2574, 234, 1199, 109, 481, 1457,
       368, 269, 260, 1908, 409, 1686, 1331, 121, 11, 1, 2120, 1606, 146, 1191,
       1286]⟩ ]

private theorem index_rows_cover :
    indexRows.map IndexRow.index = farSingleSophieTwoBinaryIndexList := by
  decide +kernel

private def inverseCheck (row : IndexRow) (j : ℕ) : Bool :=
  let r := row.inverses[j]!
  let tag := exponentTag row r
  decide ((11 ^ j * r) % row.index = 1 % row.index) &&
    decide (0 < tag ∧ (j = tag - 1 ∨ j = tag - 1 + row.period))

private theorem inverse_rows_checked :
    indexRows.all (fun row => (List.range 43).all (inverseCheck row)) = true := by
  decide +kernel

private theorem exponent_cases_of_order {row : IndexRow} {M j : ℕ}
    (hRow : row ∈ indexRows) (hM : 0 < M) (hj : j ≤ 42)
    (hOrder : (4 * row.index) ∣ (2 * 11 ^ j * M - 1) - 1) :
    0 < exponentTag row M ∧
      (j = exponentTag row M - 1 ∨ j = exponentTag row M - 1 + row.period) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp inverse_rows_checked row hRow) j
    (List.mem_range.mpr (by omega : j < 43))
  obtain ⟨hInverse, hCases⟩ := Bool.and_eq_true_iff.mp h
  have hResidue : M % row.index = row.inverses[j]! % row.index :=
    mod_eq_inverse_of_order hM (of_decide_eq_true hInverse) hOrder
  have hTag : exponentTag row M = exponentTag row row.inverses[j]! := by
    unfold exponentTag
    rw [hResidue]
  rw [hTag]
  exact of_decide_eq_true hCases

private def coreCandidate (M j : ℕ) : ℕ := 2 * 11 ^ j * M - 1

private def checkAtExponent (M j s : ℕ) : Bool :=
  if j ≤ 42 then
    let x := coreCandidate M j
    if exteriorFloor ≤ x ∧ x < exteriorCutoff ∧ (x - 1) % (4 * s) = 0 then
      decide ((2 ^ (2 * s) + 1) % x ≠ 0)
    else true
  else true

private def checkIndex (M : ℕ) (row : IndexRow) : Bool :=
  let tag := exponentTag row M
  if tag = 0 then true else
    checkAtExponent M (tag - 1) row.index &&
      checkAtExponent M (tag - 1 + row.period) row.index

def smallCoreListCheck (Ms : List ℕ) : Bool :=
  Ms.all fun M => indexRows.all (checkIndex M)

theorem small_core_list_check_append {xs ys : List ℕ}
    (hx : smallCoreListCheck xs = true) (hy : smallCoreListCheck ys = true) :
    smallCoreListCheck (xs ++ ys) = true := by
  unfold smallCoreListCheck at *
  rw [List.all_append, hx, hy]
  rfl

theorem result_of_small_core_list_check {Ms : List ℕ} {s M j : ℕ}
    (hCheck : smallCoreListCheck Ms = true)
    (hs : s ∈ farSingleSophieTwoBinaryIndexList) (hM : M ∈ Ms) (hj : j ≤ 42)
    (hLo : 58922351164924629223 ≤ 2 * 11 ^ j * M - 1)
    (hHi : 2 * 11 ^ j * M - 1 < 10 ^ 45)
    (hOrder : (4 * s) ∣ (2 * 11 ^ j * M - 1) - 1) :
    ¬ (2 * 11 ^ j * M - 1) ∣ 2 ^ (2 * s) + 1 := by
  rw [← index_rows_cover] at hs
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hs
  have hMPos : 0 < M := by
    by_contra! h
    have hZero : M = 0 := by omega
    simp [hZero] at hLo
  obtain ⟨hTag, hExp⟩ := exponent_cases_of_order hRow hMPos hj hOrder
  have h := List.all_eq_true.mp (List.all_eq_true.mp hCheck M hM) row hRow
  unfold checkIndex at h
  rw [if_neg (Nat.ne_of_gt hTag)] at h
  obtain ⟨hFirst, hSecond⟩ := Bool.and_eq_true_iff.mp h
  have hAt : checkAtExponent M j row.index = true := by
    rcases hExp with hExp | hExp
    · rw [hExp]
      exact hFirst
    · rw [hExp]
      exact hSecond
  have hLo' : exteriorFloor ≤ coreCandidate M j := hLo
  have hHi' : coreCandidate M j < exteriorCutoff := hHi
  have hOrder' : (coreCandidate M j - 1) % (4 * row.index) = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp hOrder
  unfold checkAtExponent at hAt
  rw [if_pos hj, if_pos ⟨hLo', hHi', hOrder'⟩] at hAt
  have hRem := of_decide_eq_true hAt
  simpa only [Nat.dvd_iff_mod_eq_zero, coreCandidate] using hRem

end OMA.Erdos1052Z11FarSmallBinaryCoreOrderArithmetic
