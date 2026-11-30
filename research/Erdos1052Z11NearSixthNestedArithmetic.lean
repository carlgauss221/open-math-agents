import Erdos1052Z11NearNineBinaryIndexCatalogs
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NearSixthNestedArithmetic

open OMA.Erdos1052Z11NearNineBinaryIndexCatalogs (nearSingleSophieNineBinaryIndexList)

private def exteriorFloor : ℕ := 58922351164924629223
private def fifthCutoff : ℕ := 22 * 10 ^ 26
private def sixthCutoff : ℕ := 10 ^ 29

private structure IndexRow where
  index : ℕ
  slots : ℕ
  packed : ℕ
  inverses : List ℕ

/-- The four-bit value indexed by a successor residue. A nonzero value
represents the exponent plus one. The numeric check below still verifies
the order, so a residue that happens to share a slot is harmless. -/
private def exponentTag (row : IndexRow) (t : ℕ) : ℕ :=
  (row.packed >>> (4 * (t % row.index % row.slots))) % 16

/-- Each row packs the nine inverse residues of powers of eleven into
distinct slots. Both the modular inverses and slot assignments are checked. -/
private def indexRows : List IndexRow :=
  [ ⟨2557, 17, 7567314239044454160,
      [1, 465, 1437, 828, 1470, 831, 308, 28, 235]⟩,
    ⟨2591, 25, 79789196936377396940570640,
      [1, 2120, 1606, 146, 1191, 1286, 588, 289, 1204]⟩,
    ⟨2657, 21, 5766331797789446160,
      [1, 2174, 2130, 2126, 1401, 852, 319, 29, 1935]⟩,
    ⟨2659, 13, 973617649762320,
      [1, 967, 1780, 887, 1531, 2073, 2364, 1907, 1382]⟩,
    ⟨2897, 16, 10392091350366450960,
      [1, 2107, 1245, 1430, 130, 1592, 2515, 492, 2415]⟩,
    ⟨2971, 22, 7254145236860574010703895,
      [1, 2701, 1596, 2846, 1069, 2528, 770, 70, 1897]⟩,
    ⟨3011, 12, 53281374347280,
      [1, 1095, 647, 880, 80, 281, 573, 1147, 378]⟩,
    ⟨3041, 29, 984964671138820855287321861292560,
      [1, 553, 1709, 2367, 1321, 673, 1167, 659, 2548]⟩,
    ⟨3083, 23, 158402343906871117032587280,
      [1, 1962, 1860, 2131, 474, 2005, 2985, 1953, 2700]⟩ ]

private theorem index_rows_cover :
    indexRows.map IndexRow.index = nearSingleSophieNineBinaryIndexList := by
  decide +kernel

private def checksInverse (row : IndexRow) (k : ℕ) : Bool :=
  let r := row.inverses[k]!
  decide ((11 ^ k * r) % row.index = 1 % row.index) &&
    decide (exponentTag row r = k + 1)

private theorem inverse_rows_checked :
    indexRows.all (fun row => (List.range 9).all (checksInverse row)) = true := by
  decide +kernel

private theorem mod_eq_inverse_of_order {t s k r : ℕ} (ht : 0 < t)
    (hInv : Nat.ModEq s (11 ^ k * r) 1)
    (hOrder : (4 * s) ∣ (2 * 11 ^ k * t - 1) - 1) :
    Nat.ModEq s t r := by
  let n := 11 ^ k * t
  have hn : 0 < n := Nat.mul_pos (Nat.pow_pos (by decide)) ht
  have hEven : (2 * 11 ^ k * t - 1) - 1 = 2 * (n - 1) := by
    rw [Nat.mul_assoc]
    change 2 * n - 1 - 1 = 2 * (n - 1)
    omega
  rw [hEven] at hOrder
  have hTwoS : 2 * s ∣ 4 * s := ⟨2, by omega⟩
  have hDiv : s ∣ n - 1 := Nat.dvd_of_mul_dvd_mul_left (by decide) (hTwoS.trans hOrder)
  have hN : Nat.ModEq s n 1 := by
    simpa only [Nat.zero_add, Nat.sub_add_cancel hn] using hDiv.modEq_zero_nat.add_right 1
  calc
    t = 1 * t := (Nat.one_mul t).symm
    _ ≡ (11 ^ k * r) * t [MOD s] := hInv.symm.mul_right t
    _ = r * n := by rw [show n = 11 ^ k * t by rfl, Nat.mul_comm (11 ^ k) r, Nat.mul_assoc]
    _ ≡ r * 1 [MOD s] := hN.mul_left r
    _ = r := Nat.mul_one r

private theorem tag_of_order {row : IndexRow} {t k : ℕ} (hRow : row ∈ indexRows)
    (ht : 0 < t) (hk : k ≤ 8)
    (hOrder : (4 * row.index) ∣ (2 * 11 ^ k * t - 1) - 1) :
    exponentTag row t = k + 1 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp inverse_rows_checked row hRow) k
    (List.mem_range.mpr (by omega : k < 9))
  obtain ⟨hInv, hTag⟩ := Bool.and_eq_true_iff.mp h
  have hEq : t % row.index = row.inverses[k]! % row.index :=
    mod_eq_inverse_of_order ht (of_decide_eq_true hInv) hOrder
  unfold exponentTag
  rw [hEq]
  exact of_decide_eq_true hTag

private def fifthCandidate (a j d : ℕ) : ℕ :=
  2 ^ a * (11 ^ j * d) - 1

private def sixthCandidate (k t : ℕ) : ℕ :=
  2 * 11 ^ k * t - 1

/-- Binary exponents that can fit the fifth exterior interval. -/
private def fifthExponents (base : ℕ) : List ℕ :=
  let lower := max 1 (exteriorFloor / base).log2
  let upper := min 25 (fifthCutoff / base).log2
  List.range' lower (upper + 1 - lower)

private theorem fifth_exponent_mem {base a : ℕ}
    (ha : 1 ≤ a) (haMax : a ≤ 25)
    (hLo : exteriorFloor ≤ 2 ^ a * base - 1)
    (hHi : 2 ^ a * base - 1 < fifthCutoff) :
    a ∈ fifthExponents base := by
  have hBase : 0 < base := by
    by_contra! hz
    have hEq : base = 0 := by omega
    simp [hEq, exteriorFloor] at hLo
  have hFloorProd : exteriorFloor ≤ 2 ^ a * base := le_trans hLo (Nat.sub_le _ _)
  have hFloorDiv : exteriorFloor / base ≤ 2 ^ a :=
    Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm base] using hFloorProd)
  have hFloorLog : (exteriorFloor / base).log2 ≤ a := by
    by_cases hZero : exteriorFloor / base = 0
    · simp [hZero]
    · exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
        ((Nat.log2_self_le hZero).trans hFloorDiv)
  have hCap : 2 ^ a * base ≤ fifthCutoff := by omega
  have hPowCap : 2 ^ a ≤ fifthCutoff / base := (Nat.le_div_iff_mul_le hBase).mpr hCap
  have hCapNe : fifthCutoff / base ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide)) hPowCap)
  have hLower := max_le ha hFloorLog
  have hUpper := le_min haMax ((Nat.le_log2 hCapNe).mpr hPowCap)
  simp only [fifthExponents, List.mem_range'_1]
  exact ⟨hLower, by omega⟩

private def passesSixthOrder (t : ℕ) (row : IndexRow) : Bool :=
  let tag := exponentTag row t
  if tag = 0 then true else
    let u := sixthCandidate (tag - 1) t
    if exteriorFloor ≤ u ∧ u < sixthCutoff ∧ (u - 1) % (4 * row.index) = 0 then
      decide ((2 ^ (2 * row.index) + 1) % u ≠ 0)
    else true

def nestedListCheck (ds : List ℕ) : Bool :=
  ds.all fun d => (List.range 8).all fun j => (fifthExponents (11 ^ j * d)).all fun a =>
    let t := fifthCandidate a j d
    if exteriorFloor ≤ t then indexRows.all (passesSixthOrder t) else true

theorem nested_list_check_of_chunks {ds : List ℕ} {chunks : List (List ℕ)}
    (hCover : chunks.flatten = ds)
    (hChecks : chunks.all nestedListCheck = true) : nestedListCheck ds = true := by
  rw [← hCover]
  unfold nestedListCheck
  rw [List.all_flatten]
  exact hChecks

theorem result_of_nested_list_check {ds : List ℕ} {s d a j k : ℕ}
    (hCheck : nestedListCheck ds = true)
    (hs : s ∈ nearSingleSophieNineBinaryIndexList) (hd : d ∈ ds)
    (ha : 1 ≤ a) (haMax : a ≤ 25) (hj : j ≤ 7) (hk : k ≤ 8)
    (hLoT : 58922351164924629223 ≤ 2 ^ a * 11 ^ j * d - 1)
    (hHiT : 2 ^ a * 11 ^ j * d - 1 < 22 * 10 ^ 26)
    (hLoU : 58922351164924629223 ≤ 2 * 11 ^ k * (2 ^ a * 11 ^ j * d - 1) - 1)
    (hHiU : 2 * 11 ^ k * (2 ^ a * 11 ^ j * d - 1) - 1 < 10 ^ 29)
    (hOrder : (4 * s) ∣ (2 * 11 ^ k * (2 ^ a * 11 ^ j * d - 1) - 1) - 1) :
    ¬ (2 * 11 ^ k * (2 ^ a * 11 ^ j * d - 1) - 1) ∣ 2 ^ (2 * s) + 1 := by
  let t := fifthCandidate a j d
  let u := sixthCandidate k t
  rw [← index_rows_cover] at hs
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hs
  have hLoT' : exteriorFloor ≤ t := by
    simpa only [t, fifthCandidate, exteriorFloor, Nat.mul_assoc] using hLoT
  have hHiT' : t < fifthCutoff := by
    simpa only [t, fifthCandidate, fifthCutoff, Nat.mul_assoc] using hHiT
  have hLoU' : exteriorFloor ≤ u := by
    simpa only [u, t, fifthCandidate, sixthCandidate, exteriorFloor, Nat.mul_assoc] using hLoU
  have hHiU' : u < sixthCutoff := by
    simpa only [u, t, fifthCandidate, sixthCandidate, sixthCutoff, Nat.mul_assoc] using hHiU
  have hOrder' : (4 * row.index) ∣ u - 1 := by
    simpa only [u, t, fifthCandidate, sixthCandidate, Nat.mul_assoc] using hOrder
  have hTPos : 0 < t := (by decide : 0 < exteriorFloor).trans_le hLoT'
  have hTag : exponentTag row t = k + 1 := tag_of_order hRow hTPos hk hOrder'
  have hT := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hCheck d hd) j
      (List.mem_range.mpr (by omega : j < 8))) a
    (fifth_exponent_mem ha haMax hLoT' hHiT')
  rw [if_pos hLoT'] at hT
  have hPass := List.all_eq_true.mp hT row hRow
  unfold passesSixthOrder at hPass
  rw [hTag, if_neg (by omega : ¬ k + 1 = 0), Nat.add_sub_cancel,
    if_pos ⟨hLoU', hHiU', Nat.dvd_iff_mod_eq_zero.mp hOrder'⟩] at hPass
  have hRem := of_decide_eq_true hPass
  simpa only [Nat.dvd_iff_mod_eq_zero, u, t, fifthCandidate, sixthCandidate, Nat.mul_assoc] using hRem

end OMA.Erdos1052Z11NearSixthNestedArithmetic
