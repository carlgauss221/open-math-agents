import Erdos1052H2Z23After797372287Balance

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)


private def allowedOdd : Finset ℕ := {8461, 16927, 1685503, 138657247, 198531583}
private def assignedOdd : Finset ℕ := {3, 7, 13, 103, 367, 733, 823, 4231, 8191, 194671, 524287, 6229471}
private def smallCandidates : Finset ℕ :=
  {283904049151, 435791911843, 586797469303, 1168953960703, 2425276726783, 2505063313657, 2505951528991}

private def cofactorChoice : Fin 10 → ℕ := ![1, 8461, 16927, 1685503, 138657247, 143219347, 198531583, 14261040883, 28530509281, 1173178966867]

-- Record a proper divisor for each candidate omitted from the small candidate set.
private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 1 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 2 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 3 => #[0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14633]
  | 4 => #[0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 5 => #[0, 0, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 6 => #[0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 7 => #[0, 0, 0, 0, 0, 0, 0, 119233, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 71, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 8 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 9 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 10 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 11 => #[0, 0, 0, 0, 5, 5, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26161]
  | 12 => #[0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134047, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 13 => #[0, 0, 0, 0, 5711, 11, 5, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17]
  | 14 => #[0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 359, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 15 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 317]
  | 16 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 17 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102931, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 18 => #[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 233]
  | 19 => #[0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11]
  | 20 => #[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 21 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103]
  | 22 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 23 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 24 => #[0, 0, 3]
  | 25 => #[0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 26 => #[0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 107]
  | 27 => #[0, 659, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 28 => #[0, 3]
  | 29 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31]
  | 30 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 31 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 32 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 34 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19]
  | 35 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 36 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29]
  | 38 => #[3]
  | 39 => #[7]
  | 40 => #[3]
  | 41 => #[13367]
  | _ => #[]

private def checkedCell (i : Fin 42) (j : Fin 10) (r : Fin 10) : Bool :=
  let p := 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactorChoice r - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 10 + (r : ℕ)) 0
  if 221348370248 ≤ p ∧ p < 3000000000000 ∧ p ∉ smallCandidates then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private def checkedRow (i : Fin 42) : Bool :=
  if 0 < (i : ℕ) then
    (List.finRange 10).all (fun j => (List.finRange 10).all (fun r => checkedCell i j r))
  else true

section

set_option maxRecDepth 16384

private theorem checked_row_0 : checkedRow ⟨0, by decide⟩ = true := rfl
private theorem checked_row_1 : checkedRow ⟨1, by decide⟩ = true := rfl
private theorem checked_row_2 : checkedRow ⟨2, by decide⟩ = true := rfl
private theorem checked_row_3 : checkedRow ⟨3, by decide⟩ = true := rfl
private theorem checked_row_4 : checkedRow ⟨4, by decide⟩ = true := rfl
private theorem checked_row_5 : checkedRow ⟨5, by decide⟩ = true := rfl
private theorem checked_row_6 : checkedRow ⟨6, by decide⟩ = true := rfl
private theorem checked_row_7 : checkedRow ⟨7, by decide⟩ = true := rfl
private theorem checked_row_8 : checkedRow ⟨8, by decide⟩ = true := rfl
private theorem checked_row_9 : checkedRow ⟨9, by decide⟩ = true := rfl
private theorem checked_row_10 : checkedRow ⟨10, by decide⟩ = true := rfl
private theorem checked_row_11 : checkedRow ⟨11, by decide⟩ = true := rfl
private theorem checked_row_12 : checkedRow ⟨12, by decide⟩ = true := rfl
private theorem checked_row_13 : checkedRow ⟨13, by decide⟩ = true := rfl
private theorem checked_row_14 : checkedRow ⟨14, by decide⟩ = true := rfl
private theorem checked_row_15 : checkedRow ⟨15, by decide⟩ = true := rfl
private theorem checked_row_16 : checkedRow ⟨16, by decide⟩ = true := rfl
private theorem checked_row_17 : checkedRow ⟨17, by decide⟩ = true := rfl
private theorem checked_row_18 : checkedRow ⟨18, by decide⟩ = true := rfl
private theorem checked_row_19 : checkedRow ⟨19, by decide⟩ = true := rfl
private theorem checked_row_20 : checkedRow ⟨20, by decide⟩ = true := rfl
private theorem checked_row_21 : checkedRow ⟨21, by decide⟩ = true := rfl
private theorem checked_row_22 : checkedRow ⟨22, by decide⟩ = true := rfl
private theorem checked_row_23 : checkedRow ⟨23, by decide⟩ = true := rfl
private theorem checked_row_24 : checkedRow ⟨24, by decide⟩ = true := rfl
private theorem checked_row_25 : checkedRow ⟨25, by decide⟩ = true := rfl
private theorem checked_row_26 : checkedRow ⟨26, by decide⟩ = true := rfl
private theorem checked_row_27 : checkedRow ⟨27, by decide⟩ = true := rfl
private theorem checked_row_28 : checkedRow ⟨28, by decide⟩ = true := rfl
private theorem checked_row_29 : checkedRow ⟨29, by decide⟩ = true := rfl
private theorem checked_row_30 : checkedRow ⟨30, by decide⟩ = true := rfl
private theorem checked_row_31 : checkedRow ⟨31, by decide⟩ = true := rfl
private theorem checked_row_32 : checkedRow ⟨32, by decide⟩ = true := rfl
private theorem checked_row_33 : checkedRow ⟨33, by decide⟩ = true := rfl
private theorem checked_row_34 : checkedRow ⟨34, by decide⟩ = true := rfl
private theorem checked_row_35 : checkedRow ⟨35, by decide⟩ = true := rfl
private theorem checked_row_36 : checkedRow ⟨36, by decide⟩ = true := rfl
private theorem checked_row_37 : checkedRow ⟨37, by decide⟩ = true := rfl
private theorem checked_row_38 : checkedRow ⟨38, by decide⟩ = true := rfl
private theorem checked_row_39 : checkedRow ⟨39, by decide⟩ = true := rfl
private theorem checked_row_40 : checkedRow ⟨40, by decide⟩ = true := rfl
private theorem checked_row_41 : checkedRow ⟨41, by decide⟩ = true := rfl

private theorem checked_rows (i : Fin 42) : checkedRow i = true := by
  fin_cases i
  · exact checked_row_0
  · exact checked_row_1
  · exact checked_row_2
  · exact checked_row_3
  · exact checked_row_4
  · exact checked_row_5
  · exact checked_row_6
  · exact checked_row_7
  · exact checked_row_8
  · exact checked_row_9
  · exact checked_row_10
  · exact checked_row_11
  · exact checked_row_12
  · exact checked_row_13
  · exact checked_row_14
  · exact checked_row_15
  · exact checked_row_16
  · exact checked_row_17
  · exact checked_row_18
  · exact checked_row_19
  · exact checked_row_20
  · exact checked_row_21
  · exact checked_row_22
  · exact checked_row_23
  · exact checked_row_24
  · exact checked_row_25
  · exact checked_row_26
  · exact checked_row_27
  · exact checked_row_28
  · exact checked_row_29
  · exact checked_row_30
  · exact checked_row_31
  · exact checked_row_32
  · exact checked_row_33
  · exact checked_row_34
  · exact checked_row_35
  · exact checked_row_36
  · exact checked_row_37
  · exact checked_row_38
  · exact checked_row_39
  · exact checked_row_40
  · exact checked_row_41

end

private theorem checked_composite
    (i : Fin 42) (j : Fin 10) (r : Fin 10) (hi : 0 < (i : ℕ))
    {p : ℕ} (heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactorChoice r = p + 1)
    (hlo : 221348370248 ≤ p) (hhi : p < 3000000000000) (hn : p ∉ smallCandidates) : ¬ p.Prime := by
  have ht := checked_rows i
  simp only [checkedRow, if_pos hi, List.all_eq_true] at ht
  have hcell := ht j (by simp) r (by simp)
  have bd : 221348370248 ≤ p ∧ p < 3000000000000 ∧ p ∉ smallCandidates := ⟨hlo, hhi, hn⟩
  have hcomposite : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 10 + (r : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, heq, Nat.add_sub_cancel, if_pos bd] using hcell
  obtain ⟨d, h1, h2, hd⟩ := hcomposite
  exact Nat.not_prime_of_dvd_of_lt hd h1 h2

private theorem prod_factorization_of_subset {k : ℕ} (hk : k ≠ 0)
    {S : Finset ℕ} (hs : k.primeFactors ⊆ S) :
    ∏ r ∈ S, r ^ k.factorization r = k := by
  rw [← Finset.prod_subset hs]
  · exact prod_primeFactors_pow_self hk
  · intro r _ hr
    have h0 : k.factorization r = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa using hr
    rw [h0, pow_zero]

set_option maxRecDepth 32768 in
private theorem checked_cofactors : ∀ D ∈ allowedOdd.powerset,
    ∏ c ∈ D, c < 1500000000001 → ∃ a : Fin 10, cofactorChoice a = ∏ c ∈ D, c := by
  decide

private theorem twice_le_succ_of_odd_dvd {p r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (h2 : 2 ∣ p + 1) (hd : r ∣ p + 1) :
    2 * r ≤ p + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hrn2 : ¬ 2 ∣ r :=
    fun h => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
  have hk2 := (Nat.prime_two.dvd_mul.mp (hk ▸ h2)).resolve_left hrn2
  have hkpos : 0 < k := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hk
  have hmul := Nat.mul_le_mul_left r (Nat.le_of_dvd hkpos hk2)
  simpa only [hk, Nat.mul_comm] using hmul

set_option maxHeartbeats 3200000 in
private theorem small_prime_within_core_factors {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (heEven : 2 ∣ e) (hCore : coreWith797372287 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ coreWith797372287) (hLow : 221348370248 ≤ p) (hHigh : p < 3000000000000)
    (hCoreFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 23 → r ∣ p + 1 → r ∈ coreWith797372287) :
    p ∈ smallCandidates := by
  classical
  by_contra hn
  have hCore198 : core198 ⊆ P := (by decide : core198 ⊆ coreWith797372287).trans hCore
  have h797 : 797372287 ∈ P := hCore (by decide)
  have h2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear * - ho
    omega
  have hpos : 0 < p + 1 := Nat.succ_pos p
  have hp1 : p + 1 ≠ 0 := Nat.ne_of_gt hpos
  have hz : Nat.Prime 23 := by norm_num
  have hctx : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hctx E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hgeometry : ∀ r ∈ coreWith797372287, r ∈ allowedOdd ∨ r ∈ assignedOdd ∨
      r = 5 ∨ r = 16777183 ∨ r = 797372287 := by decide
  have hprovide : ∀ r ∈ assignedOdd, ∃ s ∈ coreWith797372287, r ∣ s + 1 := by decide
  let D := (p + 1).primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 23)
  have hD : D ⊆ allowedOdd := by
    intro r hrD
    obtain ⟨hrF, hr2, hr23⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hd, _⟩ := Nat.mem_primeFactors.mp hrF
    have hrC := hCoreFactors r hr hr2 hr23 hd
    rcases hgeometry r hrC with hR | hR | rfl | rfl | rfl
    · exact hR
    · obtain ⟨s, hs, hsd⟩ := hprovide r hR
      have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hCore hs) hd hsd
      exact (hout (heq ▸ hs)).elim
    · exact (h5no p hp hd).elim
    · exact ((not_lt_of_ge (supplier_16777183_ge_104507354603887_with_797372287 hP E hm heEven hCore hp hd))
        (hHigh.trans (by decide))).elim
    · exact ((not_lt_of_ge (supplier_797372287_ge_300475393654783 hP E hm hCore198 h797 hp hd))
        (hHigh.trans (by decide))).elim
  have hsub : (p + 1).primeFactors ⊆ insert 2 (insert 23 D) := by
    intro q hq
    by_cases hq2 : q = 2
    · simp [hq2]
    by_cases hq23 : q = 23
    · simp [hq23]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_filter.mpr ⟨hq, hq2, hq23⟩))))
  have heach : ∀ c ∈ D, (p + 1).factorization c = 1 := by
    intro c hc
    obtain ⟨hcF, hc2, hc23⟩ := Finset.mem_filter.mp hc
    obtain ⟨hcP, hcD, _⟩ := Nat.mem_primeFactors.mp hcF
    have hge : 1 ≤ (p + 1).factorization c :=
      (hcP.pow_dvd_iff_le_factorization hp1).mp (by simpa using hcD)
    have hlt : (p + 1).factorization c < 2 := by
      by_contra! h
      have hdiv := (hcP.pow_dvd_iff_le_factorization hp1).mpr h
      exact F6 c hcP hc2 (Finset.notMem_singleton.mpr hc23) p hp
        (by simpa only [pow_two] using hdiv)
    clear * - hge hlt
    omega
  have h2D : 2 ∉ insert 23 D := by simp [D]
  have h23D : 23 ∉ D := by simp [D]
  have hprod := prod_factorization_of_subset hp1 hsub
  rw [Finset.prod_insert h2D, Finset.prod_insert h23D, ← mul_assoc] at hprod
  have hpow : ∏ c ∈ D, c ^ (p + 1).factorization c = ∏ c ∈ D, c := by
    apply Finset.prod_congr rfl
    intro c hc
    simp only [heach c hc, pow_one]
  rw [hpow] at hprod
  have h2lat : 1 ≤ (p + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp1).mp (by simpa using h2)
  have htwo : 2 ≤ 2 ^ (p + 1).factorization 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h2lat
  have h23ge : 1 ≤ 23 ^ (p + 1).factorization 23 := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hbound : 2 * (∏ c ∈ D, c) ≤ p + 1 := by
    rw [← hprod]
    exact Nat.mul_le_mul (by simpa only [Nat.mul_one] using Nat.mul_le_mul htwo h23ge) le_rfl
  have hdBound : ∏ c ∈ D, c < 1500000000001 := by
    clear * - hbound hHigh
    omega
  obtain ⟨a, ha⟩ := checked_cofactors D (Finset.mem_powerset.mpr hD) hdBound
  have factor_exp_lt {r j : ℕ} (hr : r.Prime) (hlim : 3000000000000 < r ^ j) :
      (p + 1).factorization r < j := by
    by_contra! hj
    have hdv : r ^ j ∣ p + 1 := (hr.pow_dvd_iff_le_factorization hp1).mpr hj
    have hle := Nat.le_of_dvd hpos hdv
    clear * - hle hlim hHigh
    omega
  let i : Fin 42 := ⟨(p + 1).factorization 2, factor_exp_lt Nat.prime_two (by decide)⟩
  let j : Fin 10 := ⟨(p + 1).factorization 23, factor_exp_lt hz (by decide)⟩
  have heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactorChoice a = p + 1 := by
    simpa only [i, j, ha] using hprod
  exact checked_composite i j a h2lat heq hLow hHigh hn (hP p hp).1

/-- In this branch the least additional simple prime has only seven possibilities. -/
theorem least_additional_prime_cases_of_797372287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith797372287 ⊆ P) :
    ∃ p ∈ P, p ∉ coreWith797372287 ∧ p ∈ ({283904049151, 435791911843, 586797469303, 1168953960703, 2425276726783, 2505063313657, 2505951528991} : Finset ℕ) ∧
      ∀ q ∈ P, q ∉ coreWith797372287 → p ≤ q := by
  classical
  have hCore198 : core198 ⊆ P := (by decide : core198 ⊆ coreWith797372287).trans hCore
  have h797 : 797372287 ∈ P := hCore (by decide)
  let R := P.filter (fun p => p ∉ coreWith797372287)
  obtain ⟨q, hq, hqout, hqhi⟩ :=
    exists_additional_prime_below_3000000000000_of_797372287 hP E hm he heEven hCore
  have hqR : q ∈ R := Finset.mem_filter.mpr ⟨hq, hqout⟩
  have hne : R.Nonempty := ⟨q, hqR⟩
  let p := R.min' hne
  have hpR : p ∈ R := Finset.min'_mem R hne
  obtain ⟨hp, hout⟩ := Finset.mem_filter.mp hpR
  have hmin : ∀ r ∈ P, r ∉ coreWith797372287 → p ≤ r :=
    fun r hr hrc => Finset.min'_le R r (Finset.mem_filter.mpr ⟨hr, hrc⟩)
  have hlo := extra_prime_ge_221348370248_of_797372287 hP E hCore198 h797 hp hout
  have hhi := (hmin q hq hqout).trans_lt hqhi
  have hp2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear * - ho
    omega
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have hFactors (r : ℕ) (hr : r.Prime) (hrTwo : r ≠ 2) (hr23 : r ≠ 23)
      (hd : r ∣ p + 1) : r ∈ coreWith797372287 := by
    by_contra hrc
    have hrP := F1 r hr hrTwo (Finset.notMem_singleton.mpr hr23) p hp hd
    have hminr := hmin r hrP hrc
    have hbound := twice_le_succ_of_odd_dvd hr hrTwo hp2 hd
    clear * - hlo hminr hbound
    omega
  exact ⟨p, hp, hout, small_prime_within_core_factors hP E hm heEven hCore hp hout hlo hhi hFactors, hmin⟩

/-- The seven-value classification strengthens the cutoff for every further simple prime. -/
theorem extra_prime_ge_283904049151_of_797372287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith797372287 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ coreWith797372287) :
    283904049151 ≤ p := by
  obtain ⟨q, _, _, hq, hmin⟩ := least_additional_prime_cases_of_797372287 hP E hm he heEven hCore
  exact ((by decide : ∀ r ∈ smallCandidates, 283904049151 ≤ r) q hq).trans (hmin p hp hout)

end OMA.Erdos1052Z23With16927And524287
