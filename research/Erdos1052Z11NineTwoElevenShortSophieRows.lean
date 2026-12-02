import Erdos1052Z11NineExtendedBinaryRemainingWindow
import Erdos1052Z11NineThreeBinaryEarlyFermatDataPart00
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenShortSophieRows

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexRange mem_near_binary_prime_index_range)
open OMA.Erdos1052Z11NearBinarySmallDivisorData (nearBinarySmallDivisorRows divisorRowsPart00)
open OMA.Erdos1052Z11NearNineBinarySmallDivisorExclusions (excludedNearBinaryHalfIndices)
open OMA.Erdos1052Z11NineExtendedBinaryDivisorData
  (extendedBinaryRows extendedBinaryIndices extendedBinaryRowsPart00 extendedBinaryRowsPart01)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (extendedBinaryCandidates)
open OMA.Erdos1052Z11NearSophieSuccessorRows
  (sophieNormalizedBlock sophie_normalized_block_eq sophie_successor_row_sound)
open OMA.Erdos1052Z11NineTwoBinarySophieWitnessPrimes (prime_of_nine_sophie_witness_prime_check)
open OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows
  (earlyFermatRowCheck early_fermat_row_sound earlyFermatRowsPart00 earlyFermatRowsPart00_checked)
open private binaryPrimeWindow window_eq_range from Erdos1052Z11NearNineBinaryRemainingWindow
open private nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsLeftLeft
  nearBinarySmallDivisorRowsLeftLeftRight nearBinarySmallDivisorRowsLeftRight
  nearBinarySmallDivisorRowsRight from Erdos1052Z11NearBinarySmallDivisorData
open private block_2503_40939 block_40939_106836 from Erdos1052Z11NineExtendedBinaryDivisorData
open private plusBlock minusBlock row_checks not_prime_of_block_check
  from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 12000

/-- The short-window indices outside the existing middle-window certificate. -/
def shortSophieIndices : List ℕ :=
  [2657, 2659, 2699, 2897, 2971, 3011, 3019, 3041, 3083, 3217, 3251, 3257,
   3323, 3433, 3617, 3761, 4019, 4099, 4153, 5147, 5227, 5323, 5419]

private def inWindow (u : ℕ) : Bool := decide (2657 ≤ u ∧ u ≤ 5659)

private def oldWindow : List ℕ := divisorRowsPart00.indices.filter inWindow

private def extendedWindow : List ℕ := extendedBinaryRowsPart00.indices.filter inWindow

private theorem filter_block_append {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (A : DivisorBlock lo mid m check) (B : DivisorBlock mid hi n check)
    (hLo : lo ≤ mid) (hHi : mid ≤ hi) :
    (A.append B hLo hHi).indices.filter inWindow =
      A.indices.filter inWindow ++ B.indices.filter inWindow := by
  simp only [DivisorBlock.indices, DivisorBlock.append, List.map_append, List.filter_append]

private theorem filter_block_above {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (A : DivisorBlock lo hi count check) (h : 5659 < lo) : A.indices.filter inWindow = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro u hu hPass
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hLo, _, _⟩ := A.checked row hRow
  have hWindow : 2657 ≤ row.1 ∧ row.1 ≤ 5659 := of_decide_eq_true hPass
  omega

private theorem old_window_eq : excludedNearBinaryHalfIndices.filter inWindow = oldWindow := by
  unfold oldWindow excludedNearBinaryHalfIndices nearBinarySmallDivisorRows
    nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsLeftLeft
  simp only [filter_block_append,
    filter_block_above nearBinarySmallDivisorRowsLeftLeftRight (by decide),
    filter_block_above nearBinarySmallDivisorRowsLeftRight (by decide),
    filter_block_above nearBinarySmallDivisorRowsRight (by decide), List.append_nil]

private theorem extended_window_eq :
    extendedBinaryRows.indices.filter inWindow = extendedWindow := by
  unfold extendedWindow extendedBinaryRows block_2503_40939
  simp only [filter_block_append, filter_block_above extendedBinaryRowsPart01 (by decide),
    filter_block_above block_40939_106836 (by decide), List.append_nil]

private def coverCheck (u : ℕ) : Bool :=
  decide ((u % 8 = 1 ∨ u % 8 = 3) → u ∉ oldWindow → u ∉ extendedWindow →
    (4157 ≤ u ∧ u ≤ 5135) ∨ u ∈ shortSophieIndices)

private theorem window_covered : (nearBinaryPrimeIndexRange 2657 3003).all coverCheck = true := by
  decide +kernel

/-- A remaining index in the short window is in the middle window or in
the explicit list of indices with individual Sophie certificates. -/
theorem nine_two_eleven_short_sophie_cases {u : ℕ} (hMem : u ∈ extendedBinaryCandidates)
    (huLo : 2657 ≤ u) (huHi : u ≤ 5659) (huMod : u % 8 = 1 ∨ u % 8 = 3) :
    (4157 ≤ u ∧ u ≤ 5135) ∨ u ∈ shortSophieIndices := by
  obtain ⟨hNear, hNoExtended⟩ := Finset.mem_sdiff.mp hMem
  obtain ⟨hPrimeWindow, hNoOld⟩ := Finset.mem_sdiff.mp hNear
  have hWide : u ≤ 106835 := by omega
  have hAll : u ∈ binaryPrimeWindow := List.mem_toFinset.mp hPrimeWindow
  rw [window_eq_range] at hAll
  have huPrime := ((mem_near_binary_prime_index_range hWide).mp hAll).2.2
  have hRange : u ∈ nearBinaryPrimeIndexRange 2657 3003 :=
    (mem_near_binary_prime_index_range hWide).mpr ⟨huLo, by omega, huPrime⟩
  have hOld : u ∉ oldWindow := by
    rw [← old_window_eq, List.mem_filter]
    exact fun h => hNoOld (List.mem_toFinset.mpr h.1)
  have hExtended : u ∉ extendedWindow := by
    rw [← extended_window_eq, List.mem_filter]
    exact fun h => hNoExtended (List.mem_toFinset.mpr h.1)
  have hCover := List.all_eq_true.mp window_covered u hRange
  unfold coverCheck at hCover
  exact of_decide_eq_true hCover huMod hOld hExtended

private def smallSuccessor (Q r : ℕ) : Prop :=
  r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r < 907039141 ∧ r ∣ Q + 1

private def witnessPrimes : List ℕ :=
  [5, 7, 23, 37, 73, 97, 157, 163, 193, 241, 433, 929, 2381, 6967, 14347, 54409]

private theorem prime_of_mem_witness_primes {p : ℕ} (hp : p ∈ witnessPrimes) : p.Prime := by
  simp only [witnessPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact prime_of_nine_sophie_witness_prime_check (by decide +kernel)
    | norm_num1

private def witnessCheck (Q r : ℕ) : Bool :=
  decide (r ∈ witnessPrimes ∧ r ≠ 2 ∧ r ≠ 11 ∧ r < 907039141 ∧ (Q + 1) % r = 0)

private theorem small_successor_of_check {Q r : ℕ} (h : witnessCheck Q r = true) :
    smallSuccessor Q r := by
  unfold witnessCheck at h
  obtain ⟨hrPrime, hrTwo, hrEleven, hrSmall, hrMod⟩ := of_decide_eq_true h
  exact ⟨prime_of_mem_witness_primes hrPrime, hrTwo, hrEleven, hrSmall, Nat.dvd_of_mod_eq_zero hrMod⟩

private def successorRows : List (ℕ × ℕ × ℕ) :=
  [(2699, 7, 14347), (3019, 73, 37), (3041, 23, 193), (3257, 2381, 241),
   (3617, 163, 193), (3761, 929, 97), (4019, 7, 37), (4099, 73, 37),
   (4153, 157, 433), (5147, 7, 5), (5227, 73, 5), (5323, 73, 37),
   (5419, 6967, 54409)]

private def successorCheck (row : ℕ × ℕ × ℕ) : Bool :=
  witnessCheck (plusBlock row.1) row.2.1 && witnessCheck (minusBlock row.1) row.2.2

private theorem successors_checked : successorRows.all successorCheck = true := by
  decide +kernel

private theorem small_successor_of_row {u : ℕ} (hu : u ∈ successorRows.map Prod.fst)
    (sign : Bool) : ∃ r, smallSuccessor (if sign then plusBlock u else minusBlock u) r := by
  obtain ⟨⟨i, r, s⟩, hRow, hEq⟩ := List.mem_map.mp hu
  change i = u at hEq
  subst i
  have hCheck := List.all_eq_true.mp successors_checked (u, r, s) hRow
  unfold successorCheck at hCheck
  obtain ⟨hPlus, hMinus⟩ := Bool.and_eq_true_iff.mp hCheck
  cases sign
  · exact ⟨s, small_successor_of_check hMinus⟩
  · exact ⟨r, small_successor_of_check hPlus⟩

private theorem signed_choice {u r : ℕ} {checkedSign : Bool}
    (hCheck : earlyFermatRowCheck (u, checkedSign, r) = true)
    (huMod : u % 8 = 1 ∨ u % 8 = 3) (sign : Bool) :
    let Q := if sign then plusBlock u else minusBlock u
    ¬ Q.Prime ∨ ∃ r, smallSuccessor Q r := by
  change ¬ (if sign then plusBlock u else minusBlock u).Prime ∨
    ∃ r, smallSuccessor (if sign then plusBlock u else minusBlock u) r
  rw [← sophie_normalized_block_eq huMod sign]
  obtain ⟨hSuccessor, hComposite⟩ := early_fermat_row_sound hCheck
  by_cases hSame : sign = checkedSign
  · rw [hSame]
    exact Or.inl hComposite
  · have hOther : sign = !checkedSign := by cases sign <;> cases checkedSign <;> simp_all
    obtain ⟨hrPrime, hrOdd, hrEleven, hrSmall, hrDvd⟩ := sophie_successor_row_sound hSuccessor
    have hrTwo : r ≠ 2 := by
      have hParity := Nat.odd_iff.mp hrOdd
      omega
    rw [hOther]
    exact Or.inr ⟨r, hrPrime, hrTwo, hrEleven, hrSmall, hrDvd⟩

/-- For each explicit index, each normalized block is composite or its
successor has a checked small prime divisor. -/
theorem nine_two_eleven_short_sophie_row {u : ℕ} (hu : u ∈ shortSophieIndices) (sign : Bool) :
    let Q := if sign then plusBlock u else minusBlock u
    ¬ Q.Prime ∨ ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r < 907039141 ∧ r ∣ Q + 1 := by
  have hCases := (by decide +kernel : ∀ i ∈ shortSophieIndices,
    (i ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) ∧
      i ≠ 3041) ∨ i = 3323 ∨ i = 3433 ∨ i ∈ successorRows.map Prod.fst) u hu
  rcases hCases with ⟨hEarly, hNe⟩ | rfl | rfl | hRow
  · obtain ⟨_, hPlus, hMinus⟩ := row_checks hEarly hNe
    left
    cases sign
    · exact not_prime_of_block_check hMinus
    · exact not_prime_of_block_check hPlus
  · have hCheck := List.all_eq_true.mp earlyFermatRowsPart00_checked (3323, false, 7)
      (by decide +kernel)
    exact signed_choice hCheck (by decide) sign
  · have hCheck := List.all_eq_true.mp earlyFermatRowsPart00_checked (3433, true, 433)
      (by decide +kernel)
    exact signed_choice hCheck (by decide) sign
  · exact Or.inr (small_successor_of_row hRow sign)

#print axioms nine_two_eleven_short_sophie_cases
#print axioms nine_two_eleven_short_sophie_row

end OMA.Erdos1052Z11NineTwoElevenShortSophieRows
