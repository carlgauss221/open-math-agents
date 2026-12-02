import Erdos1052Z11NearSophieSuccessorRows
import Erdos1052Z11NearBinaryPrimeWindowCheck
import Erdos1052Z11NineTwoBinarySophieWitnessPrimes

namespace OMA.Erdos1052Z11NineThreeBinarySophiePairCheck

open OMA.Erdos1052Z11NearSophieSuccessorRows
  (sophieSuccessorArithmeticCheck sophieSuccessorRowCheck sophie_successor_checked_of_arithmetic)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexPass near_binary_prime_index_pass_iff)
open OMA.Erdos1052Z11NineTwoBinarySophieWitnessPrimes
  (nineSophieWitnessPrimeCheck prime_of_nine_sophie_witness_prime_check)

set_option Elab.async false
set_option maxRecDepth 16000

private def primeCheck (r : ℕ) : Bool :=
  if r ≤ 20000 then nearBinaryPrimeIndexPass r else nineSophieWitnessPrimeCheck r

private theorem prime_of_check {r : ℕ} (h : primeCheck r = true) : r.Prime := by
  unfold primeCheck at h
  split at h
  · rename_i hBound
    exact (near_binary_prime_index_pass_iff (hBound.trans (by decide))).mp h
  · exact prime_of_nine_sophie_witness_prime_check h

private def signCheck (s : ℕ) (sign : Bool) (r : ℕ) : Bool :=
  sophieSuccessorArithmeticCheck s sign r && primeCheck r

private theorem sign_check_sound {s r : ℕ} {sign : Bool}
    (h : signCheck s sign r = true) : sophieSuccessorRowCheck s sign r = true := by
  obtain ⟨hArithmetic,hPrime⟩ := Bool.and_eq_true_iff.mp h
  exact sophie_successor_checked_of_arithmetic hArithmetic (prime_of_check hPrime)

/-- A row gives a forbidden successor divisor for each normalized Sophie block. -/
def pairCheck (row : ℕ × ℕ × ℕ) : Bool :=
  let (s,rMinus,rPlus) := row
  signCheck s false rMinus && signCheck s true rPlus

theorem pair_check_sound {s rMinus rPlus : ℕ} (h : pairCheck (s,rMinus,rPlus) = true) :
    sophieSuccessorRowCheck s false rMinus = true ∧ sophieSuccessorRowCheck s true rPlus = true := by
  obtain ⟨hMinus,hPlus⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨sign_check_sound hMinus,sign_check_sound hPlus⟩

/-- Check the range, strict ordering, and successor identities together. -/
def pairRowsCheck (hi : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | lo, row :: rows => decide (lo ≤ row.1 ∧ row.1 < hi) && pairCheck row &&
      pairRowsCheck hi (row.1 + 1) rows

private theorem pair_rows_check_sound {lo hi : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    (h : pairRowsCheck hi lo rows = true) :
    (∀ row ∈ rows, lo ≤ row.1 ∧ row.1 < hi ∧ pairCheck row = true) ∧
      rows.Pairwise (fun a b => a.1 < b.1) := by
  induction rows generalizing lo with
  | nil => simp
  | cons row rows ih =>
    simp only [pairRowsCheck, Bool.and_eq_true] at h
    obtain ⟨⟨hBounds,hChecked⟩,hTail⟩ := h
    obtain ⟨hLo,hHi⟩ := of_decide_eq_true hBounds
    obtain ⟨hRows,hOrdered⟩ := ih hTail
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun x hx => (hRows x hx).1, hOrdered⟩⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hLo,hHi,hChecked⟩
    · obtain ⟨hxLo,hxHi,hxChecked⟩ := hRows x hx
      exact ⟨hLo.trans (Nat.le_trans (Nat.le_succ _) hxLo),hxHi,hxChecked⟩

/-- A certified interval of pairs for both signs. -/
structure PairBlock (lo hi count : ℕ) where
  rows : List (ℕ × ℕ × ℕ)
  checked : ∀ row ∈ rows, lo ≤ row.1 ∧ row.1 < hi ∧ pairCheck row = true
  ordered : rows.Pairwise (fun a b => a.1 < b.1)
  length_eq : rows.length = count

def PairBlock.ofCheck {lo hi count : ℕ} (rows : List (ℕ × ℕ × ℕ))
    (hChecked : pairRowsCheck hi lo rows = true) (hLength : rows.length = count) :
    PairBlock lo hi count where
  rows := rows
  checked := (pair_rows_check_sound hChecked).1
  ordered := (pair_rows_check_sound hChecked).2
  length_eq := hLength

def PairBlock.append {lo mid hi a b : ℕ}
    (left : PairBlock lo mid a) (right : PairBlock mid hi b)
    (hLeft : lo ≤ mid) (hRight : mid ≤ hi) : PairBlock lo hi (a + b) where
  rows := left.rows ++ right.rows
  checked := by
    intro row hRow
    rcases List.mem_append.mp hRow with hL | hR
    · obtain ⟨hLo,hMid,hCheck⟩ := left.checked row hL
      exact ⟨hLo,hMid.trans_le hRight,hCheck⟩
    · obtain ⟨hMid,hHi,hCheck⟩ := right.checked row hR
      exact ⟨hLeft.trans hMid,hHi,hCheck⟩
  ordered := List.pairwise_append.mpr ⟨left.ordered,right.ordered,
    fun x hx y hy => (left.checked x hx).2.1.trans_le (right.checked y hy).1⟩
  length_eq := by rw [List.length_append,left.length_eq,right.length_eq]

def PairBlock.indexSet {lo hi count : ℕ} (block : PairBlock lo hi count) : Finset ℕ :=
  (block.rows.map Prod.fst).toFinset

theorem PairBlock.indexSet_card {lo hi count : ℕ} (block : PairBlock lo hi count) :
    block.indexSet.card = count := by
  have hNodup : (block.rows.map Prod.fst).Nodup :=
    List.pairwise_map.mpr (block.ordered.imp ne_of_lt)
  exact (List.toFinset_card_of_nodup hNodup).trans
    ((List.length_map _).trans block.length_eq)

theorem PairBlock.exists_pair_of_mem_indexSet {lo hi count s : ℕ}
    {block : PairBlock lo hi count} (h : s ∈ block.indexSet) :
    ∃ rMinus rPlus, pairCheck (s,rMinus,rPlus) = true := by
  obtain ⟨⟨t,rMinus,rPlus⟩,hRow,hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  change t = s at hEq
  subst t
  exact ⟨rMinus,rPlus,(block.checked (s,rMinus,rPlus) hRow).2.2⟩

#print axioms pair_check_sound
#print axioms PairBlock.indexSet_card
#print axioms PairBlock.exists_pair_of_mem_indexSet

end OMA.Erdos1052Z11NineThreeBinarySophiePairCheck
