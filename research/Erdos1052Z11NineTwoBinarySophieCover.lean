import Erdos1052Z11NearExactTenSeedCoreTree
import Erdos1052Z11NearBinarySmallDivisorCheck
import Erdos1052Z11NearElevenSmallDivisorBlocks
import Erdos1052Z11NearBinaryPrimeWindowCheck
import Erdos1052Z11NearSophieSuccessorRows
import Erdos1052Z11NineTwoBinarySophieWitnessPrimes

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck (binarySmallDivisorRowCheck)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexPass near_binary_prime_index_pass_iff)
open OMA.Erdos1052Z11NearSophieSuccessorRows
  (sophieSuccessorArithmeticCheck sophieSuccessorRowCheck sophie_successor_checked_of_arithmetic)
open OMA.Erdos1052Z11NineTwoBinarySophieWitnessPrimes
  (nineSophieWitnessPrimeCheck prime_of_nine_sophie_witness_prime_check)

set_option Elab.async false
set_option maxRecDepth 12000

/-- Check a Sophie row with the shared certificates for its prime divisor. -/
def sophieWitnessCheck (row : ℕ × Bool × ℕ) : Bool :=
  sophieSuccessorArithmeticCheck row.1 row.2.1 row.2.2 && nineSophieWitnessPrimeCheck row.2.2

private theorem sophie_witness_check_sound {row : ℕ × Bool × ℕ}
    (h : sophieWitnessCheck row = true) :
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2 = true := by
  obtain ⟨hArithmetic,hPrime⟩ := Bool.and_eq_true_iff.mp h
  exact sophie_successor_checked_of_arithmetic hArithmetic
    (prime_of_nine_sophie_witness_prime_check hPrime)

theorem sophie_witnesses_append {left right : List (ℕ × Bool × ℕ)}
    (hLeft : left.all sophieWitnessCheck = true) (hRight : right.all sophieWitnessCheck = true) :
    (left ++ right).all sophieWitnessCheck = true := by
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨hLeft,hRight⟩

/-- All admissible primes in an interval have a direct or Sophie witness, or are 39937. -/
def sophieWindowCover (start length : ℕ) (direct sophie : CoreTree) : Bool :=
  (List.range' start length).all fun s =>
    !(decide (s % 8 = 1 ∨ s % 8 = 3)) ||
      direct.contains s || sophie.contains s || s == 39937 || !(nearBinaryPrimeIndexPass s)

theorem sophie_window_cover_join {start left right middle length : ℕ} {direct sophie : CoreTree}
    (hMiddle : start + left = middle) (hLength : left + right = length)
    (hLeft : sophieWindowCover start left direct sophie = true)
    (hRight : sophieWindowCover middle right direct sophie = true) :
    sophieWindowCover start length direct sophie = true := by
  unfold sophieWindowCover at *
  rw [← hLength, ← List.range'_append_1, hMiddle, List.all_append, hLeft, hRight]
  rfl

/-- The alternatives left by a checked cover of the admissible prime half-indices. -/
def SophieIndexCase (s : ℕ) : Prop :=
  (∃ q, binarySmallDivisorRowCheck (s,q) = true) ∨
    (∃ sign r, sophieSuccessorRowCheck s sign r = true) ∨ s = 39937

theorem sophie_index_case_of_cover {lo hi count length : ℕ}
    {rows : DivisorBlock lo hi count binarySmallDivisorRowCheck}
    {witnesses : List (ℕ × Bool × ℕ)} {direct sophie : CoreTree}
    (hDirect : direct.toList = rows.indices)
    (hSophie : sophie.toList = witnesses.map Prod.fst)
    (hWitnesses : witnesses.all sophieWitnessCheck = true)
    (hCover : sophieWindowCover lo length direct sophie = true)
    {s : ℕ} (hMax : s ≤ 106835) (hLower : lo ≤ s) (hUpper : s < lo + length)
    (hPrime : s.Prime) (hMod : s % 8 = 1 ∨ s % 8 = 3) :
    SophieIndexCase s := by
  have hPass := (near_binary_prime_index_pass_iff hMax).mpr hPrime
  have hRow := List.all_eq_true.mp hCover s (List.mem_range'_1.mpr ⟨hLower,hUpper⟩)
  simp only [hMod, decide_true, Bool.not_true, hPass, Bool.false_or, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hRow
  rcases hRow with (hRow | hRow) | hLast
  · have hMem := CoreTree.mem_of_contains hRow
    rw [hDirect, DivisorBlock.indices] at hMem
    obtain ⟨⟨i,q⟩,hWitness,hEq⟩ := List.mem_map.mp hMem
    change i = s at hEq
    subst i
    exact Or.inl ⟨q, (rows.checked (s,q) hWitness).2.2⟩
  · have hMem := CoreTree.mem_of_contains hRow
    rw [hSophie] at hMem
    obtain ⟨⟨i,sign,r⟩,hWitness,hEq⟩ := List.mem_map.mp hMem
    change i = s at hEq
    subst i
    have hCheck := List.all_eq_true.mp hWitnesses (s,sign,r) hWitness
    exact Or.inr (Or.inl ⟨sign,r,sophie_witness_check_sound hCheck⟩)
  · exact Or.inr (Or.inr hLast)

#print axioms sophie_window_cover_join
#print axioms sophie_index_case_of_cover

end OMA.Erdos1052Z11NineTwoBinarySophieCover
