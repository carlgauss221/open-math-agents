import Erdos1052Z11NearExactTenSeedRawSourceWindow
import Erdos1052Z11NearExactTwelveSeventhCoreSieve
import Mathlib.Data.Finset.Powerset
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenthCoreCatalog

open scoped BigOperators
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (rawGcdSourceWindow)
open private gcdWindowCandidate mem_raw_gcd_source_window
  from Erdos1052Z11NearExactTenSeedRawSourceWindow
open private squarePower from Erdos1052PrimeIndexCertificates
open private fermat_check_of_prime prime_coprime_small_prime_product
  from Erdos1052Z11NearExactTenSixthSourceCandidates
open private extraTrialProduct coprime_of_small_blocks
  from Erdos1052Z11NearExactTwelveSeventhCoreSieve

def nearTenthCoreFloor : ℕ := 41000000000000000000

def nearTenthCoreCap : ℕ := 2 * 10 ^ 37 + 3

/-- Squarefree products of up to three available core factors that can fit in the ninth window. -/
def nearTenthCoreMultiplierSet (b c : ℕ) : Finset ℕ :=
  ((Finset.range 4).biUnion fun k =>
    ((availableFactors b c).powersetCard k).image fun F => ∏ d ∈ F, d).filter
    fun d => 2 * d ≤ nearTenthCoreCap

private def passesTenthCoreSieve (z : ℕ) : Prop :=
  z.gcd extraTrialProduct = 1 ∧ squarePower z 2 124 (z - 1) % z = 1 % z

private instance (z : ℕ) : Decidable (passesTenthCoreSieve z) := by
  unfold passesTenthCoreSieve
  infer_instance

/-- Only the exact exponent window is traversed for each allowed multiplier. -/
def nearTenthCoreSievedRow (d : ℕ) : List ℕ :=
  (rawGcdSourceWindow 124 37 nearTenthCoreCap d nearTenthCoreFloor (nearTenthCoreCap - 1)).filter
    fun z => decide (passesTenthCoreSieve z)

def nearTenthCoreRowCheck (tree : CoreTree) (d : ℕ) : Bool :=
  (nearTenthCoreSievedRow d).all tree.contains

theorem near_tenth_core_sieved_row_mem {d z a j : ℕ}
    (hzPrime : z.Prime) (hzLo : nearTenthCoreFloor < z) (hzHi : z < nearTenthCoreCap)
    (haPos : 1 ≤ a) (haHi : a ≤ 124) (hj : j ≤ 36) (hShape : z + 1 = 2 ^ a * 11 ^ j * d) :
    z ∈ nearTenthCoreSievedRow d := by
  have hBits : z - 1 < 2 ^ 124 :=
    (Nat.sub_le z 1).trans_lt (hzHi.trans_le (by decide +kernel))
  have hSieve : passesTenthCoreSieve z :=
    ⟨coprime_of_small_blocks hzPrime hzLo,
      fermat_check_of_prime hzPrime (by decide) (by unfold nearTenthCoreFloor at hzLo; omega) hBits⟩
  have hForm : 2 ^ (a - 1 + 1) * 11 ^ j * d - 1 = z := by
    rw [Nat.sub_add_cancel haPos, ← hShape, Nat.add_sub_cancel]
  have hAt : gcdWindowCandidate nearTenthCoreCap d (a - 1 + 1) j = some z := by
    unfold gcdWindowCandidate
    dsimp only
    rw [hForm]
    exact if_pos ⟨hzLo, hzHi, prime_coprime_small_prime_product hzPrime hzLo⟩
  have hI : a - 1 ∈ List.range 124 := List.mem_range.mpr (by omega)
  have hJ : j ∈ List.range 37 := List.mem_range.mpr (by omega)
  have hzUp : z ≤ nearTenthCoreCap - 1 := by omega
  exact List.mem_filter.mpr
    ⟨mem_raw_gcd_source_window hI hJ hAt hForm hzLo hzUp, decide_eq_true hSieve⟩

theorem near_tenth_core_tree_mem_of_check {b c z a j : ℕ} {F : Finset ℕ} {tree : CoreTree}
    (hCheck : ∀ d ∈ nearTenthCoreMultiplierSet b c, nearTenthCoreRowCheck tree d = true)
    (hzPrime : z.Prime) (hzLo : nearTenthCoreFloor < z) (hzHi : z < nearTenthCoreCap)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (haPos : 1 ≤ a) (haHi : a ≤ 124) (hj : j ≤ 36)
    (hShape : z + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) : z ∈ tree.toList := by
  let d := ∏ q ∈ F, q
  have hTwo : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) haPos
  have hBound : 2 * d ≤ nearTenthCoreCap := calc
    _ ≤ 2 ^ a * 11 ^ j * d := Nat.mul_le_mul_right d
      (hTwo.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    _ = z + 1 := hShape.symm
    _ ≤ _ := Nat.succ_le_of_lt hzHi
  have hOuter : F.card ∈ Finset.range 4 :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hCard)
  have hInner := Finset.mem_powersetCard.mpr ⟨hF, rfl⟩
  have hd : d ∈ nearTenthCoreMultiplierSet b c :=
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨F.card, hOuter, Finset.mem_image.mpr ⟨F, hInner, rfl⟩⟩, hBound⟩
  have hzRow := near_tenth_core_sieved_row_mem hzPrime hzLo hzHi haPos haHi hj hShape
  exact CoreTree.mem_of_contains (List.all_eq_true.mp (hCheck d hd) z hzRow)


/-- Check the exact sieved candidates for a batch of shared multipliers. -/
def nearTenthCoreRowsAgree (rows : List (ℕ × List ℕ)) : Bool :=
  rows.all fun row => nearTenthCoreSievedRow row.1 == row.2

theorem near_tenth_core_rows_agree_append (xs ys : List (ℕ × List ℕ)) :
    nearTenthCoreRowsAgree (xs ++ ys) = (nearTenthCoreRowsAgree xs && nearTenthCoreRowsAgree ys) := by
  simp only [nearTenthCoreRowsAgree, List.all_append]

theorem near_tenth_core_row_check_of_shared {tree : CoreTree} {d : ℕ} {rows : List (ℕ × List ℕ)}
    (hAgree : nearTenthCoreRowsAgree rows = true)
    (hMatch : (rows.any fun row => (row.1 == d) && row.2.all tree.contains) = true) :
    nearTenthCoreRowCheck tree d = true := by
  obtain ⟨row, hRow, hTest⟩ := List.any_eq_true.mp hMatch
  simp only [Bool.and_eq_true] at hTest
  obtain ⟨hKey, hValues⟩ := hTest
  have hd : row.1 = d := beq_iff_eq.mp hKey
  have hRowEq : nearTenthCoreSievedRow row.1 = row.2 :=
    beq_iff_eq.mp (List.all_eq_true.mp hAgree row hRow)
  unfold nearTenthCoreRowCheck
  rw [← hd, hRowEq]
  exact hValues

end OMA.Erdos1052Z11NearTenthCoreCatalog
