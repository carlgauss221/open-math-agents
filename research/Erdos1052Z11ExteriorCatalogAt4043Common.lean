import Erdos1052Z11ExteriorCatalogAt4045Kernel
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCatalog

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private factorial256 factorial256_eq prime_coprime_factorial_of_lt
  from Erdos1052Z11ExteriorCatalogAt4045Kernel

/-- The size, residue and coprimality tests for an exterior catalog. -/
def exteriorGood (lo hi p : ℕ) : Bool :=
  decide (lo ≤ p ∧ p ≤ hi ∧ p % 3 = 1 ∧ p.Coprime factorial256)

private theorem exterior_good_of_prime {lo hi p : ℕ} (hFloor : 256 < lo) (hPrime : p.Prime)
    (hLo : lo ≤ p) (hHi : p ≤ hi) (hMod : p % 3 = 1) : exteriorGood lo hi p = true := by
  apply decide_eq_true
  refine ⟨hLo, hHi, hMod, ?_⟩
  rw [factorial256_eq]
  exact prime_coprime_factorial_of_lt hPrime (hFloor.trans_le hLo)

private def exteriorCatalogCheck (lo hi : ℕ) (tree : CoreTree) (p : ℕ) : Bool :=
  !exteriorGood lo hi p || tree.contains p

private theorem exterior_mem_of_check {lo hi p : ℕ} {tree : CoreTree} {catalog : List ℕ}
    (hTree : tree.toList = catalog) (hCheck : exteriorCatalogCheck lo hi tree p = true)
    (hGood : exteriorGood lo hi p = true) : p ∈ catalog := by
  unfold exteriorCatalogCheck at hCheck
  rw [hGood] at hCheck
  have hMem := CoreTree.mem_of_contains (show tree.contains p = true from hCheck)
  simpa only [hTree] using hMem

/-- Check each base with a two-power exponent that fits the interval. -/
def exteriorBaseCheck (lo hi aMax jMax : ℕ) (tree : CoreTree) (A : ℕ) : Bool :=
  (List.range (jMax + 1)).all fun j =>
    let base := 11 ^ j * A
    (List.range' 1 (min aMax ((hi + 1) / base).log2)).all fun a =>
      exteriorCatalogCheck lo hi tree (2 ^ a * base - 1)

/-- Check the allowed successors of each catalog entry. -/
def exteriorLinkCheck (lo hi : ℕ) (tree : CoreTree) (links : List ℕ) (d : ℕ) : Bool :=
  links.all fun k => exteriorCatalogCheck lo hi tree (k * d - 1)

private theorem base_exterior_mem_of_check {lo hi aMax jMax a j A p : ℕ}
    {tree : CoreTree} {catalog : List ℕ}
    (hTree : tree.toList = catalog) (hCheck : exteriorBaseCheck lo hi aMax jMax tree A = true)
    (ha : 1 ≤ a) (haHi : a ≤ aMax) (hj : j ≤ jMax) (hpPos : 0 < p) (hpHi : p ≤ hi)
    (hShape : p = 2 ^ a * 11 ^ j * A - 1) (hGood : exteriorGood lo hi p = true) : p ∈ catalog := by
  let base := 11 ^ j * A
  have hForm : p = 2 ^ a * base - 1 := by simpa only [base, Nat.mul_assoc] using hShape
  have hPower : p + 1 = 2 ^ a * base := by omega
  have hBasePos : 0 < base := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero p (by simpa only [hZero, Nat.mul_zero] using hPower)
  have hPowCap : 2 ^ a ≤ (hi + 1) / base :=
    (Nat.le_div_iff_mul_le hBasePos).mpr (hPower ▸ Nat.succ_le_succ hpHi)
  have hCapPos : 0 < (hi + 1) / base := (Nat.pow_pos Nat.zero_lt_two).trans_le hPowCap
  have haLog : a ≤ ((hi + 1) / base).log2 := (Nat.le_log2 hCapPos.ne').mpr hPowCap
  have hRow := List.all_eq_true.mp hCheck j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have haMem : a ∈ List.range' 1 (min aMax ((hi + 1) / base).log2) := by
    have hUpper := le_min haHi haLog
    exact List.mem_range'_1.mpr ⟨ha, by omega⟩
  have hEntry := List.all_eq_true.mp hRow a haMem
  change exteriorCatalogCheck lo hi tree (2 ^ a * base - 1) = true at hEntry
  rw [← hForm] at hEntry
  exact exterior_mem_of_check hTree hEntry hGood

/-- Every prime covered by the base and predecessor shapes occurs in the checked catalog. -/
theorem small_exterior_mem_catalog_of_checks {T : Finset ℕ} {p lo hi aMax jMax : ℕ}
    {tree : CoreTree} {catalog multipliers links : List ℕ}
    (hMin : 256 < lo) (hTree : tree.toList = catalog)
    (hBase : multipliers.all (exteriorBaseCheck lo hi aMax jMax tree) = true)
    (hLink : catalog.all (exteriorLinkCheck lo hi tree links) = true)
    (hPrime : ∀ p ∈ T, p.Prime)
    (hFloor : ∀ p ∈ T, lo ≤ p ∧ p % 3 = 1)
    (hShape : ∀ p ∈ T, p ≤ hi →
      (∃ a j A : ℕ, 1 ≤ a ∧ a ≤ aMax ∧ j ≤ jMax ∧ A ∈ multipliers ∧
        p = 2 ^ a * 11 ^ j * A - 1) ∨
      (∃ d ∈ T, d < p ∧ ∃ k ∈ links, p = k * d - 1)) :
    p ∈ T → p ≤ hi → p ∈ catalog := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpHi
    obtain ⟨hpLo, hpMod⟩ := hFloor p hp
    have hpPrime := hPrime p hp
    have hGood := exterior_good_of_prime hMin hpPrime hpLo hpHi hpMod
    rcases hShape p hp hpHi with ⟨a, j, A, ha, haHi, hj, hA, hForm⟩ | ⟨d, hd, hLt, k, hk, hEq⟩
    · exact base_exterior_mem_of_check hTree (List.all_eq_true.mp hBase A hA)
        ha haHi hj hpPrime.pos hpHi hForm hGood
    · have hdMem := ih d hLt hd (hLt.le.trans hpHi)
      have hRow := List.all_eq_true.mp hLink d hdMem
      have hEntry := List.all_eq_true.mp hRow k hk
      change exteriorCatalogCheck lo hi tree (k * d - 1) = true at hEntry
      rw [← hEq] at hEntry
      exact exterior_mem_of_check hTree hEntry hGood

#print axioms small_exterior_mem_catalog_of_checks

end OMA.Erdos1052Z11ExteriorCatalog
