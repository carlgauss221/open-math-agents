import Erdos1052Z11ExteriorCatalogAt4045Kernel
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCatalog

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private factorial256 factorial256_eq prime_coprime_factorial_of_lt
  from Erdos1052Z11ExteriorCatalogAt4045Kernel

/-- The size, residue and coprimality tests for an exterior catalog. -/
def exteriorGoodWithSieve (sieve lo hi p : ℕ) : Bool :=
  decide (lo ≤ p ∧ p ≤ hi ∧ p % 3 = 1 ∧ p.Coprime sieve)

/-- The size, residue and coprimality tests using the factorial sieve. -/
def exteriorGood (lo hi p : ℕ) : Bool :=
  exteriorGoodWithSieve factorial256 lo hi p

private def exteriorCatalogCheck (lo hi : ℕ) (tree : CoreTree) (p : ℕ) : Bool :=
  !exteriorGood lo hi p || tree.contains p

private theorem exterior_good_with_sieve_of_coprime {sieve lo hi p : ℕ} (hCoprime : p.Coprime sieve)
    (hLo : lo ≤ p) (hHi : p ≤ hi) (hMod : p % 3 = 1) :
    exteriorGoodWithSieve sieve lo hi p = true :=
  decide_eq_true ⟨hLo, hHi, hMod, hCoprime⟩

private def exteriorCatalogCheckWithSieve (sieve lo hi : ℕ) (tree : CoreTree) (p : ℕ) : Bool :=
  !exteriorGoodWithSieve sieve lo hi p || tree.contains p

private theorem exterior_mem_of_check_with_sieve {sieve lo hi p : ℕ} {tree : CoreTree} {catalog : List ℕ}
    (hTree : tree.toList = catalog) (hCheck : exteriorCatalogCheckWithSieve sieve lo hi tree p = true)
    (hGood : exteriorGoodWithSieve sieve lo hi p = true) : p ∈ catalog := by
  unfold exteriorCatalogCheckWithSieve at hCheck
  rw [hGood] at hCheck
  have hMem := CoreTree.mem_of_contains (show tree.contains p = true from hCheck)
  simpa only [hTree] using hMem

/-- Check each base with a two-power exponent that fits the interval. -/
def exteriorBaseCheckWithSieve (sieve lo hi aMax jMax : ℕ) (tree : CoreTree) (A : ℕ) : Bool :=
  (List.range (jMax + 1)).all fun j =>
    let base := 11 ^ j * A
    (List.range' 1 (min aMax ((hi + 1) / base).log2)).all fun a =>
      exteriorCatalogCheckWithSieve sieve lo hi tree (2 ^ a * base - 1)

/-- The base checks with the factorial sieve. -/
def exteriorBaseCheck (lo hi aMax jMax : ℕ) (tree : CoreTree) (A : ℕ) : Bool :=
  exteriorBaseCheckWithSieve factorial256 lo hi aMax jMax tree A

/-- Check the allowed successors of each catalog entry. -/
def exteriorLinkCheckWithSieve (sieve lo hi : ℕ) (tree : CoreTree) (links : List ℕ) (d : ℕ) : Bool :=
  links.all fun k => exteriorCatalogCheckWithSieve sieve lo hi tree (k * d - 1)

/-- The successor checks with the factorial sieve. -/
def exteriorLinkCheck (lo hi : ℕ) (tree : CoreTree) (links : List ℕ) (d : ℕ) : Bool :=
  exteriorLinkCheckWithSieve factorial256 lo hi tree links d

/-- A predecessor above half the cutoff has every successor above the cutoff. -/
theorem exterior_link_check_with_sieve_of_large {sieve lo hi d : ℕ} {tree : CoreTree} {links : List ℕ}
    (hLinks : ∀ k ∈ links, 2 ≤ k) (hd : (hi + 1) / 2 < d) :
    exteriorLinkCheckWithSieve sieve lo hi tree links d = true := by
  have hTwice : hi + 1 < 2 * d := by
    rw [Nat.mul_comm 2 d]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mp hd
  apply List.all_eq_true.mpr
  intro k hk
  have hOutside : hi < k * d - 1 := by
    have hProduct := Nat.mul_le_mul_right d (hLinks k hk)
    omega
  have hGood : exteriorGoodWithSieve sieve lo hi (k * d - 1) = false := by
    unfold exteriorGoodWithSieve
    exact decide_eq_false (fun h => hOutside.not_ge h.2.1)
  change exteriorCatalogCheckWithSieve sieve lo hi tree (k * d - 1) = true
  simp only [exteriorCatalogCheckWithSieve, hGood, Bool.not_false, Bool.true_or]

private theorem base_exterior_mem_of_check_with_sieve {sieve lo hi aMax jMax a j A p : ℕ}
    {tree : CoreTree} {catalog : List ℕ}
    (hTree : tree.toList = catalog) (hCheck : exteriorBaseCheckWithSieve sieve lo hi aMax jMax tree A = true)
    (ha : 1 ≤ a) (haHi : a ≤ aMax) (hj : j ≤ jMax) (hpPos : 0 < p) (hpHi : p ≤ hi)
    (hShape : p = 2 ^ a * 11 ^ j * A - 1) (hGood : exteriorGoodWithSieve sieve lo hi p = true) : p ∈ catalog := by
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
  change exteriorCatalogCheckWithSieve sieve lo hi tree (2 ^ a * base - 1) = true at hEntry
  rw [← hForm] at hEntry
  exact exterior_mem_of_check_with_sieve hTree hEntry hGood

/-- Every prime covered by the base and predecessor shapes occurs in the checked catalog. -/
theorem small_exterior_mem_catalog_of_checks_with_sieve {T : Finset ℕ} {p sieve lo hi aMax jMax : ℕ}
    {tree : CoreTree} {catalog multipliers links : List ℕ}
    (hCoprime : ∀ p : ℕ, p.Prime → lo ≤ p → p.Coprime sieve) (hTree : tree.toList = catalog)
    (hBase : multipliers.all (exteriorBaseCheckWithSieve sieve lo hi aMax jMax tree) = true)
    (hLink : catalog.all (exteriorLinkCheckWithSieve sieve lo hi tree links) = true)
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
    have hGood := exterior_good_with_sieve_of_coprime (hCoprime p hpPrime hpLo) hpLo hpHi hpMod
    rcases hShape p hp hpHi with ⟨a, j, A, ha, haHi, hj, hA, hForm⟩ | ⟨d, hd, hLt, k, hk, hEq⟩
    · exact base_exterior_mem_of_check_with_sieve hTree (List.all_eq_true.mp hBase A hA)
        ha haHi hj hpPrime.pos hpHi hForm hGood
    · have hdMem := ih d hLt hd (hLt.le.trans hpHi)
      have hRow := List.all_eq_true.mp hLink d hdMem
      have hEntry := List.all_eq_true.mp hRow k hk
      change exteriorCatalogCheckWithSieve sieve lo hi tree (k * d - 1) = true at hEntry
      rw [← hEq] at hEntry
      exact exterior_mem_of_check_with_sieve hTree hEntry hGood


/-- Completeness of the checks using the factorial sieve. -/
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
  refine small_exterior_mem_catalog_of_checks_with_sieve (sieve := factorial256) ?_
    hTree hBase hLink hPrime hFloor hShape
  intro p hp hpLo
  rw [factorial256_eq]
  exact prime_coprime_factorial_of_lt hp (hMin.trans_le hpLo)

#print axioms exterior_link_check_with_sieve_of_large
#print axioms small_exterior_mem_catalog_of_checks_with_sieve
#print axioms small_exterior_mem_catalog_of_checks

end OMA.Erdos1052Z11ExteriorCatalog
