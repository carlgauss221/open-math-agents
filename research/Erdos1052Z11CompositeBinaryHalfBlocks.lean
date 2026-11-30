import Erdos1052Z11BinarySeedQuotientChain
import Mathlib.Data.Nat.Factors

namespace OMA.Erdos1052Z11CompositeBinaryHalfBlocks

open OMA.Erdos1052Z11BinarySeedQuotientChain (binary_seed_quotient_chain)

private theorem length_ge_two_of_nonprime_product {A : List ℕ}
    (hPrime : ∀ p ∈ A, p.Prime) (hLo : 1 < A.prod) (hNon : ¬ A.prod.Prime) :
    2 ≤ A.length := by
  cases A with
  | nil => simp at hLo
  | cons p tail =>
    cases tail with
    | nil =>
      have hp := hPrime p List.mem_cons_self
      exact (hNon (by simpa only [List.prod_cons, List.prod_nil, Nat.mul_one] using hp)).elim
    | cons q tail => simp

set_option exponentiation.threshold 1500

/-- A composite half-index gives a factorization of the binary quotient into two large blocks. -/
theorem composite_binary_half_has_two_huge_blocks {m : ℕ}
    (hm4 : m % 4 = 2) (hmLo : 5006 ≤ m)
    (hLower : ∀ p : ℕ, p.Prime → p ∣ m / 2 → 2503 ≤ p)
    (hComposite : ¬ (m / 2).Prime) :
    ∃ A B : ℕ, (2 ^ m + 1) / 5 = A * B ∧ 10 ^ 1498 < A ∧ 10 ^ 1498 < B := by
  let factors := (m / 2).primeFactorsList
  have hHalf : m / 2 ≠ 0 := by omega
  have hProd : factors.prod = m / 2 := Nat.prod_primeFactorsList hHalf
  have hPrime (p : ℕ) (hp : p ∈ factors) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList hp
  have hLen : 2 ≤ factors.length :=
    length_ge_two_of_nonprime_product hPrime (by rw [hProd]; omega) (by rwa [hProd])
  have hEntries (p : ℕ) (hp : p ∈ factors) : Odd p ∧ 2503 ≤ p := by
    have hLo := hLower p (hPrime p hp) (Nat.dvd_of_mem_primeFactorsList hp)
    exact ⟨(hPrime p hp).odd_of_ne_two (by omega), hLo⟩
  obtain ⟨D, hDLen, hLarge, hFactorization⟩ := binary_seed_quotient_chain hEntries
  have hmExp : 2 * factors.prod = m := by
    rw [hProd]
    omega
  have hX : (2 ^ m + 1) / 5 = D.prod := by
    rw [← hmExp, hFactorization]
    exact Nat.mul_div_cancel_left _ (by decide)
  have hEnough : 2 ≤ D.length := hDLen.symm ▸ hLen
  have hCut : (10 : ℕ) ^ 1498 = ((10 : ℕ) ^ 107) ^ 14 := by
    rw [← pow_mul]
  cases D with
  | nil => simp at hEnough
  | cons a tail =>
    cases tail with
    | nil => simp at hEnough
    | cons b rest =>
      have hRestPos : 0 < rest.prod := List.prod_pos fun x hx =>
        (Nat.zero_le _).trans_lt (hLarge x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      have hTailLe : b ≤ (b :: rest).prod := by
        simpa only [List.prod_cons, Nat.mul_one] using
          Nat.mul_le_mul_left b (show 1 ≤ rest.prod from hRestPos)
      have ha := hLarge a List.mem_cons_self
      have hb := hLarge b (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [← hCut] at ha hb
      exact ⟨a, (b :: rest).prod, hX, ha, hb.trans_le hTailLe⟩

/-- A composite half-index gives a factorization of the binary quotient into two large blocks. -/
theorem composite_binary_half_has_two_large_blocks {m : ℕ}
    (hm4 : m % 4 = 2) (hmLo : 5006 ≤ m)
    (hLower : ∀ p : ℕ, p.Prime → p ∣ m / 2 → 2503 ≤ p)
    (hComposite : ¬ (m / 2).Prime) :
    ∃ A B : ℕ, (2 ^ m + 1) / 5 = A * B ∧ 2 ^ 1257 ≤ A ∧ 2 ^ 1257 ≤ B := by
  obtain ⟨A, B, hAB, hA, hB⟩ :=
    composite_binary_half_has_two_huge_blocks hm4 hmLo hLower hComposite
  have hCut : (2 : ℕ) ^ 1257 < (10 : ℕ) ^ 1498 := by decide +kernel
  exact ⟨A, B, hAB, (hCut.trans hA).le, (hCut.trans hB).le⟩

end OMA.Erdos1052Z11CompositeBinaryHalfBlocks
