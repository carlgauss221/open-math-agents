import Erdos1052Z11HigherBinaryHalfIndices
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11SeparateLargeListFactors
import Erdos1052Z11BinaryIndexSuccessor

namespace OMA.Erdos1052Z11TwoVeryLargeBinaryFactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_half_prime_ge_2503)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SeparateLargeListFactors (separate_large_list_factors)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)

private def seedAt (a : ℕ) : ℕ := 2 ^ (2 * a) + 1

private theorem seed_dvd_at_odd_multiple {a q : ℕ} (hq : Odd q) :
    seedAt a ∣ seedAt (a * q) := by
  have hPower : (2 : ℕ) ^ (2 * (a * q)) = ((2 : ℕ) ^ (2 * a)) ^ q := by
    rw [← Nat.mul_assoc, pow_mul]
  change 2 ^ (2 * a) + 1 ∣ 2 ^ (2 * (a * q)) + 1
  rw [hPower]
  simpa only [one_pow] using hq.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ (2 * a)) 1

/-- At a sufficiently large prefix index, the next quotient exceeds the fourteenth power of the cutoff. -/
private theorem very_large_seed_quotient {a q : ℕ} (ha : 4 ≤ a)
    (hq : Odd q) (hqLo : 2503 ≤ q) :
    ∃ d : ℕ, ((2 : ℕ) ^ 1257) ^ 14 < d ∧ seedAt (a * q) = seedAt a * d := by
  have hDvd := seed_dvd_at_odd_multiple (a := a) hq
  have hDiff : 10008 ≤ a * (q - 1) :=
    Nat.mul_le_mul ha (by omega : 2502 ≤ q - 1)
  have hProd : a * q = a * (q - 1) + a := by
    calc
      a * q = a * ((q - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = a * (q - 1) + a := by rw [Nat.mul_add, Nat.mul_one]
  have hGap : (2 * a + 1) + 1257 * 14 ≤ 2 * (a * q) := by omega
  have hSeedLe : seedAt a ≤ (2 : ℕ) ^ (2 * a + 1) := by
    have hPos := Nat.pow_pos (n := 2 * a) Nat.zero_lt_two
    unfold seedAt
    rw [pow_succ]
    omega
  have hGrow : seedAt a * ((2 : ℕ) ^ 1257) ^ 14 < seedAt (a * q) := calc
    _ ≤ (2 : ℕ) ^ (2 * a + 1) * (2 ^ 1257) ^ 14 := Nat.mul_le_mul_right _ hSeedLe
    _ = 2 ^ ((2 * a + 1) + 1257 * 14) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (2 * (a * q)) := Nat.pow_le_pow_right Nat.zero_lt_two hGap
    _ < seedAt (a * q) := Nat.lt_succ_self _
  let d := seedAt (a * q) / seedAt a
  have hMul : seedAt a * d = seedAt (a * q) := Nat.mul_div_cancel' hDvd
  rw [← hMul] at hGrow
  exact ⟨d, Nat.lt_of_mul_lt_mul_left hGrow, hMul.symm⟩

private theorem three_list_entries {L : List ℕ} (hLen : 3 ≤ L.length) :
    ∃ a d c rest, L = a :: d :: c :: rest := by
  cases L with
  | nil => simp at hLen
  | cons a rest =>
    cases rest with
    | nil => simp at hLen
    | cons d rest =>
      cases rest with
      | nil => simp at hLen
      | cons c rest => exact ⟨a, d, c, rest, rfl⟩

/-- Three prime factors of half the binary exponent force two exterior seed primes above `2 ^ 1257`. -/
theorem core45_two_very_large_binary_factors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    T.card ≤ 14 → 3 ≤ (m / 2).primeFactorsList.length →
    ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p ∣ (2 ^ m + 1) / 5 ∧ q ∣ (2 ^ m + 1) / 5 ∧
      2 ^ 1257 < p ∧ 2 ^ 1257 < q := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let X := (2 ^ m + 1) / 5
  let A := (m / 2).primeFactorsList
  change T.card ≤ 14 → 3 ≤ A.length → _
  intro hCount hLen
  obtain ⟨a, d, c, rest, hList⟩ := three_list_entries hLen
  have hBounds (j : ℕ) (hj : j ∈ A) : Odd j ∧ 2503 ≤ j := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hj
    have hLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hPrime
      (Nat.dvd_of_mem_primeFactorsList hj)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLo⟩
  obtain ⟨haOdd, haLo⟩ := hBounds a (by simp [hList])
  obtain ⟨hdOdd, hdLo⟩ := hBounds d (by simp [hList])
  obtain ⟨hcOdd, hcLo⟩ := hBounds c (by simp [hList])
  have hProdLo : 4 ≤ a * d := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul (by omega : 4 ≤ a) (by omega : 1 ≤ d)
  obtain ⟨d₁, hLarge₁, hStep₁⟩ := very_large_seed_quotient (by omega : 4 ≤ a) hdOdd hdLo
  obtain ⟨d₂, hLarge₂, hStep₂⟩ := very_large_seed_quotient hProdLo hcOdd hcLo
  have hFive : 5 ∣ seedAt a := by
    simpa only [show seedAt 1 = 5 by decide, Nat.one_mul] using
      seed_dvd_at_odd_multiple (a := 1) haOdd
  obtain ⟨k, hk⟩ := hFive
  have hDvdPrefix : 5 * (d₁ * d₂) ∣ seedAt (a * d * c) := by
    refine ⟨k, ?_⟩
    rw [hStep₂, hStep₁, hk]
    ac_rfl
  have hHalf : m / 2 ≠ 0 := by dsimp [m]; omega
  have hPrefixHalf : a * d * c ∣ m / 2 := by
    refine ⟨rest.prod, ?_⟩
    rw [← show A.prod = m / 2 from Nat.prod_primeFactorsList hHalf, hList]
    simp only [List.prod_cons]
    ac_rfl
  have hHalfDvd : m / 2 ∣ m := ⟨2, by dsimp [m]; omega⟩
  have hSeedDvd : seedAt (a * d * c) ∣ 2 ^ m + 1 :=
    binary_seed_dvd_of_odd_index hm4 ((haOdd.mul hdOdd).mul hcOdd) (hPrefixHalf.trans hHalfDvd)
  have hQuotientDvd : ([d₁, d₂] : List ℕ).prod ∣ X := by
    change (d₁ * (d₂ * 1)) ∣ X
    rw [Nat.mul_one]
    exact Nat.dvd_div_of_mul_dvd (hDvdPrefix.trans hSeedDvd)
  have hX : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  have hLarge : ∀ x ∈ ([d₁, d₂] : List ℕ), ((2 : ℕ) ^ 1257) ^ 14 < x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hLarge₁
    · exact hLarge₂
  have two_pow_pos (j : ℕ) : 0 < (2 : ℕ) ^ j := Nat.pow_pos (n := j) Nat.zero_lt_two
  have hCutPos := two_pow_pos 1257
  obtain ⟨V, hSub, hCard, hInfo⟩ :=
    separate_large_list_factors (T := T) (D := [d₁, d₂]) (K := 14) (L := 2 ^ 1257)
      hPrime hCount hCutPos hLarge (hQuotientDvd.trans hX)
  obtain ⟨p, q, hNe, hSet⟩ := Finset.card_eq_two.mp hCard
  have hp : p ∈ V := by rw [hSet]; exact Finset.mem_insert_self _ _
  have hq : q ∈ V := by rw [hSet]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact ⟨p, hSub hp, q, hSub hq, hNe, (hInfo p hp).1.trans hQuotientDvd,
    (hInfo q hq).1.trans hQuotientDvd, (hInfo p hp).2, (hInfo q hq).2⟩

end OMA.Erdos1052Z11TwoVeryLargeBinaryFactors
