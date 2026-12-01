import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallPrimesOfCompositeSeedBlocks

open scoped BigOperators
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

set_option exponentiation.threshold 1024

private theorem no_common_prime_divisor {p A B : ℕ}
    (hp : p.Prime) (hCoprime : A.Coprime B) (hpA : p ∣ A) : ¬ p ∣ B :=
  hp.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hpA)

private theorem factor_filter_card_one {G : Finset ℕ} {A B qA qB : ℕ}
    (hPrime : ∀ p ∈ G, p.Prime) (hPair : G.filter (fun p => p ∣ A * B) = {qA, qB})
    (hCoprime : A.Coprime B) (hqA : qA ∈ G) (hqADvd : qA ∣ A) (hqBDvd : qB ∣ B) :
    (G.filter (fun p => p ∣ A)).card = 1 := by
  have hSet : G.filter (fun p => p ∣ A) = {qA} := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpG, hpA⟩ := Finset.mem_filter.mp hp
      have hpPair : p ∈ G.filter (fun p => p ∣ A * B) :=
        Finset.mem_filter.mpr ⟨hpG, hpA.trans (dvd_mul_right A B)⟩
      rcases Finset.mem_insert.mp (hPair ▸ hpPair) with hEq | hOther
      · exact Finset.mem_singleton.mpr hEq
      · have hEq := Finset.mem_singleton.mp hOther
        exact (no_common_prime_divisor (hPrime p hpG) hCoprime hpA (hEq.symm ▸ hqBDvd)).elim
    · intro hp
      rcases Finset.mem_singleton.mp hp with rfl
      exact Finset.mem_filter.mpr ⟨hqA, hqADvd⟩
  rw [hSet, Finset.card_singleton]

/-- A composite divisor of a squarefree prime product with a single
large prime divisor also has a small prime divisor. -/
theorem small_prime_of_composite_with_one_large {T : Finset ℕ} {Y : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (_hYOne : 1 < Y) (hYNotPrime : ¬ Y.Prime)
    (hYDvd : Y ∣ ∏ p ∈ T, p)
    (hYCard : ((T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ Y)).card = 1) :
    ∃ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p ∣ Y := by
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  change ∃ p ∈ S, p ∣ Y
  change (G.filter (fun p => p ∣ Y)).card = 1 at hYCard
  by_contra! hNone
  have hSupport : T.filter (fun p => p ∣ Y) = G.filter (fun p => p ∣ Y) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hp
      have hpLarge : 10 ^ 45 < p := by
        by_contra! hpSmall
        exact hNone p (Finset.mem_filter.mpr ⟨hpT, hpSmall⟩) hpY
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpLarge⟩, hpY⟩
    · intro hp
      obtain ⟨hpG, hpY⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpG).1, hpY⟩
  obtain ⟨p, hSingleton⟩ := Finset.card_eq_one.mp hYCard
  have hpSupport : p ∈ G.filter (fun q => q ∣ Y) :=
    hSingleton.symm ▸ Finset.mem_singleton_self p
  have hpT := (Finset.mem_filter.mp (Finset.mem_filter.mp hpSupport).1).1
  have hYEq := prime_divisor_filter_product_eq hPrime hYDvd
  rw [hSupport, hSingleton, Finset.prod_singleton] at hYEq
  exact hYNotPrime (hYEq ▸ hPrime p hpT)

/-- Two binary blocks larger than the small exterior product, with exactly
two large prime divisors between them, each have one large prime divisor. -/
theorem binary_blocks_have_one_large_each {T : Finset ℕ} {A B : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hABDvd : A * B ∣ ∏ p ∈ T, p)
    (hSmall : (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ 10 ^ 361)
    (hALarge : 10 ^ 361 < A) (hBLarge : 10 ^ 361 < B)
    (hABCard : ((T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ A * B)).card = 2) :
    let G := T.filter (fun p => 10 ^ 45 < p)
    (G.filter (fun p => p ∣ A)).card = 1 ∧ (G.filter (fun p => p ∣ B)).card = 1 := by
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let Q := G.filter (fun p => p ∣ A * B)
  change (∏ p ∈ S, p) ≤ 10 ^ 361 at hSmall
  change Q.card = 2 at hABCard
  change (G.filter (fun p => p ∣ A)).card = 1 ∧ (G.filter (fun p => p ∣ B)).card = 1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrime p (Finset.mem_filter.mp hp).1
  have hSTD : S ⊆ T := Finset.filter_subset _ _
  have hOutside : T \ S = G := by
    ext p
    simp only [S, G, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
    tauto
  have hADvd : A ∣ ∏ p ∈ T, p := (dvd_mul_right A B).trans hABDvd
  have hBDvd : B ∣ ∏ p ∈ T, p := (dvd_mul_left B A).trans hABDvd
  have hABCoprime := coprime_of_mul_dvd_prime_product hPrime hABDvd
  obtain ⟨qA, hqA, hqADvd⟩ :=
    exists_factor_outside_prefix hSTD hPrime hADvd (hSmall.trans_lt hALarge)
  obtain ⟨qB, hqB, hqBDvd⟩ :=
    exists_factor_outside_prefix hSTD hPrime hBDvd (hSmall.trans_lt hBLarge)
  rw [hOutside] at hqA hqB
  have hqNe : qA ≠ qB := fun hEq =>
    no_common_prime_divisor (hPrimeG qA hqA) hABCoprime hqADvd (hEq.symm ▸ hqBDvd)
  have hqAQ : qA ∈ Q :=
    Finset.mem_filter.mpr ⟨hqA, hqADvd.trans (dvd_mul_right A B)⟩
  have hqBQ : qB ∈ Q :=
    Finset.mem_filter.mpr ⟨hqB, hqBDvd.trans (dvd_mul_left B A)⟩
  have hPair : Q = {qA, qB} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hqAQ (Finset.singleton_subset_iff.mpr hqBQ)) (by
      rw [hABCard, Finset.card_pair hqNe])).symm
  have hACard : (G.filter (fun p => p ∣ A)).card = 1 :=
    factor_filter_card_one hPrimeG hPair hABCoprime hqA hqADvd hqBDvd
  have hPairComm : G.filter (fun p => p ∣ B * A) = {qB, qA} := by
    rw [Nat.mul_comm B A, Finset.pair_comm qB qA]
    exact hPair
  have hBCard : (G.filter (fun p => p ∣ B)).card = 1 :=
    factor_filter_card_one hPrimeG hPairComm hABCoprime.symm hqB hqBDvd hqADvd
  exact ⟨hACard, hBCard⟩

/-- Two composite binary blocks with two large prime divisors between them
and a composite eleven block with one large prime divisor force three
distinct small prime divisors. -/
theorem three_distinct_small_primes_of_composite_seed_blocks {T : Finset ℕ} {A B Y : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hProductDvd : A * B * Y ∣ ∏ p ∈ T, p)
    (hSmall : (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ 10 ^ 361)
    (hALarge : 10 ^ 361 < A) (hBLarge : 10 ^ 361 < B)
    (hANotPrime : ¬ A.Prime) (hBNotPrime : ¬ B.Prime)
    (hYNotPrime : ¬ Y.Prime) (hYOne : 1 < Y)
    (hABCard : ((T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ A * B)).card = 2)
    (hYCard : ((T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ Y)).card = 1) :
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    ∃ pA ∈ S, ∃ pB ∈ S, ∃ pY ∈ S,
      pA ∣ A ∧ pB ∣ B ∧ pY ∣ Y ∧ pA ≠ pB ∧ pA ≠ pY ∧ pB ≠ pY := by
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change ∃ pA ∈ S, ∃ pB ∈ S, ∃ pY ∈ S,
    pA ∣ A ∧ pB ∣ B ∧ pY ∣ Y ∧ pA ≠ pB ∧ pA ≠ pY ∧ pB ≠ pY
  have hABDvd : A * B ∣ ∏ p ∈ T, p := (dvd_mul_right (A * B) Y).trans hProductDvd
  have hADvd : A ∣ ∏ p ∈ T, p := (dvd_mul_right A B).trans hABDvd
  have hBDvd : B ∣ ∏ p ∈ T, p := (dvd_mul_left B A).trans hABDvd
  have hYDvd : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y (A * B)).trans hProductDvd
  have hABCoprime := coprime_of_mul_dvd_prime_product hPrime hABDvd
  have hYCoprime := coprime_of_mul_dvd_prime_product hPrime hProductDvd
  obtain ⟨hACard, hBCard⟩ :=
    binary_blocks_have_one_large_each hPrime hABDvd hSmall hALarge hBLarge hABCard
  have hOne : (1 : ℕ) ≤ 10 ^ 361 := by decide +kernel
  obtain ⟨pA, hpA, hpADvd⟩ := small_prime_of_composite_with_one_large
    hPrime (hOne.trans_lt hALarge) hANotPrime hADvd hACard
  obtain ⟨pB, hpB, hpBDvd⟩ := small_prime_of_composite_with_one_large
    hPrime (hOne.trans_lt hBLarge) hBNotPrime hBDvd hBCard
  obtain ⟨pY, hpY, hpYDvd⟩ := small_prime_of_composite_with_one_large
    hPrime hYOne hYNotPrime hYDvd hYCard
  have hpAPrime := hPrime pA (Finset.mem_filter.mp hpA).1
  have hpBPrime := hPrime pB (Finset.mem_filter.mp hpB).1
  refine ⟨pA, hpA, pB, hpB, pY, hpY, hpADvd, hpBDvd, hpYDvd, ?_, ?_, ?_⟩
  · intro hEq
    exact no_common_prime_divisor hpAPrime hABCoprime hpADvd (hEq.symm ▸ hpBDvd)
  · intro hEq
    exact no_common_prime_divisor hpAPrime hYCoprime (hpADvd.trans (dvd_mul_right A B))
      (hEq.symm ▸ hpYDvd)
  · intro hEq
    exact no_common_prime_divisor hpBPrime hYCoprime (hpBDvd.trans (dvd_mul_left B A))
      (hEq.symm ▸ hpYDvd)

#print axioms small_prime_of_composite_with_one_large
#print axioms binary_blocks_have_one_large_each
#print axioms three_distinct_small_primes_of_composite_seed_blocks

end OMA.Erdos1052Z11SmallPrimesOfCompositeSeedBlocks
