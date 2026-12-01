import Erdos1052Z11SixLargeRelativeElevenBound
import Erdos1052Z11ShortElevenChainResidue
import Erdos1052Z11EarlyElevenDoubleSupplierChecks
import Erdos1052Z11DoubleSupplierResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EarlyElevenDoubleCluster

open scoped BigOperators
open OMA.Erdos1052Z11SixLargeElevenSupplier (ShortSuccessorChain)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11EarlyElevenDoubleSupplierChecks (early_eleven_double_supplier_residues)
open OMA.Erdos1052Z11DoubleSupplierResidues (no_double_supplier_of_residues)
open private eleven_residue_at_exponent from Erdos1052Z11SixLargeRelativeElevenBound

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 10000

private theorem ordered_pair_of_card_two {C : Finset ℕ} (hCard : C.card = 2) :
    ∃ r q : ℕ, r < q ∧ C = {r, q} := by
  obtain ⟨r, q, hNe, hEq⟩ := Finset.card_eq_two.mp hCard
  rcases lt_or_gt_of_ne hNe with hrq | hqr
  · exact ⟨r, q, hrq, hEq⟩
  · exact ⟨q, r, hqr, hEq.trans (Finset.pair_comm r q)⟩

private theorem lt_of_dvd_odd_successor {p q : ℕ} (hp : p.Prime)
    (hpOdd : Odd p) (hqOdd : Odd q) (hDvd : p ∣ q + 1) : p < q := by
  obtain ⟨k, hk⟩ := hDvd
  have hParity := congrArg (fun t : ℕ => t % 2) hk
  change (q + 1) % 2 = (p * k) % 2 at hParity
  rw [Nat.mul_mod, Nat.odd_iff.mp hpOdd, one_mul, Nat.mod_mod] at hParity
  have hqMod := Nat.odd_iff.mp hqOdd
  have hkPos : 0 < k := Nat.pos_of_ne_zero fun hkZero => by simp [hkZero] at hk
  have hkTwo : 2 ≤ k := by omega
  have hLe : p * 2 ≤ q + 1 := by
    rw [hk]
    exact Nat.mul_le_mul_left p hkTwo
  have hpTwo := hp.two_le
  omega

private theorem weight_lt_residue_exponent {p y e : ℕ}
    (he : e = 898 ∨ e = 914 ∨ e = 1006) (he4 : e % 4 = 2)
    (hy : y ∣ (1 + 11 ^ e) / 122) (hChain : ShortSuccessorChain p y) :
    padicValNat 2 (p + 1) < 7 * e / 4 - 15 := by
  obtain ⟨hM, hYPos, hYBound, hYResidue⟩ :=
    eleven_residue_at_exponent (e := e) (by omega) (by omega) he4
  by_contra! hBig
  have hPow : (2 : ℕ) ^ (7 * e / 4 - 15) ∣ p + 1 :=
    (pow_dvd_pow 2 hBig).trans pow_padicValNat_dvd
  exact no_terminal_of_chain_of_residue hM hPow hYPos hYBound hYResidue hy hChain

/-- Two exterior primes that both lead to the same large eleven divisor have
combined binary successor weight at most 2875 in the three indicated cases. -/
theorem early_eleven_two_prime_cluster_weight_le {C : Finset ℕ} {y e : ℕ}
    (he : e = 898 ∨ e = 914 ∨ e = 1006) (he4 : e % 4 = 2)
    (hyPrime : y.Prime) (hyOdd : Odd y) (_hyFresh : y ∉ C)
    (hyY : y ∣ (1 + 11 ^ e) / 122) (hCard : C.card = 2)
    (hPrime : ∀ p ∈ C, p.Prime) (hOdd : ∀ p ∈ C, Odd p)
    (hNext : ∀ p ∈ C, ∃ q ∈ insert y C, p ∣ q + 1) :
    (∑ p ∈ C, padicValNat 2 (p + 1)) ≤ 2875 := by
  obtain ⟨r, q, hrq, hPair⟩ := ordered_pair_of_card_two hCard
  have hrC : r ∈ C := hPair.symm ▸ Finset.mem_insert_self r {q}
  have hqC : q ∈ C := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hNextIncreasing (p : ℕ) (hp : p ∈ C) :
      ∃ z ∈ insert y C, p < z ∧ p ∣ z + 1 := by
    obtain ⟨z, hz, hzDvd⟩ := hNext p hp
    have hzOdd : Odd z := (Finset.mem_insert.mp hz).elim
      (fun hEq => hEq.symm ▸ hyOdd) (hOdd z)
    exact ⟨z, hz, lt_of_dvd_odd_successor (hPrime p hp) (hOdd p hp) hzOdd hzDvd, hzDvd⟩
  have hqy : q < y ∧ q ∣ y + 1 := by
    obtain ⟨z, hz, hqz, hqDvd⟩ := hNextIncreasing q hqC
    rcases Finset.mem_insert.mp hz with hEq | hzC
    · subst z
      exact ⟨hqz, hqDvd⟩
    · rw [hPair] at hzC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
      rcases hzC with hEq | hEq <;> omega
  have hrEither : (r ∣ y + 1) ∨ (r ∣ q + 1) := by
    obtain ⟨z, hz, hrz, hrDvd⟩ := hNextIncreasing r hrC
    rcases Finset.mem_insert.mp hz with hEq | hzC
    · subst z
      exact Or.inl hrDvd
    · rw [hPair] at hzC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
      rcases hzC with hEq | hEq
      · omega
      · subst z
        exact Or.inr hrDvd
  have hrChain : ShortSuccessorChain r y := hrEither.elim
    (fun hrY => Or.inl ⟨hrq.trans hqy.1, hrY⟩)
    (fun hrQ => Or.inr (Or.inl ⟨q, hrq, hqy.1, hrQ, hqy.2⟩))
  have hShape : (r * q ∣ y + 1) ∨ (r ∣ q + 1 ∧ q ∣ y + 1) := by
    rcases hrEither with hrY | hrQ
    · have hCoprime : r.Coprime q := (hPrime r hrC).coprime_iff_not_dvd.mpr
        (fun hDvd => hrq.ne ((Nat.prime_dvd_prime_iff_eq (hPrime r hrC) (hPrime q hqC)).mp hDvd))
      exact Or.inl (hCoprime.mul_dvd_of_dvd_of_dvd hrY hqy.2)
    · exact Or.inr ⟨hrQ, hqy.2⟩
  let u := padicValNat 2 (r + 1)
  let v := padicValNat 2 (q + 1)
  let Y := (1 + 11 ^ e) / 122
  have huCap : u < 7 * e / 4 - 15 := weight_lt_residue_exponent he he4 hyY hrChain
  have hvCap : v < 7 * e / 4 - 15 := weight_lt_residue_exponent he he4 hyY (Or.inl hqy)
  rw [hPair, Finset.sum_pair hrq.ne]
  change u + v ≤ 2875
  by_contra! hHigh
  have hu : 1000 ≤ u := by omega
  have hv : 1000 ≤ v := by omega
  have hSum : 2876 ≤ u + v := by omega
  have hrPow : (2 : ℕ) ^ u ∣ r + 1 := pow_padicValNat_dvd
  have hqPow : (2 : ℕ) ^ v ∣ q + 1 := pow_padicValNat_dvd
  obtain ⟨hYBound, hResLo, hResHi⟩ := early_eleven_double_supplier_residues he
  have hSize : 16 * Y ≤ 2 ^ (u + v) * 2 ^ 750 := calc
    _ ≤ 2 ^ (2876 + 750) := hYBound
    _ = 2 ^ 2876 * 2 ^ 750 := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hSum)
  exact no_double_supplier_of_residues hu hv (by decide : 1 ≤ (1000 : ℕ))
    (hOdd r hrC) (hOdd q hqC) hrPow hqPow hyY hyPrime.pos hSize hResLo hResHi hShape

#print axioms early_eleven_two_prime_cluster_weight_le

end OMA.Erdos1052Z11EarlyElevenDoubleCluster
