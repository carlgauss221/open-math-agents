import Erdos1052Z11FiveLargeElevenSupplier
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeNonseedSupplierFacts

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11GeneralSupplierObstructions (no_sophie_factor_supplier_of_relative_loss)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

/-- Large exterior primes outside both seeds have a successor supplier.
A sufficiently large binary weight excludes both Sophie factors as possible sources. -/
theorem core45_nonseed_supplier_facts_of_weight_cutoff {n b loss : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (_he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHigh : 12 * (loss + 6) ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let w := fun p => padicValNat 2 (p + 1)
    let L := m / 3 - loss
    (∀ p ∈ G, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1) ∧
    (∀ r ∈ N, L ≤ w r → ∀ p ∈ G, r ∣ p + 1 → ¬ p ∣ 2 ^ m + 1) ∧
    (∀ p ∈ G, p ∣ 2 ^ m + 1 → p ≤ 2 ^ (m / 2 + 1)) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let w := fun p => padicValNat 2 (p + 1)
  let L := m / 3 - loss
  let relativeLoss := m / 2 - L
  change
    (∀ p ∈ G, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1) ∧
    (∀ r ∈ N, L ≤ w r → ∀ p ∈ G, r ∣ p + 1 → ¬ p ∣ 2 ^ m + 1) ∧
    (∀ p ∈ G, p ∣ 2 ^ m + 1 → p ≤ 2 ^ (m / 2 + 1))
  change 12 * (loss + 6) ≤ m at hmHigh
  change m % 4 = 2 at hm4
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ≠ 2 :=
    hP p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  obtain ⟨A, B, hEq, hALo, hBLo, hAHi, hBHi, hAMod, hBMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega : 6 ≤ m)
  have hFactors {p : ℕ} (hp : p ∈ G) (hDiv : p ∣ 2 ^ m + 1) : p ∣ A ∨ p ∣ B := by
    rw [hEq] at hDiv
    exact (hG p hp).1.dvd_mul.mp hDiv
  have hLower : m / 4 + 6 ≤ L := by
    dsimp only [L]
    omega
  have hLoss : relativeLoss + 5 ≤ m / 4 := by
    dsimp only [relativeLoss]
    omega
  have hExponent : m / 2 - relativeLoss = L := by
    dsimp only [relativeLoss, L]
    omega
  refine ⟨hG, fun p hp => core45_large_nonseed_has_successor_supplier h hS hb hCore hp, ?_, ?_⟩
  · intro r hr hWeight p hp hSup hDiv
    have hrPos := (hG r (Finset.mem_filter.mp hr).1).1.pos
    have hpPos := (hG p hp).1.pos
    have hPow : (2 : ℕ) ^ (m / 2 - relativeLoss) ∣ r + 1 := by
      rw [hExponent]
      exact (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd
    rcases hFactors hp hDiv with hA | hB
    · exact no_sophie_factor_supplier_of_relative_loss hLoss hpPos hrPos hAHi hAMod hA hPow hSup
    · exact no_sophie_factor_supplier_of_relative_loss hLoss hpPos hrPos hBHi hBMod hB hPow hSup
  · intro p hp hDiv
    rcases hFactors hp hDiv with hA | hB
    · exact (Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hALo) hA).trans hAHi
    · exact (Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hBLo) hB).trans hBHi

/-- Large exterior primes outside both seeds have a successor supplier.
A sufficiently large binary weight excludes both Sophie factors as possible sources. -/
theorem core45_nonseed_supplier_facts_of_high_m {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (_he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHigh : 10000 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let w := fun p => padicValNat 2 (p + 1)
    let L := m / 3 - 724
    (∀ p ∈ G, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1) ∧
    (∀ r ∈ N, L ≤ w r → ∀ p ∈ G, r ∣ p + 1 → ¬ p ∣ 2 ^ m + 1) ∧
    (∀ p ∈ G, p ∣ 2 ^ m + 1 → p ≤ 2 ^ (m / 2 + 1)) :=
  core45_nonseed_supplier_facts_of_weight_cutoff (loss := 724)
    h hS hm4 _he4 hb hCore (by omega)

#print axioms core45_nonseed_supplier_facts_of_weight_cutoff
#print axioms core45_nonseed_supplier_facts_of_high_m

end OMA.Erdos1052Z11SixLargeNonseedSupplierFacts
