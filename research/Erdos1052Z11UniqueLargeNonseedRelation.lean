import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11SixLargeShortEleven
import Erdos1052Z11SeedExponentRatios

namespace OMA.Erdos1052Z11UniqueLargeNonseedRelation

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (core45_five_large_support_distribution)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_direct_eleven_supplier_of_unique_large_nonseed)
open OMA.Erdos1052Z11SixLargeShortEleven (core45_eleven_ge_838_of_five_large)
open OMA.Erdos1052Z11SeedExponentRatios (binary_exponent_le_of_power_le_eleven)

set_option maxRecDepth 14000
set_option maxHeartbeats 4500000

/-- A single large prime supplied by neither seed carries the residual binary
weight. Its eleven supplier bounds the eleven exponent below in terms of m. -/
theorem core45_unique_nonseed_half_index_relation {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 → N.card ≤ 1 →
      15051 * (2 * (m / 2) - 2321) ≤ 104140 * (e / 2) := by
  dsimp only
  intro hCount hG hN
  let m := padicValNat 2 n
  let e := n.factorization 11
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change 15051 * (2 * (m / 2) - 2321) ≤ 104140 * (e / 2)
  have he838 := core45_eleven_ge_838_of_five_large h hS hm4 he4 hb hCore hCount hG
  by_cases hm : m ≤ 2321
  · have hZero : 2 * (m / 2) - 2321 = 0 := by omega
    simp [hZero]
  obtain ⟨r, _, y, _, _, _, hy, hOrder, hrDvd, _⟩ :=
    core45_direct_eleven_supplier_of_unique_large_nonseed h hS hm4 he4 hb hCore he838 hCount hG hN
  have hBound : (2 : ℕ) ^ (m - 2321) * 2 ≤ 11 ^ e * 2 := calc
    _ = 2 ^ (m - 2320) := by rw [← pow_succ, show m - 2321 + 1 = m - 2320 by omega]
    _ ≤ r + 1 := Nat.le_of_dvd (by positivity) hrDvd
    _ ≤ y := hOrder
    _ ≤ 1 + 11 ^ e := Nat.le_of_dvd (by positivity) hy
    _ ≤ _ := by have : 1 ≤ (11 : ℕ) ^ e := Nat.one_le_pow _ _ (by decide); omega
  have hRelation := binary_exponent_le_of_power_le_eleven
    ((Nat.mul_le_mul_right_iff (by decide : 0 < (2 : ℕ))).mp hBound)
  omega

/-- The three support patterns, with the sharper relation in the two singleton cases. -/
theorem core45_five_large_support_cases_with_lower_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 →
      (B.card = 2 ∧ E.card = 1 ∧ N.card = 2) ∨
      (((B.card = 2 ∧ E.card = 2) ∨ (B.card = 3 ∧ E.card = 1)) ∧
        N.card = 1 ∧ 15051 * (2 * (m / 2) - 2321) ≤ 104140 * (e / 2)) := by
  dsimp only
  intro hCount hG
  rcases core45_five_large_support_distribution h hS hm4 he4 hb hCore hCount hG with
    hTwo | ⟨hB, hE, hSingle⟩ | ⟨hB, hE, hSingle⟩
  · exact Or.inl hTwo
  · exact Or.inr ⟨Or.inl ⟨hB, hE⟩, hSingle,
      core45_unique_nonseed_half_index_relation h hS hm4 he4 hb hCore hCount hG hSingle.le⟩
  · exact Or.inr ⟨Or.inr ⟨hB, hE⟩, hSingle,
      core45_unique_nonseed_half_index_relation h hS hm4 he4 hb hCore hCount hG hSingle.le⟩

#print axioms core45_unique_nonseed_half_index_relation
#print axioms core45_five_large_support_cases_with_lower_bound

end OMA.Erdos1052Z11UniqueLargeNonseedRelation
