import Erdos1052Z11NearSixteenTailCap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEffectiveTailCap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearSixteenTailCap (near_sixteen_tail_cap)
open private W from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private abundance_tail_le_pow_of_grouped_weights from Erdos1052Z11AbundanceTailWithFourLarge

/-- The tail budget used by the close-profile catalogue. -/
def NearEffectiveTailCap (P D : Finset ℕ) : Prop :=
  ∀ (A : Finset ℕ) (j L : ℕ), D ⊆ A → A ⊆ P → A.card = D.card + j →
    (∀ p ∈ A \ D, p < 10 ^ 39) → 0 < L → L ≤ 10 ^ 38 →
    (∀ p ∈ P \ A, L ≤ p) → (∏ p ∈ P \ A, W p) ≤ W L ^ (11 - j)

set_option maxRecDepth 13000
set_option maxHeartbeats 4500000

/-- At sixteen exterior primes, grouping five large primes saves four
places and yields the effective budget of the fourteen-exterior case. -/
theorem near_sixteen_effective_tail_cap_of_five_large {n b c : ℕ} {H : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let D := insert c C
    (P \ C).card ≤ 16 → H ⊆ P \ C → H.card = 5 → (∀ p ∈ H, 10 ^ 64 ≤ p) →
      D ⊆ P ∧ NearEffectiveTailCap P D := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  change (P \ C).card ≤ 16 → _
  intro hCount hH hHCard hBig
  have hDP : D ⊆ P := (near_sixteen_tail_cap h hS hm4 he4 hb hCore hc hcD he382 hCount).1
  have hCP : C ⊆ P := (Finset.subset_insert c C).trans hDP
  have hcNot : c ∉ C := (near_core_data hb hc).1
  have hcSmall : c < (10 : ℕ) ^ 64 :=
    (by decide +kernel : ∀ c ∈ closePrimes, c < (10 : ℕ) ^ 64) c hc
  refine ⟨hDP, ?_⟩
  intro A j L _ hAP hACard hSmall hL hLHi hFloor
  have hHOut : H ⊆ P \ A := by
    intro p hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hH hp)
    refine Finset.mem_sdiff.mpr ⟨hpP, fun hpA => ?_⟩
    by_cases hpD : p ∈ D
    · rcases Finset.mem_insert.mp hpD with rfl | hpC'
      · exact hcSmall.not_ge (hBig _ hp)
      · exact hpC hpC'
    · exact ((hSmall p (Finset.mem_sdiff.mpr ⟨hpA, hpD⟩)).trans_le
        (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 64)).not_ge (hBig p hp)
  have hDCard : D.card = C.card + 1 := Finset.card_insert_of_notMem hcNot
  have hCsplit : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCP
  have hAsplit : (P \ A).card + A.card = P.card := Finset.card_sdiff_add_card_eq_card hAP
  change A.card = D.card + j at hACard
  have hCard : (P \ A).card + 1 ≤ (11 - j) + H.card := by omega
  have hGroup : W (10 ^ 64) ^ H.card ≤ W L := by
    rw [hHCard]
    exact (by decide +kernel : W (10 ^ 64) ^ 5 ≤ W (10 ^ 38)).trans
      (weight_antitone_of_pos hL hLHi)
  exact abundance_tail_le_pow_of_grouped_weights hHOut hCard hBig (by decide) hL hFloor hGroup

#print axioms near_sixteen_effective_tail_cap_of_five_large

end OMA.Erdos1052Z11NearEffectiveTailCap
