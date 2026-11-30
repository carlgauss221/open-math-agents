import Erdos1052Z11LargeNonseedAtFourteen
import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourteenTailCap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11LargeNonseedAtFourteen (core45_large_nonseed_at_fourteen)
open OMA.Erdos1052Z11AbundanceTailWithFourLarge (abundance_tail_le_pow_of_large_group)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private W from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap

set_option maxRecDepth 13000
set_option maxHeartbeats 3500000

/-- Three large exteriors save two places in the weight bound after adjoining a close prime. -/
theorem near_fourteen_tail_cap_through_10_pow_38 {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let D := insert c C
    (P \ C).card ≤ 14 → D ⊆ P ∧ ∃ H ⊆ P \ D, H.card = 3 ∧ (∀ p ∈ H, 10 ^ 39 ≤ p) ∧
      ∀ (A : Finset ℕ) (j L : ℕ), D ⊆ A → A ⊆ P → A.card = D.card + j →
        (∀ p ∈ A \ D, p < 10 ^ 39) → 0 < L → L ≤ 10 ^ 38 →
        (∀ p ∈ P \ A, L ≤ p) → (∏ p ∈ P \ A, W p) ≤ W L ^ (11 - j) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  change (P \ C).card ≤ 14 → _
  intro hCount
  obtain ⟨_, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hcC, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨hc2, Nat.mem_primeFactors.mpr ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩,
    by simpa using hc11⟩
  have hcSmall : c < 10 ^ 39 := (by decide +kernel : ∀ p ∈ closePrimes, p < 10 ^ 39) c hc
  obtain ⟨p, hp, q, hq, r, hr, hpq, hrp, hrq, _, _, hpLarge, hqLarge, _, _, _, hrLarge, _, _⟩ :=
    core45_large_nonseed_at_fourteen h hS hm4 he4 hb hCore he382 hCount
  let H : Finset ℕ := {r, q, p}
  have hHT : H ⊆ P \ C := Finset.insert_subset hr (Finset.insert_subset hq
    (Finset.singleton_subset_iff.mpr hp))
  have hHCard : H.card = 3 := by
    have hrNot : r ∉ ({q, p} : Finset ℕ) := by simp [hrp, hrq]
    rw [show H = insert r {q, p} from rfl, Finset.card_insert_of_notMem hrNot, Finset.card_pair hpq.symm]
  have hBig : ∀ x ∈ H, 10 ^ 39 ≤ x := by
    intro x hx
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 208).trans hrLarge.le
    · exact hqLarge.le
    · exact (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 52).trans hpLarge.le
  have hHD : H ⊆ P \ D := by
    intro x hx
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp (hHT hx)
    refine Finset.mem_sdiff.mpr ⟨hxP, fun hxD => ?_⟩
    rcases Finset.mem_insert.mp hxD with hxc | hxC'
    · exact hcSmall.not_ge (hxc ▸ hBig x hx)
    · exact hxC hxC'
  refine ⟨Finset.insert_subset hcP hCP, H, hHD, hHCard, hBig, ?_⟩
  intro A j L _ hAP hASize hSmall hL hLHi hFloor
  have hHA : H ⊆ P \ A := by
    intro x hx
    obtain ⟨hxP, hxD⟩ := Finset.mem_sdiff.mp (hHD hx)
    exact Finset.mem_sdiff.mpr ⟨hxP, fun hxA =>
      (hSmall x (Finset.mem_sdiff.mpr ⟨hxA, hxD⟩)).not_ge (hBig x hx)⟩
  have hRest : (P \ A).card ≤ (11 - j) + 2 := by
    have hCsplit : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCP
    have hAsplit : (P \ A).card + A.card = P.card := Finset.card_sdiff_add_card_eq_card hAP
    have hDSize : D.card = C.card + 1 := Finset.card_insert_of_notMem hcC
    have hASize' : A.card = C.card + 1 + j := calc
      _ = D.card + j := hASize
      _ = _ := by rw [hDSize]
    omega
  refine abundance_tail_le_pow_of_large_group hHA (by omega) hRest hBig
    (by decide) hL hFloor ?_
  rw [hHCard]
  exact (by decide +kernel : W (10 ^ 39) ^ 3 ≤ W (10 ^ 38)).trans
    (weight_antitone_of_pos hL hLHi)

/-- Three large exteriors save two places in the weight bound at the smaller floors. -/
theorem near_fourteen_tail_cap {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let D := insert c C
    (P \ C).card ≤ 14 → D ⊆ P ∧ ∃ H ⊆ P \ D, H.card = 3 ∧ (∀ p ∈ H, 10 ^ 39 ≤ p) ∧
      ∀ (A : Finset ℕ) (j L : ℕ), D ⊆ A → A ⊆ P → A.card = D.card + j →
        (∀ p ∈ A \ D, p < 10 ^ 39) → 0 < L → L ≤ 3 * 10 ^ 37 →
        (∀ p ∈ P \ A, L ≤ p) → (∏ p ∈ P \ A, W p) ≤ W L ^ (11 - j) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  change (P \ C).card ≤ 14 → _
  intro hCount
  obtain ⟨hDP, H, hH, hHCard, hBig, hTail⟩ :=
    near_fourteen_tail_cap_through_10_pow_38 h hS hm4 he4 hb hCore hc hcD he382 hCount
  refine ⟨hDP, H, hH, hHCard, hBig, ?_⟩
  intro A j L hDA hAP hASize hSmall hL hLHi hFloor
  exact hTail A j L hDA hAP hASize hSmall hL (hLHi.trans (by decide)) hFloor

end OMA.Erdos1052Z11NearFourteenTailCap
