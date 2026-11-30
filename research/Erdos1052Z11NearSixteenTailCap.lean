import Erdos1052Z11TwoLargeSeedExteriorsAtSixteen
import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenTailCap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11TwoLargeSeedExteriorsAtSixteen (core45_two_large_seed_exteriors_at_sixteen)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11AbundanceTailWithFourLarge (abundance_tail_le_pow_of_large_group)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private W from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private two_pow_dvd_of_binary_weight lower_of_two_pow_dvd from Erdos1052Z11LargeNonseedAtFourteen
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

/-- The three large exteriors fit under one floor weight through `31 * 10^30`. -/
theorem near_sixteen_tail_cap_through_31e30 {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let D := insert c C
    (P \ C).card ≤ 16 → D ⊆ P ∧ ∃ H ⊆ P \ D, H.card = 3 ∧ (∀ p ∈ H, 10 ^ 32 ≤ p) ∧
      ∀ (A : Finset ℕ) (j L : ℕ), D ⊆ A → A ⊆ P → A.card = D.card + j →
        (∀ p ∈ A \ D, p < 10 ^ 32) → 0 < L → L ≤ 31 * 10 ^ 30 →
        (∀ p ∈ P \ A, L ≤ p) → (∏ p ∈ P \ A, W p) ≤ W L ^ (13 - j) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hcC, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨hc2, Nat.mem_primeFactors.mpr ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩,
    by simpa using hc11⟩
  have hcSmall : c < 10 ^ 32 := (by decide +kernel : ∀ p ∈ closePrimes, p < 10 ^ 32) c hc
  obtain ⟨p, hp, q, hq, hpq, hpX, hqY, hpLarge, hqLarge⟩ :=
    core45_two_large_seed_exteriors_at_sixteen h hS hm4 he4 hb hCore he382 hCount
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨r, hr, hrWeight, hrNoX, hrNoY, _⟩ :=
    nonseed_after_prefix_of_budget (U := ∅) (A := 0) (k := 16) (L := 289)
      hP E hm4 he4 hb hCP (Finset.empty_subset _) (by change (T \ (∅ : Finset ℕ)).card ≤ 16; rwa [Finset.sdiff_empty]) (by simp)
      ((by decide : 379 + 0 + 16 * 289 < 5006).trans_le hmLo) (by decide)
  have hrLarge : (10 : ℕ) ^ 32 < r :=
    lower_of_two_pow_dvd (k := 290) (by decide +kernel) (two_pow_dvd_of_binary_weight hrWeight)
  have hrT : r ∈ T := (Finset.mem_sdiff.mp hr).1
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hrp : r ≠ p := fun hEq =>
    hrNoX (hEq.symm ▸ hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hrq : r ≠ q := fun hEq =>
    hrNoY (hEq.symm ▸ hqY.trans (Nat.div_dvd_of_dvd h122))
  let H : Finset ℕ := {r, q, p}
  have hHT : H ⊆ T := Finset.insert_subset hrT (Finset.insert_subset hq
    (Finset.singleton_subset_iff.mpr hp))
  have hHCard : H.card = 3 := by
    have hrNot : r ∉ ({q, p} : Finset ℕ) := by simp [hrp, hrq]
    rw [show H = insert r {q, p} from rfl, Finset.card_insert_of_notMem hrNot, Finset.card_pair hpq.symm]
  have hBig : ∀ x ∈ H, 10 ^ 32 ≤ x := by
    intro x hx
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hrLarge.le
    · exact hqLarge.le
    · exact (by decide : (10 : ℕ) ^ 32 ≤ 10 ^ 52).trans hpLarge.le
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
  have hRest : (P \ A).card ≤ (13 - j) + 2 := by
    have hCsplit : T.card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCP
    have hAsplit : (P \ A).card + A.card = P.card := Finset.card_sdiff_add_card_eq_card hAP
    have hDSize : D.card = C.card + 1 := Finset.card_insert_of_notMem hcC
    have hASize' : A.card = C.card + 1 + j := calc
      _ = D.card + j := hASize
      _ = _ := by rw [hDSize]
    omega
  refine abundance_tail_le_pow_of_large_group hHA (by omega) hRest hBig
    (by decide) hL hFloor ?_
  rw [hHCard]
  exact (by decide +kernel : W (10 ^ 32) ^ 3 ≤ W (31 * 10 ^ 30)).trans
    (weight_antitone_of_pos hL hLHi)

/-- Three large exteriors reduce the number of abundance factors needed
for each tail bound after a close prime has been adjoined. -/
theorem near_sixteen_tail_cap {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let D := insert c C
    (P \ C).card ≤ 16 → D ⊆ P ∧ ∃ H ⊆ P \ D, H.card = 3 ∧ (∀ p ∈ H, 10 ^ 32 ≤ p) ∧
      ∀ (A : Finset ℕ) (j L : ℕ), D ⊆ A → A ⊆ P → A.card = D.card + j →
        (∀ p ∈ A \ D, p < 10 ^ 32) → 0 < L → L ≤ 2 * 10 ^ 31 →
        (∀ p ∈ P \ A, L ≤ p) → (∏ p ∈ P \ A, W p) ≤ W L ^ (13 - j) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  change (P \ C).card ≤ 16 → _
  intro hCount
  obtain ⟨hDP, H, hH, hHCard, hHBig, hCap⟩ :=
    near_sixteen_tail_cap_through_31e30 h hS hm4 he4 hb hCore hc hcD he382 hCount
  refine ⟨hDP, H, hH, hHCard, hHBig, ?_⟩
  intro A j L hDA hAP hASize hSmall hL hLHi hFloor
  exact hCap A j L hDA hAP hASize hSmall hL (hLHi.trans (by decide +kernel)) hFloor

#print axioms near_sixteen_tail_cap_through_31e30
#print axioms near_sixteen_tail_cap

end OMA.Erdos1052Z11NearSixteenTailCap
