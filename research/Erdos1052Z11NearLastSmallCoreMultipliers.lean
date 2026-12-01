import Erdos1052Z11NearLastSmallSeedSuccessor
import Erdos1052Z11Core46SieveData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearLastSmallCoreMultipliers

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open private freeList from Erdos1052Z11Core46SieveData

set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def lastSmallSuccessorCap : ℕ := 10 ^ 45 + 1

private def productsAtSize (b c k : ℕ) : List ℕ :=
  ((List.sublistsLen k (freeList b c)).map List.prod).filter
    (fun d => decide (2 * d ≤ lastSmallSuccessorCap))

private theorem free_list_eq {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (freeList b c).toFinset = availableFactors b c :=
  (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    (freeList b c).toFinset = availableFactors b c) b hb c hc

private theorem available_positive {b c d : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ availableFactors b c) : 0 < d :=
  (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ d ∈ availableFactors b c, 0 < d) b hb c hc d hd

private theorem product_mem_at_size {b c : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c)
    (hBound : 2 * (∏ d ∈ F, d) ≤ lastSmallSuccessorCap) :
    (∏ d ∈ F, d) ∈ productsAtSize b c F.card := by
  have hFle : F.val ≤ (freeList b c : Multiset ℕ) := by
    apply Finset.val_le_iff_val_subset.mpr
    intro d hd
    exact Multiset.mem_coe.mpr (List.mem_toFinset.mp
      (free_list_eq hb hc ▸ hF (Finset.mem_val.mp hd)))
  have hPower : F.val ∈ Multiset.powersetCard F.card (freeList b c : Multiset ℕ) :=
    Multiset.mem_powersetCard.mpr ⟨hFle, rfl⟩
  rw [Multiset.powersetCard_coe] at hPower
  obtain ⟨ds, hDs, hEq⟩ := List.mem_map.mp (Multiset.mem_coe.mp hPower)
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨ds, hDs, ?_⟩, decide_eq_true hBound⟩
  calc
    ds.prod = (ds : Multiset ℕ).prod := (Multiset.prod_coe ds).symm
    _ = F.val.prod := congrArg Multiset.prod hEq
    _ = ∏ d ∈ F, d := Finset.prod_val F

private theorem no_five_factor_products {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    productsAtSize b c 5 = [] :=
  (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes, productsAtSize b c 5 = []) b hb c hc

def nearLastSmallCoreProducts (b c : ℕ) : List ℕ :=
  (List.range 5).flatMap (productsAtSize b c)

/-- A product of available core factors within the last successor cap is
covered by the lists of size at most four. -/
theorem near_last_small_core_product_mem {b c : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c)
    (hCap : 2 * (∏ d ∈ F, d) ≤ lastSmallSuccessorCap) :
    (∏ d ∈ F, d) ∈ nearLastSmallCoreProducts b c := by
  have hCard : F.card < 5 := by
    by_contra! hMany
    obtain ⟨G, hGF, hGCard⟩ := Finset.exists_subset_card_eq hMany
    have hProd : (∏ d ∈ G,d) ≤ ∏ d ∈ F,d :=
      Finset.prod_le_prod_of_subset_of_one_le' hGF
        (fun d hd _ => available_positive hb hc (hF hd))
    have hMem := product_mem_at_size hb hc (hGF.trans hF) ((Nat.mul_le_mul_left 2 hProd).trans hCap)
    rw [hGCard, no_five_factor_products hb hc] at hMem
    exact List.not_mem_nil hMem
  exact List.mem_flatMap.mpr ⟨F.card, List.mem_range.mpr hCard, product_mem_at_size hb hc hF hCap⟩

/-- All multipliers with two-adic weight one and a prescribed eleven exponent. -/
def nearLastSmallMultipliersAtPower (b c j : ℕ) : List ℕ :=
  ((nearLastSmallCoreProducts b c).map (fun d => 2 * 11 ^ j * d)).filter
    (fun m => decide (m ≤ lastSmallSuccessorCap))

theorem near_last_small_multiplier_mem {b c j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c)
    (hCap : 2 * 11 ^ j * (∏ d ∈ F, d) ≤ lastSmallSuccessorCap) :
    2 * 11 ^ j * (∏ d ∈ F, d) ∈ nearLastSmallMultipliersAtPower b c j := by
  have hOne : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hSub : 2 ≤ (2 : ℕ) * 11 ^ j := Nat.le_mul_of_pos_right _ hOne
  have hCoreBound := (Nat.mul_le_mul_right (∏ d ∈ F, d) hSub).trans hCap
  exact List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨_, near_last_small_core_product_mem hb hc hF hCoreBound, rfl⟩, decide_eq_true hCap⟩

#print axioms near_last_small_core_product_mem
#print axioms near_last_small_multiplier_mem

end OMA.Erdos1052Z11NearLastSmallCoreMultipliers
