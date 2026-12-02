import Erdos1052Z11NineNearSmallSuccessorWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineNearCatalogSmallWeights

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExcludeTenLargeAtTwenty (core45_near_twenty_effective_tail_cap)
open OMA.Erdos1052Z11NearEightLargeActualNinth (core45_near_actual_ninth_of_tail_cap)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open private close_weight_le_30 weight_of_catalog from Erdos1052Z11NineNearSmallSuccessorWeight

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- In the near profile the checked catalogue bounds ten small successor
weights by 117, including nine with bound 91. -/
theorem core45_near_nine_catalog_small_weights {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      ∃ U W : Finset ℕ, U ⊆ S ∧ W ⊆ U ∧ U.card = 10 ∧ W.card = 9 ∧
        (∀ p ∈ W, padicValNat 2 (p + 1) ≤ 91) ∧
        (∀ p ∈ U, padicValNat 2 (p + 1) ≤ 117) := by
  intro P T S G hCount hNine
  obtain ⟨hDP, hTail⟩ := core45_near_twenty_effective_tail_cap h hS hb hCore hc hcD hCount hNine.ge
  obtain ⟨p, q, r, s, t, u, v, w, z, _, _, hOrder, _, _, _, _, _, _, _,
    _, hwHi, _, _, hUT, hUCard, _, hShort, hUCatalog, _⟩ :=
    core45_near_actual_ninth_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hDP hTail
  let U := ([c, p, q, r, s, t, u, v, w, z] : List ℕ).toFinset
  change U ⊆ T at hUT
  change U.card = 10 at hUCard
  change ∀ a ∈ U, a < 10 ^ 39 at hShort
  change ∀ a ∈ U, a ∈ closePrimes ∨ a ∈ nearNinePrimeList at hUCatalog
  have hUS : U ⊆ S := fun a ha => Finset.mem_filter.mpr
    ⟨hUT ha, (hShort a ha).le.trans (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 45)⟩
  have hzU : z ∈ U := by simp [U]
  have hEraseCard : (U.erase z).card = 9 := by
    rw [Finset.card_erase_of_mem hzU, hUCard]
  refine ⟨U, U.erase z, hUS, Finset.erase_subset z U, hUCard, hEraseCard, ?_, ?_⟩
  · intro a ha
    obtain ⟨haNe, haU⟩ := Finset.mem_erase.mp ha
    rcases List.mem_cons.mp (List.mem_toFinset.mp haU) with rfl | haAfter
    · exact (close_weight_le_30 hc).trans (by decide)
    · let earlier : List ℕ := [p, q, r, s, t, u, v]
      have hSplit : a ∈ earlier ++ [w, z] := haAfter
      have haw : a ≤ w := by
        rcases List.mem_append.mp hSplit with haEarlier | haLast
        · have hOrdered : (earlier ++ [w, z]).Pairwise (· < ·) := hOrder
          exact ((List.pairwise_append.mp hOrdered).2.2 a haEarlier w (by simp)).le
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at haLast
          exact haLast.elim (fun heq => heq.le) (fun heq => (haNe heq).elim)
      exact (weight_of_catalog (hUCatalog a haU)).2.2.2.1 (haw.trans_lt hwHi)
  · intro a ha
    exact (weight_of_catalog (hUCatalog a ha)).2.2.2.2

#print axioms core45_near_nine_catalog_small_weights

end OMA.Erdos1052Z11NineNearCatalogSmallWeights
