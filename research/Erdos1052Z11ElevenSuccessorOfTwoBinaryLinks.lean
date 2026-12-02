import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSuccessorOfTwoBinaryLinks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

/-- If two of the three large nonseeds are supplied by the binary seed
support, every large divisor of an eleven-seed successor is the remaining
nonseed. -/
theorem core45_eleven_successor_unique_large_divisor_of_two_binary_links
    {n b r y : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun x => x ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun x => x ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    N.card = 3 → U ⊆ N → U.card = 2 → (∀ x ∈ U, ∃ p ∈ B, x ∣ p + 1) →
      r ∈ N \ U → y ∈ E → ∀ z ∈ G, z ∣ y + 1 → z = r := by
  intro P T G m e B E N hN hUN hU hLinks hrNU hyE z hzG hzDvd
  obtain ⟨hrN, hrU⟩ := Finset.mem_sdiff.mp hrNU
  have hUR : Disjoint U {r} := Finset.disjoint_left.mpr fun x hxU hxR =>
    hrU (Finset.mem_singleton.mp hxR ▸ hxU)
  have hNSet : U ∪ {r} = N := Finset.eq_of_subset_of_card_le
    (Finset.union_subset hUN (Finset.singleton_subset_iff.mpr hrN))
    (by rw [hN, Finset.card_union_of_disjoint hUR, hU, Finset.card_singleton])
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrime (x : ℕ) (hx : x ∈ G) : x.Prime := (hP x (hGP hx)).1
  have hBig (x : ℕ) (hx : x ∈ G) : 122 < x :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hx).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hBE : Disjoint B E := (large_seed_support_partition hPrime hBig hm4 he4 hCoprime).2.1
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hyP := hGP (Finset.mem_of_mem_filter _ hyE)
  have hzP := hGP hzG
  obtain ⟨hzPrime, hzTwo⟩ := hP z hzP
  have hz11 := (Finset.mem_filter.mp hzP).2
  have hzN : z ∈ N := Finset.mem_filter.mpr ⟨hzG,
    fun hRaw => hNoBinary z hzPrime hzTwo hz11 hRaw y hyP hzDvd,
    fun hRaw => hNoEleven z hzPrime hzTwo hz11 hRaw y hyP hzDvd⟩
  have hzU : z ∉ U := by
    intro hzU
    obtain ⟨p, hpB, hpDvd⟩ := hLinks z hzU
    have hpP := hGP (Finset.mem_of_mem_filter _ hpB)
    have hpEq := hUnique z hzPrime hzTwo hz11 p hpP y hyP hpDvd hzDvd
    exact Finset.disjoint_left.mp hBE hpB (hpEq.symm ▸ hyE)
  exact Finset.mem_singleton.mp ((Finset.mem_union.mp (hNSet.symm ▸ hzN)).resolve_left hzU)

#print axioms core45_eleven_successor_unique_large_divisor_of_two_binary_links

end OMA.Erdos1052Z11ElevenSuccessorOfTwoBinaryLinks
