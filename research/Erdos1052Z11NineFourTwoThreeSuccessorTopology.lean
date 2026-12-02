import Erdos1052Z11NineThreeElevenClose
import Erdos1052Z11NineBothSeedsSupplyLarge
import Erdos1052Z11FiveLargeElevenSupplier
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourTwoThreeSuccessorTopology

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineThreeElevenClose (core45_nine_only_four_two_three)
open OMA.Erdos1052Z11NineBothSeedsSupplyLarge
  (core45_nine_both_seeds_supply_large core45_large_successor_child_in_neither_seed)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private theorem mem_guarded_singleton {p a q t : ℕ} :
    q ∈ (if p = a then {t} else ∅ : Finset ℕ) ↔ p = a ∧ q = t := by
  by_cases h : p = a <;> simp [h]

/-- The two seed suppliers and the parent of the third nonseed determine
every large successor edge. A seed supplier may supply two children. -/
theorem core45_nine_four_two_three_successor_topology {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    T.card ≤ 20 → G.card = 9 →
      ∃ x y z r s t a : ℕ,
        B.card = 4 ∧ x ∈ B ∧ E = {y,z} ∧ y ≠ z ∧
        N = {r,s,t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
        a ∈ G ∧ t + 1 ≤ a ∧ (a ∈ B ∨ a ∈ E ∨ a = r ∨ a = s) ∧
        ∀ p ∈ G, C p =
          (if p = x then {s} else ∅) ∪ (if p = y then {r} else ∅) ∪
            (if p = a then {t} else ∅) := by
  intro P T G m e X Y B E N C hCount hNine
  have hAlloc := core45_nine_only_four_two_three h hS hm4 he4 hb hCore hCount hNine
  change (B.card, E.card, N.card) = (4,2,3) at hAlloc
  simp only [Prod.mk.injEq] at hAlloc
  obtain ⟨hFourB, hTwoE, hThreeN⟩ := hAlloc
  obtain ⟨⟨x, hxB, s, hsN, hsD⟩, ⟨y, hyE, r, hrN, hrD⟩⟩ :=
    core45_nine_both_seeds_supply_large h hS hm4 he4 hb hCore hCount hNine
  change x ∈ B at hxB
  change y ∈ E at hyE
  change r ∈ N at hrN
  change s ∈ N at hsN
  have hxG : x ∈ G := Finset.mem_of_mem_filter _ hxB
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hsG : s ∈ G := Finset.mem_of_mem_filter _ hsN
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ :=
    facts hPrime (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hCoprime : Nat.Coprime X Y :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hParts : G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N :=
    large_seed_support_partition (fun p hp => (hPrime p (hGP hp)).1)
      (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
      hm4 he4 hCoprime
  have hxy : x ≠ y := fun hEq =>
    Finset.disjoint_left.mp hParts.2.1 hxB (hEq.symm ▸ hyE)
  have hSourceEq {q p u : ℕ} (hq : q ∈ G) (hp : p ∈ G) (hu : u ∈ G)
      (hqp : q ∣ p + 1) (hqu : q ∣ u + 1) : p = u := by
    obtain ⟨hqPrime, hqTwo⟩ := hPrime q (hGP hq)
    exact hUnique q hqPrime hqTwo (Finset.mem_filter.mp (hGP hq)).2
      p (hGP hp) u (hGP hu) hqp hqu
  have hrs : r ≠ s := fun hEq => hxy (hSourceEq hrG hxG hyG (hEq.symm ▸ hsD) hrD)
  have hEraseE : (E.erase y).card = 1 := by rw [Finset.card_erase_of_mem hyE, hTwoE]
  obtain ⟨z, hzSet⟩ := Finset.card_eq_one.mp hEraseE
  have hzErase : z ∈ E.erase y := hzSet.symm ▸ Finset.mem_singleton_self z
  have hyz : y ≠ z := (Finset.ne_of_mem_erase hzErase).symm
  have hESet : E = {y,z} := by rw [← Finset.insert_erase hyE, hzSet]
  have hsErase : s ∈ N.erase r := Finset.mem_erase.mpr ⟨hrs.symm, hsN⟩
  have hEraseN : ((N.erase r).erase s).card = 1 := by
    rw [Finset.card_erase_of_mem hsErase, Finset.card_erase_of_mem hrN, hThreeN]
  obtain ⟨t, htSet⟩ := Finset.card_eq_one.mp hEraseN
  have htRest : t ∈ (N.erase r).erase s := htSet.symm ▸ Finset.mem_singleton_self t
  have htErase : t ∈ N.erase r := Finset.mem_of_mem_erase htRest
  have htN : t ∈ N := Finset.mem_of_mem_erase htErase
  have htG : t ∈ G := Finset.mem_of_mem_filter _ htN
  have hrt : r ≠ t := (Finset.ne_of_mem_erase htErase).symm
  have hst : s ≠ t := (Finset.ne_of_mem_erase htRest).symm
  have hNSet : N = {r,s,t} := calc
    _ = insert r (N.erase r) := (Finset.insert_erase hrN).symm
    _ = insert r (insert s ((N.erase r).erase s)) :=
      congrArg (insert r) (Finset.insert_erase hsErase).symm
    _ = _ := congrArg (fun A => insert r (insert s A)) htSet
  obtain ⟨a, haG, htBefore, htD⟩ :=
    core45_large_nonseed_has_successor_supplier h hS hb hCore htN
  change a ∈ G at haG
  have hKind : a ∈ B ∨ a ∈ E ∨ a = r ∨ a = s := by
    have haPart : a ∈ (B ∪ E) ∪ N := hParts.1 ▸ haG
    rcases Finset.mem_union.mp haPart with haSeed | haN
    · rcases Finset.mem_union.mp haSeed with haB | haE
      · exact Or.inl haB
      · exact Or.inr (Or.inl haE)
    · have hCases : a = r ∨ a = s ∨ a = t := by
        simpa only [hNSet, Finset.mem_insert, Finset.mem_singleton] using haN
      rcases hCases with haR | haS | haT
      · exact Or.inr (Or.inr (Or.inl haR))
      · exact Or.inr (Or.inr (Or.inr haS))
      · omega
  have hEdge {p q : ℕ} (hp : p ∈ G) :
      q ∈ C p ↔ (p = x ∧ q = s) ∨ (p = y ∧ q = r) ∨ (p = a ∧ q = t) := by
    constructor
    · intro hq
      obtain ⟨hqG, hqD⟩ := Finset.mem_filter.mp hq
      have hqN : q ∈ N :=
        core45_large_successor_child_in_neither_seed h hS hb hCore p hp q hqG hqD
      have hCases : q = r ∨ q = s ∨ q = t := by
        simpa only [hNSet, Finset.mem_insert, Finset.mem_singleton] using hqN
      rcases hCases with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨hSourceEq hrG hp hyG hqD hrD, rfl⟩)
      · exact Or.inl ⟨hSourceEq hsG hp hxG hqD hsD, rfl⟩
      · exact Or.inr (Or.inr ⟨hSourceEq htG hp haG hqD htD, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Finset.mem_filter.mpr ⟨hsG, hsD⟩
      · exact Finset.mem_filter.mpr ⟨hrG, hrD⟩
      · exact Finset.mem_filter.mpr ⟨htG, htD⟩
  refine ⟨x, y, z, r, s, t, a, hFourB, hxB, hESet, hyz, hNSet, hrs, hrt, hst,
    haG, htBefore, hKind, ?_⟩
  intro p hp
  ext q
  simpa only [Finset.mem_union, mem_guarded_singleton, or_assoc] using (hEdge (q := q) hp)

#print axioms core45_nine_four_two_three_successor_topology

end OMA.Erdos1052Z11NineFourTwoThreeSuccessorTopology
