import Erdos1052Z11NineOneElevenForcesBinarySupplier
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeNonseedTwoFromEleven

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineOneElevenForcesBinarySupplier (core45_nine_one_eleven_factor_forces_binary_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

/-- Two of the three nonseeds descend from the eleven factor and the third has the sole binary supplier. -/
theorem core45_nine_three_nonseed_two_from_eleven {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 3 →
      Y ∈ G → (C Y).Nonempty → (∀ r, C Y = {r} → (C r).Nonempty) →
        ∃ r s t p : ℕ,
          N = {r, s, t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ r < Y ∧ s < Y ∧
          p ∈ B ∧ C p = {t} ∧ (∀ x ∈ B, x ≠ p → C x = ∅) ∧ C s = ∅ ∧ C t = ∅ ∧
          ((C Y = {r, s} ∧ C r = ∅) ∨ (C Y = {r} ∧ C r = {s})) := by
  intro P T G m e X Y B E N C hCount hNine hOne hThree hYG hYChildren hNoLeaf
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, hRawBinary, _, _, _, hRawEleven⟩ :=
    facts hPrime (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (G := G) (m := m) (e := e) (fun q hq => (hPrime q (hGP hq)).1)
    (fun q hq => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hq).2)
    hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hYE : Y ∈ E := Finset.mem_filter.mpr ⟨hYG, dvd_rfl⟩
  have hYNotB : Y ∉ B := fun hyB => Finset.disjoint_left.mp hBE hyB hYE
  have hYNotN : Y ∉ N := Finset.disjoint_left.mp hEN hYE
  have hNNotB {q : ℕ} (hq : q ∈ N) : q ∉ B := fun hqB => Finset.disjoint_left.mp hBN hqB hq
  have hNNeY {q : ℕ} (hq : q ∈ N) : q ≠ Y := fun heq => hYNotN (heq ▸ hq)
  have hChild {u q : ℕ} (hu : u ∈ G) (hq : q ∈ C u) : q ∈ N ∧ q < u := by
    obtain ⟨hqG, hqDvd⟩ := Finset.mem_filter.mp hq
    have hqP := hGP hqG
    obtain ⟨hqPrime, hqTwo⟩ := hPrime q hqP
    have hqEleven := (Finset.mem_filter.mp hqP).2
    have huP := hGP hu
    obtain ⟨huPrime, huTwo⟩ := hPrime u huP
    refine ⟨Finset.mem_filter.mpr ⟨hqG, ?_, ?_⟩, ?_⟩
    · exact fun hd => hRawBinary q hqPrime hqTwo hqEleven hd u huP hqDvd
    · exact fun hd => hRawEleven q hqPrime hqTwo hqEleven hd u huP hqDvd
    · have hTwice := two_mul_le hqPrime hqTwo huPrime huTwo hqDvd
      have hqLo := hqPrime.two_le
      omega
  have hSameSupplier {u v q : ℕ} (hu : u ∈ G) (hv : v ∈ G)
      (hqu : q ∈ C u) (hqv : q ∈ C v) : u = v := by
    obtain ⟨hqG, hqDvdU⟩ := Finset.mem_filter.mp hqu
    have hqDvdV := (Finset.mem_filter.mp hqv).2
    have hqP := hGP hqG
    obtain ⟨hqPrime, hqTwo⟩ := hPrime q hqP
    exact hUnique q hqPrime hqTwo (Finset.mem_filter.mp hqP).2 u (hGP hu) v (hGP hv) hqDvdU hqDvdV
  obtain ⟨p, hp, t, htN, htDvd⟩ :=
    core45_nine_one_eleven_factor_forces_binary_supplier h hS hm4 he4 hb hCore hCount hNine hOne
  have hpG : p ∈ G := hBG hp
  have htG : t ∈ G := hNG htN
  have htC : t ∈ C p := Finset.mem_filter.mpr ⟨htG, htDvd⟩
  have hpNeY : p ≠ Y := fun heq => hYNotB (heq ▸ hp)
  have hNNeP {q : ℕ} (hq : q ∈ N) : q ≠ p := fun heq => hNNotB hq (heq.symm ▸ hp)
  obtain ⟨r, hrC⟩ := hYChildren
  obtain ⟨hrN, hrY⟩ := hChild hYG hrC
  have hrG : r ∈ G := hNG hrN
  have hrt : r ≠ t := fun heq => hpNeY (hSameSupplier hpG hYG htC (heq ▸ hrC))
  have htEraseR : t ∈ N.erase r := Finset.mem_erase.mpr ⟨hrt.symm, htN⟩
  have hRestCard : ((N.erase r).erase t).card = 1 := by
    rw [Finset.card_erase_of_mem htEraseR, Finset.card_erase_of_mem hrN, hThree]
  obtain ⟨s, hRest⟩ := Finset.card_eq_one.mp hRestCard
  have hsRest : s ∈ (N.erase r).erase t := hRest.symm ▸ Finset.mem_singleton_self s
  have hsEraseR : s ∈ N.erase r := Finset.mem_of_mem_erase hsRest
  have hsN : s ∈ N := Finset.mem_of_mem_erase hsEraseR
  have hsG : s ∈ G := hNG hsN
  have hrs : r ≠ s := (Finset.ne_of_mem_erase hsEraseR).symm
  have hst : s ≠ t := Finset.ne_of_mem_erase hsRest
  have hNodesRTS : N = {r, t, s} := calc
    N = insert r (N.erase r) := (Finset.insert_erase hrN).symm
    _ = insert r (insert t ((N.erase r).erase t)) :=
      congrArg (insert r) (Finset.insert_erase htEraseR).symm
    _ = {r, t, s} := congrArg (fun U => insert r (insert t U)) hRest
  have hNodes : N = {r, s, t} := by
    ext q
    simp only [hNodesRTS, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hNode {q : ℕ} (hq : q ∈ N) : q = r ∨ q = s ∨ q = t := by
    simpa only [hNodes, Finset.mem_insert, Finset.mem_singleton] using hq
  have hSChild : s ∈ C Y ∨ s ∈ C r := by
    by_cases hsY : s ∈ C Y
    · exact Or.inl hsY
    · right
      have hCY : C Y = {r} := by
        apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hrC)
        intro q hq
        rcases hNode (hChild hYG hq).1 with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact (hsY hq).elim
        · exact (hpNeY (hSameSupplier hpG hYG htC hq)).elim
      obtain ⟨q, hq⟩ := hNoLeaf r hCY
      rcases hNode (hChild hrG hq).1 with rfl | rfl | rfl
      · exact (lt_irrefl _ (hChild hrG hq).2).elim
      · exact hq
      · exact (hNNeP hrN (hSameSupplier hrG hpG hq htC)).elim
  have hMem {w u : ℕ} (hw : w ∈ G) (hu : u ∈ G) (hsW : s ∈ C w) (q : ℕ) :
      q ∈ C u ↔ (q = r ∧ u = Y) ∨ (q = s ∧ u = w) ∨ (q = t ∧ u = p) := by
    constructor
    · intro hq
      rcases hNode (hChild hu hq).1 with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, hSameSupplier hu hYG hq hrC⟩
      · exact Or.inr (Or.inl ⟨rfl, hSameSupplier hu hw hq hsW⟩)
      · exact Or.inr (Or.inr ⟨rfl, hSameSupplier hu hpG hq htC⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hrC
      · exact hsW
      · exact htC
  have hEmpty {w u : ℕ} (hw : w ∈ G) (hsW : s ∈ C w) (hu : u ∈ G)
      (huY : u ≠ Y) (huw : u ≠ w) (hup : u ≠ p) : C u = ∅ := by
    ext q
    simp [hMem hw hu hsW q, huY, huw, hup]
  have hCommon {w : ℕ} (hw : w ∈ G) (hsW : s ∈ C w) (hwB : w ∉ B)
      (hsw : s ≠ w) (htw : t ≠ w) :
      C p = {t} ∧ (∀ x ∈ B, x ≠ p → C x = ∅) ∧ C s = ∅ ∧ C t = ∅ := by
    have hBNeW {x : ℕ} (hx : x ∈ B) : x ≠ w := fun heq => hwB (heq ▸ hx)
    refine ⟨?_, ?_, hEmpty hw hsW hsG (hNNeY hsN) hsw (hNNeP hsN),
      hEmpty hw hsW htG (hNNeY htN) htw (hNNeP htN)⟩
    · ext q
      simp [hMem hw hpG hsW q, hpNeY, hBNeW hp]
    · intro x hx hxp
      exact hEmpty hw hsW (hBG hx) (fun heq => hYNotB (heq ▸ hx)) (hBNeW hx) hxp
  rcases hSChild with hsCY | hsCr
  · obtain ⟨hCp, hOther, hCs, hCt⟩ := hCommon hYG hsCY hYNotB (hNNeY hsN) (hNNeY htN)
    have hCY : C Y = {r, s} := by
      ext q
      simp [hMem hYG hYG hsCY q, hpNeY.symm]
    have hCr := hEmpty hYG hsCY hrG (hNNeY hrN) (hNNeY hrN) (hNNeP hrN)
    exact ⟨r, s, t, p, hNodes, hrs, hrt, hst, hrY, (hChild hYG hsCY).2, hp,
      hCp, hOther, hCs, hCt, Or.inl ⟨hCY, hCr⟩⟩
  · obtain ⟨hCp, hOther, hCs, hCt⟩ := hCommon hrG hsCr (hNNotB hrN) hrs.symm hrt.symm
    have hCY : C Y = {r} := by
      ext q
      simp [hMem hrG hYG hsCr q, hrY.ne', hpNeY.symm]
    have hCr : C r = {s} := by
      ext q
      simp [hMem hrG hrG hsCr q, hrY.ne, hNNeP hrN]
    exact ⟨r, s, t, p, hNodes, hrs, hrt, hst, hrY, (hChild hrG hsCr).2.trans hrY, hp,
      hCp, hOther, hCs, hCt, Or.inr ⟨hCY, hCr⟩⟩

#print axioms core45_nine_three_nonseed_two_from_eleven

end OMA.Erdos1052Z11NineThreeNonseedTwoFromEleven
