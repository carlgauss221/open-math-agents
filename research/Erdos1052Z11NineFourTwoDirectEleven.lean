import Erdos1052Z11NineOneElevenForcesBinarySupplier
import Erdos1052Z11NineFourSingleBinaryLeafExcluded
import Erdos1052Z11NineElevenNotSingleLeaf
import Erdos1052Z11NineExcludeElevenChain
import Erdos1052Z11NineFourTwoDirectElevenGraph
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourTwoDirectEleven

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 600000

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineOneElevenForcesBinarySupplier (core45_nine_one_eleven_factor_forces_binary_supplier)
open OMA.Erdos1052Z11NineFourSingleBinaryLeafExcluded (core45_nine_four_single_binary_leaf_impossible)
open OMA.Erdos1052Z11NineElevenNotSingleLeaf (core45_nine_eleven_not_single_leaf)
open OMA.Erdos1052Z11NineExcludeElevenChain (core45_nine_exclude_eleven_chain)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11NineFourTwoDirectElevenGraph (two_direct_children_of_known_edges)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

/-- Four nonseeds and one eleven factor force two direct eleven leaves and account for every large successor. -/
theorem core45_nine_four_two_direct_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun q => 10 ^ 45 < q)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun q => q ∣ X)
    let E := G.filter (fun q => q ∣ Y)
    let N := G.filter (fun q => ¬ q ∣ 2 ^ m + 1 ∧ ¬ q ∣ 1 + 11 ^ e)
    let C (a : ℕ) := G.filter (fun q => q ∣ a + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 4 →
      ∃ r s t v p q : ℕ,
        N = {r, s, t, v} ∧ r ≠ s ∧ r ≠ t ∧ r ≠ v ∧ s ≠ t ∧ s ≠ v ∧ t ≠ v ∧
          r < Y ∧ s < Y ∧ Y ∈ G ∧ p ∈ B ∧ (q ∈ B ∨ q = t) ∧
          C Y = {r, s} ∧ C r = ∅ ∧ C s = ∅ ∧ t ∈ C p ∧ v ∈ C q ∧
          ∀ a ∈ G, C a = ((if a = Y then {r, s} else ∅) ∪ (if a = p then {t} else ∅)) ∪
            (if a = q then {v} else ∅) := by
  intro P T G m e X Y B E N C hCount hNine hOne hFour
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, hRawBinary, _, _, _, hRawEleven⟩ :=
    facts hPrime (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  obtain ⟨hYG, hCYNonempty, hNotSingle⟩ :=
    core45_nine_eleven_not_single_leaf h hS hm4 he4 hb hCore hCount hNine hOne
  have hYE : Y ∈ E := Finset.mem_filter.mpr ⟨hYG, dvd_refl _⟩
  have hCoprime : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hParts : G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N :=
    large_seed_support_partition (fun z hz => (hPrime z (hGP hz)).1)
      (fun z hz => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hz).2)
      hm4 he4 hCoprime
  obtain ⟨_, hBE, hBN, hEN⟩ := hParts
  have hYNeBinary {a : ℕ} (ha : a ∈ B) : Y ≠ a := by
    intro hEq
    exact Finset.disjoint_left.mp hBE ha (hEq ▸ hYE)
  have hNonseedNeY {a : ℕ} (ha : a ∈ N) : a ≠ Y := by
    intro hEq
    exact Finset.disjoint_left.mp hEN hYE (hEq ▸ ha)
  have hNonseedNeBinary {a d : ℕ} (ha : a ∈ N) (hd : d ∈ B) : a ≠ d := by
    intro hEq
    exact Finset.disjoint_left.mp hBN hd (hEq ▸ ha)
  have hUniqueSource {a d z : ℕ} (ha : a ∈ G) (hd : d ∈ G)
      (hza : z ∈ C a) (hzd : z ∈ C d) : a = d := by
    obtain ⟨hzG, hzDvdA⟩ := Finset.mem_filter.mp hza
    have hzDvdD := (Finset.mem_filter.mp hzd).2
    have hzP := hGP hzG
    obtain ⟨hzPrime, hzTwo⟩ := hPrime z hzP
    exact hUnique z hzPrime hzTwo (Finset.mem_filter.mp hzP).2 a (hGP ha) d (hGP hd) hzDvdA hzDvdD
  have hChild {a z : ℕ} (ha : a ∈ G) (hz : z ∈ C a) : z ∈ N ∧ z < a := by
    obtain ⟨hzG, hzDiv⟩ := Finset.mem_filter.mp hz
    have hzP := hGP hzG
    obtain ⟨hzPrime, hzTwo⟩ := hPrime z hzP
    have hzEleven := (Finset.mem_filter.mp hzP).2
    have haP := hGP ha
    obtain ⟨haPrime, haTwo⟩ := hPrime a haP
    refine ⟨Finset.mem_filter.mpr ⟨hzG,
      fun hd => hRawBinary z hzPrime hzTwo hzEleven hd a haP hzDiv,
      fun hd => hRawEleven z hzPrime hzTwo hzEleven hd a haP hzDiv⟩, ?_⟩
    have hTwice := two_mul_le hzPrime hzTwo haPrime haTwo hzDiv
    have hzLo := hzPrime.two_le
    omega
  obtain ⟨p, hp, t, ht, htDiv⟩ :=
    core45_nine_one_eleven_factor_forces_binary_supplier h hS hm4 he4 hb hCore hCount hNine hOne
  have hpG : p ∈ G := hBG hp
  have htG : t ∈ G := hNG ht
  have htCp : t ∈ C p := Finset.mem_filter.mpr ⟨htG, htDiv⟩
  have hSecond : ∃ v q : ℕ, v ∈ N ∧ v ≠ t ∧ (q ∈ B ∨ q = t) ∧ v ∈ C q := by
    by_cases hOther : ∃ a ∈ B, ∃ z ∈ C a, z ≠ t
    · obtain ⟨q, hq, v, hvC, hvt⟩ := hOther
      exact ⟨v, q, (hChild (hBG hq) hvC).1, hvt, Or.inl hq, hvC⟩
    · have hOnly {a z : ℕ} (ha : a ∈ B) (hz : z ∈ C a) : z = t := by
        by_contra hNe
        exact hOther ⟨a, ha, z, hz, hNe⟩
      have hCp : C p = {t} := Finset.Subset.antisymm
        (fun z hz => Finset.mem_singleton.mpr (hOnly hp hz))
        (Finset.singleton_subset_iff.mpr htCp)
      have hOtherEmpty : ∀ a ∈ B, a ≠ p → C a = ∅ := by
        intro a ha hNe
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨z, hz⟩
        have hzT := hOnly ha hz
        subst z
        exact hNe (hUniqueSource (hBG ha) hpG hz htCp)
      have hCt : (C t).Nonempty := by
        by_contra hEmpty
        exact core45_nine_four_single_binary_leaf_impossible h hS hm4 he4 hb hCore
          hCount hNine hOne hFour hp ht hCp (Finset.not_nonempty_iff_eq_empty.mp hEmpty) hOtherEmpty
      obtain ⟨v, hvCt⟩ := hCt
      have hChildT := hChild htG hvCt
      exact ⟨v, t, hChildT.1, hChildT.2.ne, Or.inr rfl, hvCt⟩
  obtain ⟨v, q, hv, hvt, hq, hvCq⟩ := hSecond
  have hqG : q ∈ G := hq.elim (fun hqB => hBG hqB) (fun hqT => hqT.symm ▸ htG)
  have hYP : Y ≠ p := hYNeBinary hp
  have hYQ : Y ≠ q := hq.elim hYNeBinary (fun hqT => hqT.symm ▸ (hNonseedNeY ht).symm)
  have hNonseedNeP {a : ℕ} (ha : a ∈ N) : a ≠ p := hNonseedNeBinary ha hp
  have hNonseedNeQ {a : ℕ} (ha : a ∈ N) (hat : a ≠ t) : a ≠ q :=
    hq.elim (hNonseedNeBinary ha) (fun hqT => hqT.symm ▸ hat)
  have hNoChain {r s : ℕ} (hCY : C Y = {r}) (hCr : C r = {s}) (hCs : C s = ∅) : False :=
    core45_nine_exclude_eleven_chain h hS hm4 he4 hb hCore hCount hNine hOne hCY hCr hCs
  obtain ⟨r, s, hNodes, hrs, hrt, hrv, hst, hsv, hrY, hsY, hCY, hCr, hCs, hMap⟩ :=
    two_direct_children_of_known_edges (G := G) (N := N) (C := C) (Y := Y) (t := t)
      (v := v) (p := p) (q := q) hFour hNG hYG hpG hqG hYP hYQ ht hv hvt htCp hvCq
      hChild hUniqueSource hNonseedNeY hNonseedNeP hNonseedNeQ hCYNonempty hNotSingle hNoChain
  exact ⟨r, s, t, v, p, q, hNodes, hrs, hrt, hrv, hst, hsv, hvt.symm, hrY, hsY, hYG,
    hp, hq, hCY, hCr, hCs, htCp, hvCq, hMap⟩

#print axioms core45_nine_four_two_direct_eleven

end OMA.Erdos1052Z11NineFourTwoDirectEleven
