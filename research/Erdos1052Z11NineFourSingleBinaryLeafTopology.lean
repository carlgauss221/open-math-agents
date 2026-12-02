import Erdos1052Z11NineThreeNonseedTopology
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourSingleBinaryLeafTopology

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private classify_three_successor_children from Erdos1052Z11NineThreeNonseedTopology

/-- The three nonseeds outside the binary leaf have the four successor trees rooted at the eleven seed. -/
theorem core45_nine_four_single_binary_leaf_topology {n b p t : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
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
    let M := N.erase t
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 4 →
      p ∈ B → t ∈ N → C p = {t} → C t = ∅ → (∀ a ∈ B, a ≠ p → C a = ∅) →
        ∃ r s v : ℕ,
          M = {r, s, v} ∧ r ≠ s ∧ r ≠ v ∧ s ≠ v ∧ r < Y ∧ s < Y ∧ v < Y ∧ Y ∈ G ∧
            ((C Y = {r, s, v} ∧ C r = ∅ ∧ C s = ∅ ∧ C v = ∅) ∨
              (C Y = {r, s} ∧ C r = {v} ∧ C s = ∅ ∧ C v = ∅) ∨
              (C Y = {r} ∧ C r = {s, v} ∧ C s = ∅ ∧ C v = ∅) ∨
              (C Y = {r} ∧ C r = {s} ∧ C s = {v} ∧ C v = ∅)) := by
  intro P T G m e X Y B E N C M hCount hNine hOne hFour hp htN hCp hCt hOther
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, hRawBinary, _, _, _, hRawEleven⟩ :=
    facts hPrime (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hpP : p ∈ P := hGP (Finset.mem_of_mem_filter _ hp)
  have hYProd : (∏ q ∈ E, q) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  obtain ⟨y, hSingleton⟩ := Finset.card_eq_one.mp hOne
  rw [hSingleton, Finset.prod_singleton] at hYProd
  have hEY : E = {Y} := hYProd ▸ hSingleton
  have hYE : Y ∈ E := hEY.symm ▸ Finset.mem_singleton_self Y
  have hYG : Y ∈ G := Finset.mem_of_mem_filter _ hYE
  have hCoprime : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hParts : G = (B ∪ E) ∪ N ∧ Disjoint B E ∧ Disjoint B N ∧ Disjoint E N :=
    large_seed_support_partition (fun q hq => (hPrime q (hGP hq)).1)
      (fun q hq => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hq).2)
      hm4 he4 hCoprime
  obtain ⟨hPartition, hBE, hBN, _⟩ := hParts
  have hMCard : M.card = 3 := by
    dsimp only [M]
    rw [Finset.card_erase_of_mem htN, hFour]
  have hDomain {a : ℕ} (ha : a = Y ∨ a ∈ M) : a ∈ P := hGP
    (ha.elim (fun haY => haY.symm ▸ hYG)
      (fun haM => Finset.mem_of_mem_filter _ (Finset.mem_of_mem_erase haM)))
  have hOutsideBinary {a : ℕ} (ha : a = Y ∨ a ∈ M) : a ≠ p := by
    intro hEq
    subst a
    rcases ha with hpY | hpM
    · exact Finset.disjoint_left.mp hBE hp (hpY.symm ▸ hYE)
    · exact Finset.disjoint_left.mp hBN hp (Finset.mem_of_mem_erase hpM)
  have hUniqueSource {a d q : ℕ} (ha : a ∈ P) (hd : d ∈ P)
      (hqa : q ∈ C a) (hqd : q ∈ C d) : a = d := by
    obtain ⟨hqG, hqDvdA⟩ := Finset.mem_filter.mp hqa
    have hqDvdD := (Finset.mem_filter.mp hqd).2
    have hqP := hGP hqG
    obtain ⟨hqPrime, hqTwo⟩ := hPrime q hqP
    exact hUnique q hqPrime hqTwo (Finset.mem_filter.mp hqP).2 a ha d hd hqDvdA hqDvdD
  have htCp : t ∈ C p := hCp.symm ▸ Finset.mem_singleton_self t
  have hChild {a q : ℕ} (ha : a = Y ∨ a ∈ M) (hq : q ∈ C a) : q ∈ M ∧ q < a := by
    obtain ⟨hqG, hqDvd⟩ := Finset.mem_filter.mp hq
    have hqP := hGP hqG
    obtain ⟨hqPrime, hqTwo⟩ := hPrime q hqP
    have hqEleven := (Finset.mem_filter.mp hqP).2
    have haP := hDomain ha
    obtain ⟨haPrime, haTwo⟩ := hPrime a haP
    have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG,
      fun hd => hRawBinary q hqPrime hqTwo hqEleven hd a haP hqDvd,
      fun hd => hRawEleven q hqPrime hqTwo hqEleven hd a haP hqDvd⟩
    have hqNe : q ≠ t := by
      intro hEq
      subst q
      exact hOutsideBinary ha (hUniqueSource haP hpP hq htCp)
    refine ⟨Finset.mem_erase.mpr ⟨hqNe, hqN⟩, ?_⟩
    have hTwice := two_mul_le hqPrime hqTwo haPrime haTwo hqDvd
    have hqLo := hqPrime.two_le
    omega
  have hSupplier {q : ℕ} (hq : q ∈ M) : ∃ a, (a = Y ∨ a ∈ M) ∧ q ∈ C a := by
    have hqN : q ∈ N := Finset.mem_of_mem_erase hq
    obtain ⟨a, haG, _, hqDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hqN
    change a ∈ G at haG
    have hqC : q ∈ C a := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hqN, hqDvd⟩
    have haCases : a ∈ (B ∪ E) ∪ N := hPartition ▸ haG
    refine ⟨a, ?_, hqC⟩
    rcases Finset.mem_union.mp haCases with haSeed | haN
    · rcases Finset.mem_union.mp haSeed with haB | haE
      · by_cases haP : a = p
        · subst a
          rw [hCp] at hqC
          exact (Finset.ne_of_mem_erase hq (Finset.mem_singleton.mp hqC)).elim
        · rw [hOther a haB haP] at hqC
          exact (Finset.notMem_empty q hqC).elim
      · exact Or.inl (Finset.mem_singleton.mp (hEY ▸ haE))
    · right
      refine Finset.mem_erase.mpr ⟨?_, haN⟩
      intro haT
      subst a
      rw [hCt] at hqC
      exact Finset.notMem_empty q hqC
  have hSingleSupplier {a d q : ℕ} (ha : a = Y ∨ a ∈ M) (hd : d = Y ∨ d ∈ M)
      (hqa : q ∈ C a) (hqd : q ∈ C d) : a = d :=
    hUniqueSource (hDomain ha) (hDomain hd) hqa hqd
  obtain ⟨r, s, v, hNodes, hrs, hrv, hsv, hrY, hsY, hvY, hCases⟩ :=
    classify_three_successor_children C hMCard hChild hSupplier hSingleSupplier
  exact ⟨r, s, v, hNodes, hrs, hrv, hsv, hrY, hsY, hvY, hYG, hCases⟩

#print axioms core45_nine_four_single_binary_leaf_topology

end OMA.Erdos1052Z11NineFourSingleBinaryLeafTopology
