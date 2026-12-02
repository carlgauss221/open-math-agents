import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeNonseedTopology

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

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

set_option linter.unusedSimpArgs false in
private theorem classify_three_successor_children {N : Finset ℕ} {y : ℕ}
    (C : ℕ → Finset ℕ) (hThree : N.card = 3)
    (hChild : ∀ {p q}, p = y ∨ p ∈ N → q ∈ C p → q ∈ N ∧ q < p)
    (hSupplier : ∀ {q}, q ∈ N → ∃ p, (p = y ∨ p ∈ N) ∧ q ∈ C p)
    (hUnique : ∀ {p u q}, (p = y ∨ p ∈ N) → (u = y ∨ u ∈ N) →
      q ∈ C p → q ∈ C u → p = u) :
    ∃ r s t : ℕ,
      N = {r, s, t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ r < y ∧ s < y ∧ t < y ∧
        ((C y = {r, s, t} ∧ C r = ∅ ∧ C s = ∅ ∧ C t = ∅) ∨
          (C y = {r, s} ∧ C r = {t} ∧ C s = ∅ ∧ C t = ∅) ∨
          (C y = {r} ∧ C r = {s, t} ∧ C s = ∅ ∧ C t = ∅) ∨
          (C y = {r} ∧ C r = {s} ∧ C s = {t} ∧ C t = ∅)) := by
  have hNonempty : N.Nonempty := Finset.card_pos.mp (by omega)
  let r := N.max' hNonempty
  have hrN : r ∈ N := Finset.max'_mem _ _
  have hErase : (N.erase r).card = 2 := by rw [Finset.card_erase_of_mem hrN, hThree]
  have hEraseNonempty : (N.erase r).Nonempty := Finset.card_pos.mp (by omega)
  let s := (N.erase r).max' hEraseNonempty
  have hsErase : s ∈ N.erase r := Finset.max'_mem _ _
  have hsN : s ∈ N := Finset.mem_of_mem_erase hsErase
  have hRestCard : ((N.erase r).erase s).card = 1 := by
    rw [Finset.card_erase_of_mem hsErase, hErase]
  obtain ⟨t, hRest⟩ := Finset.card_eq_one.mp hRestCard
  have htRest : t ∈ (N.erase r).erase s := hRest.symm ▸ Finset.mem_singleton_self t
  have htErase : t ∈ N.erase r := Finset.mem_of_mem_erase htRest
  have htN : t ∈ N := Finset.mem_of_mem_erase htErase
  have hNodes : N = {r, s, t} := calc
    N = insert r (N.erase r) := (Finset.insert_erase hrN).symm
    _ = insert r (insert s ((N.erase r).erase s)) :=
      congrArg (insert r) (Finset.insert_erase hsErase).symm
    _ = {r, s, t} := congrArg (fun A => insert r (insert s A)) hRest
  have hSR : s < r :=
    lt_of_le_of_ne (Finset.le_max' N s hsN) (Finset.ne_of_mem_erase hsErase)
  have hTS : t < s :=
    lt_of_le_of_ne (Finset.le_max' (N.erase r) t htErase) (Finset.ne_of_mem_erase htRest)
  have hrs : r ≠ s := hSR.ne'
  have hrt : r ≠ t := (hTS.trans hSR).ne'
  have hst : s ≠ t := hTS.ne'
  obtain ⟨pr, hpr, hrC⟩ := hSupplier hrN
  have hrBefore := (hChild hpr hrC).2
  have hprEq : pr = y := hpr.resolve_right fun hpN =>
    hrBefore.not_ge (Finset.le_max' N pr hpN)
  have hrY : r < y := hprEq ▸ hrBefore
  have hsY : s < y := hSR.trans hrY
  have htY : t < y := hTS.trans hsY
  have hrFromY : r ∈ C y := hprEq ▸ hrC
  obtain ⟨ps, hps, hsC⟩ := hSupplier hsN
  obtain ⟨pt, hpt, htC⟩ := hSupplier htN
  have hSecondParent : ps = y ∨ ps = r := by
    have hsBefore := (hChild hps hsC).2
    rcases hps with hpY | hpN
    · exact Or.inl hpY
    · right
      by_contra hpR
      exact hsBefore.not_ge (Finset.le_max' (N.erase r) ps (Finset.mem_erase.mpr ⟨hpR, hpN⟩))
  have hThirdParent : pt = y ∨ pt = r ∨ pt = s := by
    have htBefore := (hChild hpt htC).2
    rcases hpt with hpY | hpN
    · exact Or.inl hpY
    · right
      rw [hNodes] at hpN
      rcases Finset.mem_insert.mp hpN with hpR | hpRest
      · exact Or.inl hpR
      · right
        rcases Finset.mem_insert.mp hpRest with hpS | hpLast
        · exact hpS
        · exact (htBefore.ne' (Finset.mem_singleton.mp hpLast)).elim
  have hMem {p : ℕ} (hp : p = y ∨ p ∈ N) (q : ℕ) :
      q ∈ C p ↔ (q = r ∧ p = y) ∨ (q = s ∧ p = ps) ∨ (q = t ∧ p = pt) := by
    constructor
    · intro hq
      have hqNodes : q ∈ ({r, s, t} : Finset ℕ) := hNodes ▸ (hChild hp hq).1
      have hqCases : q = r ∨ q = s ∨ q = t := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hqNodes
      rcases hqCases with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, hUnique hp (Or.inl rfl) hq hrFromY⟩
      · exact Or.inr (Or.inl ⟨rfl, hUnique hp hps hq hsC⟩)
      · exact Or.inr (Or.inr ⟨rfl, hUnique hp hpt hq htC⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hrFromY
      · exact hsC
      · exact htC
  have hYMem := hMem (p := y) (Or.inl rfl)
  have hRMem := hMem (p := r) (Or.inr hrN)
  have hSMem := hMem (p := s) (Or.inr hsN)
  have hTMem := hMem (p := t) (Or.inr htN)
  have hSwapRS : N = {s, r, t} := by
    ext x
    simp [hNodes, or_left_comm]
  have hSwapST : N = {r, t, s} := by
    ext x
    simp [hNodes, or_comm, or_left_comm, or_assoc]
  rcases hSecondParent with hPS | hPS <;> rcases hThirdParent with hPT | hPT | hPT
  case' inl.inl => refine ⟨r, s, t, hNodes, hrs, hrt, hst, hrY, hsY, htY, Or.inl ?_⟩
  case' inl.inr.inl => refine ⟨r, s, t, hNodes, hrs, hrt, hst, hrY, hsY, htY, Or.inr (Or.inl ?_)⟩
  case' inl.inr.inr =>
    refine ⟨s, r, t, hSwapRS, hrs.symm, hst, hrt, hsY, hrY, htY, Or.inr (Or.inl ?_)⟩
  case' inr.inl =>
    refine ⟨r, t, s, hSwapST, hrt, hrs, hst.symm, hrY, htY, hsY, Or.inr (Or.inl ?_)⟩
  case' inr.inr.inl =>
    refine ⟨r, s, t, hNodes, hrs, hrt, hst, hrY, hsY, htY, Or.inr (Or.inr (Or.inl ?_))⟩
  case' inr.inr.inr =>
    refine ⟨r, s, t, hNodes, hrs, hrt, hst, hrY, hsY, htY, Or.inr (Or.inr (Or.inr ?_))⟩
  all_goals
    simp [Finset.ext_iff, hYMem, hRMem, hSMem, hTMem, hPS, hPT,
      hrs, hrs.symm, hrt, hrt.symm, hst, hst.symm,
      hrY.ne, hrY.ne', hsY.ne, hsY.ne', htY.ne, htY.ne', or_comm, or_left_comm, or_assoc]

/-- Without a binary supplier, the unique eleven factor and three nonseeds have four successor configurations. -/
theorem core45_nine_three_nonseed_topology {n b : ℕ}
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
      (∀ p ∈ B, ∀ q ∈ N, ¬ q ∣ p + 1) →
        ∃ r s t : ℕ,
          N = {r, s, t} ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ r < Y ∧ s < Y ∧ t < Y ∧ Y ∈ G ∧
            ((C Y = {r, s, t} ∧ C r = ∅ ∧ C s = ∅ ∧ C t = ∅) ∨
              (C Y = {r, s} ∧ C r = {t} ∧ C s = ∅ ∧ C t = ∅) ∨
              (C Y = {r} ∧ C r = {s, t} ∧ C s = ∅ ∧ C t = ∅) ∨
              (C Y = {r} ∧ C r = {s} ∧ C s = {t} ∧ C t = ∅)) := by
  intro P T G m e X Y B E N C hCount hNine hOne hThree hNoBinary
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, hRawBinary, _, _, _, hRawEleven⟩ :=
    facts hPrime (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hYProd : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  obtain ⟨y, hSingleton⟩ := Finset.card_eq_one.mp hOne
  rw [hSingleton, Finset.prod_singleton] at hYProd
  have hEY : E = {Y} := hYProd ▸ hSingleton
  have hYG : Y ∈ G := Finset.mem_of_mem_filter _ (hEY.symm ▸ Finset.mem_singleton_self Y : Y ∈ E)
  have hCoprime : Nat.Coprime X Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hPartition : G = (B ∪ E) ∪ N :=
    (large_seed_support_partition (fun p hp => (hPrime p (hGP hp)).1)
      (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
      hm4 he4 hCoprime).1
  have hDomain {p : ℕ} (hp : p = Y ∨ p ∈ N) : p ∈ P := hGP
    (hp.elim (fun hpY => hpY.symm ▸ hYG) (Finset.mem_of_mem_filter _))
  have hChild {p q : ℕ} (hp : p = Y ∨ p ∈ N) (hq : q ∈ C p) : q ∈ N ∧ q < p := by
    obtain ⟨hqG, hqDvd⟩ := Finset.mem_filter.mp hq
    have hqP := hGP hqG
    obtain ⟨hqPrime, hqTwo⟩ := hPrime q hqP
    have hqEleven := (Finset.mem_filter.mp hqP).2
    have hpP := hDomain hp
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p hpP
    refine ⟨Finset.mem_filter.mpr ⟨hqG, ?_, ?_⟩, ?_⟩
    · exact fun hd => hRawBinary q hqPrime hqTwo hqEleven hd p hpP hqDvd
    · exact fun hd => hRawEleven q hqPrime hqTwo hqEleven hd p hpP hqDvd
    · have hTwice := two_mul_le hqPrime hqTwo hpPrime hpTwo hqDvd
      have hqLo := hqPrime.two_le
      omega
  have hSupplier {q : ℕ} (hq : q ∈ N) : ∃ p, (p = Y ∨ p ∈ N) ∧ q ∈ C p := by
    obtain ⟨p, hpG, _, hqDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hq
    change p ∈ G at hpG
    have hpCases : p ∈ (B ∪ E) ∪ N := hPartition ▸ hpG
    refine ⟨p, ?_, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hq, hqDvd⟩⟩
    rcases Finset.mem_union.mp hpCases with hpSeed | hpN
    · rcases Finset.mem_union.mp hpSeed with hpB | hpE
      · exact (hNoBinary p hpB q hq hqDvd).elim
      · exact Or.inl (Finset.mem_singleton.mp (hEY ▸ hpE))
    · exact Or.inr hpN
  have hSingleSupplier {p u q : ℕ} (hp : p = Y ∨ p ∈ N) (hu : u = Y ∨ u ∈ N)
      (hqp : q ∈ C p) (hqu : q ∈ C u) : p = u := by
    obtain ⟨hqG, hqDvdP⟩ := Finset.mem_filter.mp hqp
    have hqDvdU := (Finset.mem_filter.mp hqu).2
    have hqP := hGP hqG
    obtain ⟨hqPrime, hqTwo⟩ := hPrime q hqP
    exact hUnique q hqPrime hqTwo (Finset.mem_filter.mp hqP).2 p (hDomain hp) u (hDomain hu)
      hqDvdP hqDvdU
  obtain ⟨r, s, t, hNodes, hrs, hrt, hst, hrY, hsY, htY, hCases⟩ :=
    classify_three_successor_children C hThree hChild hSupplier hSingleSupplier
  exact ⟨r, s, t, hNodes, hrs, hrt, hst, hrY, hsY, htY, hYG, hCases⟩

#print axioms core45_nine_three_nonseed_topology

end OMA.Erdos1052Z11NineThreeNonseedTopology
