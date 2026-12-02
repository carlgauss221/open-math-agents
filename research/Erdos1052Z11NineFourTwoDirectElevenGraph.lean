import Mathlib.Data.Finset.Card

namespace OMA.Erdos1052Z11NineFourTwoDirectElevenGraph

set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem mem_conditional_set {a b z : ℕ} {A : Finset ℕ} :
    z ∈ (if a = b then A else ∅) ↔ z ∈ A ∧ a = b := by
  by_cases h : a = b <;> simp [h]

/-- With two nonseeds assigned elsewhere, excluding a chain leaves two direct children at Y. -/
theorem two_direct_children_of_known_edges {G N : Finset ℕ} {C : ℕ → Finset ℕ} {Y t v p q : ℕ}
    (hFour : N.card = 4) (hNG : N ⊆ G) (hYG : Y ∈ G) (hpG : p ∈ G) (hqG : q ∈ G)
    (hYP : Y ≠ p) (hYQ : Y ≠ q) (ht : t ∈ N) (hv : v ∈ N) (hvt : v ≠ t)
    (htCp : t ∈ C p) (hvCq : v ∈ C q)
    (hChild : ∀ {a z : ℕ}, a ∈ G → z ∈ C a → z ∈ N ∧ z < a)
    (hUniqueSource : ∀ {a d z : ℕ}, a ∈ G → d ∈ G → z ∈ C a → z ∈ C d → a = d)
    (hNonseedNeY : ∀ {a : ℕ}, a ∈ N → a ≠ Y)
    (hNonseedNeP : ∀ {a : ℕ}, a ∈ N → a ≠ p)
    (hNonseedNeQ : ∀ {a : ℕ}, a ∈ N → a ≠ t → a ≠ q)
    (hCYNonempty : (C Y).Nonempty) (hNotSingle : ∀ r, C Y = {r} → (C r).Nonempty)
    (hNoChain : ∀ {r s : ℕ}, C Y = {r} → C r = {s} → C s = ∅ → False) :
    ∃ r s : ℕ,
      N = {r, s, t, v} ∧ r ≠ s ∧ r ≠ t ∧ r ≠ v ∧ s ≠ t ∧ s ≠ v ∧ r < Y ∧ s < Y ∧
        C Y = {r, s} ∧ C r = ∅ ∧ C s = ∅ ∧
        ∀ a ∈ G, C a = ((if a = Y then {r, s} else ∅) ∪ (if a = p then {t} else ∅)) ∪
          (if a = q then {v} else ∅) := by
  let M := (N.erase t).erase v
  have hvErase : v ∈ N.erase t := Finset.mem_erase.mpr ⟨hvt, hv⟩
  have hMCard : M.card = 2 := by
    dsimp only [M]
    rw [Finset.card_erase_of_mem hvErase, Finset.card_erase_of_mem ht, hFour]
  have hRemaining {a : ℕ} (ha : a ∈ G) (haP : a ≠ p) (haQ : a ≠ q) : C a ⊆ M := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hChild ha hz).1⟩⟩
    · intro hzV
      exact haQ (hUniqueSource ha hqG (hzV ▸ hz) hvCq)
    · intro hzT
      exact haP (hUniqueSource ha hpG (hzT ▸ hz) htCp)
  have hCYSub := hRemaining hYG hYP hYQ
  obtain ⟨r, hrCY⟩ := hCYNonempty
  have hrM : r ∈ M := hCYSub hrCY
  have hRestCard : (M.erase r).card = 1 := by rw [Finset.card_erase_of_mem hrM, hMCard]
  obtain ⟨s, hRest⟩ := Finset.card_eq_one.mp hRestCard
  have hsRest : s ∈ M.erase r := hRest.symm ▸ Finset.mem_singleton_self s
  have hsM : s ∈ M := Finset.mem_of_mem_erase hsRest
  have hMNodes : M = {r, s} :=
    (Finset.insert_erase hrM).symm.trans (congrArg (insert r) hRest)
  have hNodes : N = {r, s, t, v} := calc
    _ = insert t (N.erase t) := (Finset.insert_erase ht).symm
    _ = insert t (insert v M) := congrArg (insert t) (Finset.insert_erase hvErase).symm
    _ = {t, v, r, s} := congrArg (fun A => insert t (insert v A)) hMNodes
    _ = _ := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm, or_comm]
  have hrN : r ∈ N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrM)
  have hsN : s ∈ N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hsM)
  have hrG := hNG hrN
  have hsG := hNG hsN
  have hrs : r ≠ s := (Finset.ne_of_mem_erase hsRest).symm
  have hrt : r ≠ t := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hrM)
  have hst : s ≠ t := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hsM)
  have hrv : r ≠ v := Finset.ne_of_mem_erase hrM
  have hsv : s ≠ v := Finset.ne_of_mem_erase hsM
  have hrP : r ≠ p := hNonseedNeP hrN
  have hsP : s ≠ p := hNonseedNeP hsN
  have hrQ : r ≠ q := hNonseedNeQ hrN hrt
  have hsQ : s ≠ q := hNonseedNeQ hsN hst
  have hLeaf {a d f : ℕ} (ha : a ∈ G) (haP : a ≠ p) (haQ : a ≠ q)
      (hd : d ∈ G) (hf : f ∈ G) (haD : a ≠ d) (haF : a ≠ f)
      (hrD : r ∈ C d) (hsF : s ∈ C f) : C a = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨z, hz⟩
    have hzM := hRemaining ha haP haQ hz
    rw [hMNodes] at hzM
    rcases Finset.mem_insert.mp hzM with hzR | hzS
    · exact haD (hUniqueSource ha hd (hzR ▸ hz) hrD)
    · exact haF (hUniqueSource ha hf (Finset.mem_singleton.mp hzS ▸ hz) hsF)
  have hsCY : s ∈ C Y := by
    by_contra hsOut
    have hCY : C Y = {r} := by
      apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hrCY)
      intro z hz
      have hzM := hCYSub hz
      rw [hMNodes] at hzM
      rcases Finset.mem_insert.mp hzM with hzR | hzS
      · exact Finset.mem_singleton.mpr hzR
      · exact (hsOut (Finset.mem_singleton.mp hzS ▸ hz)).elim
    have hCrSub : C r ⊆ ({s} : Finset ℕ) := by
      intro z hz
      have hzM := hRemaining hrG hrP hrQ hz
      rw [hMNodes] at hzM
      rcases Finset.mem_insert.mp hzM with hzR | hzS
      · exact (Nat.lt_irrefl r (hzR ▸ (hChild hrG hz).2)).elim
      · exact hzS
    obtain ⟨z, hz⟩ := hNotSingle r hCY
    have hzEq := Finset.mem_singleton.mp (hCrSub hz)
    have hsCr : s ∈ C r := hzEq ▸ hz
    have hCr : C r = {s} := Finset.Subset.antisymm hCrSub (Finset.singleton_subset_iff.mpr hsCr)
    have hCs : C s = ∅ := hLeaf hsG hsP hsQ hYG hrG (hNonseedNeY hsN) hrs.symm hrCY hsCr
    exact hNoChain hCY hCr hCs
  have hCY : C Y = {r, s} := Finset.Subset.antisymm (hMNodes ▸ hCYSub)
    (Finset.insert_subset_iff.mpr ⟨hrCY, Finset.singleton_subset_iff.mpr hsCY⟩)
  have hCr : C r = ∅ :=
    hLeaf hrG hrP hrQ hYG hYG (hNonseedNeY hrN) (hNonseedNeY hrN) hrCY hsCY
  have hCs : C s = ∅ :=
    hLeaf hsG hsP hsQ hYG hYG (hNonseedNeY hsN) (hNonseedNeY hsN) hrCY hsCY
  refine ⟨r, s, hNodes, hrs, hrt, hrv, hst, hsv,
    (hChild hYG hrCY).2, (hChild hYG hsCY).2, hCY, hCr, hCs, ?_⟩
  intro a ha
  ext z
  have hEdge : z ∈ C a ↔ (z = r ∧ a = Y) ∨ (z = s ∧ a = Y) ∨
      (z = t ∧ a = p) ∨ (z = v ∧ a = q) := by
    constructor
    · intro hz
      have hzN := (hChild ha hz).1
      rw [hNodes] at hzN
      have hzCases : z = r ∨ z = s ∨ z = t ∨ z = v := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hzN
      rcases hzCases with hzR | hzS | hzT | hzV
      · exact Or.inl ⟨hzR, hUniqueSource ha hYG (hzR ▸ hz) hrCY⟩
      · exact Or.inr (Or.inl ⟨hzS, hUniqueSource ha hYG (hzS ▸ hz) hsCY⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hzT, hUniqueSource ha hpG (hzT ▸ hz) htCp⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hzV, hUniqueSource ha hqG (hzV ▸ hz) hvCq⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hrCY
      · exact hsCY
      · exact htCp
      · exact hvCq
  simp only [hEdge, Finset.mem_union, mem_conditional_set, Finset.mem_insert, Finset.mem_singleton,
    or_and_right, or_assoc]

#print axioms two_direct_children_of_known_edges

end OMA.Erdos1052Z11NineFourTwoDirectElevenGraph
