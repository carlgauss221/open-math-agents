import Mathlib

namespace OMA.Erdos1052Z11ThreeNonseedTerminalWeights

open scoped BigOperators

/-- Group the three nonseed weights by the terminal reached by repeatedly
choosing a larger supplier. Use the separate two-element bound when a pair
reaches the distinguished terminal. -/
theorem three_nonseed_terminal_weight_sum_le_of_pair_cap {N G : Finset ℕ} {w : ℕ → ℕ}
    {y LY LB dY dB dYY : ℕ}
    (hNG : N ⊆ G) (hCard : N.card = 3) (hy : y ∈ G \ N)
    (hNext : ∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1)
    (hCluster : ∀ C ⊆ N, ∀ z ∈ G \ N,
      (∀ p ∈ C, ∃ q ∈ insert z C, p ∣ q + 1) →
      (∑ p ∈ C, w p) ≤ (if z = y then LY else LB) + C.card)
    (hDirect : ∀ p ∈ N, ∀ z ∈ G \ N, p < z → p ∣ z + 1 →
      w p ≤ if z = y then dY else dB)
    (hL : LB ≤ LY) (hD : dB ≤ dY)
    (hElevenPair : ∀ C ⊆ N, C.card = 2 →
      (∀ p ∈ C, ∃ q ∈ insert y C, p ∣ q + 1) → (∑ p ∈ C, w p) ≤ dYY) :
    (∑ p ∈ N, w p) ≤ max (LY + 3) (max (dYY + dB) (max (LB + 2 + dY) (dY + 2 * dB))) := by
  classical
  let bound := max (LY + 3) (max (dYY + dB) (max (LB + 2 + dY) (dY + 2 * dB)))
  change (∑ p ∈ N, w p) ≤ bound
  have hMaxThree : LY + 3 ≤ bound := le_max_left _ _
  have hMaxPairY : dYY + dB ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  have hMaxPairB : LB + 2 + dY ≤ bound :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMaxSingles : dY + 2 * dB ≤ bound :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let next (p : ℕ) : ℕ :=
    if hp : p ∈ N then Classical.choose (hNext p hp) else p
  let terminal (p : ℕ) : ℕ := next (next (next p))
  let C (z : ℕ) : Finset ℕ := N.filter fun p => terminal p = z
  have hStep {p : ℕ} (hp : p ∈ N) : next p ∈ G ∧ p + 1 ≤ next p ∧ p ∣ next p + 1 := by
    simpa only [next, dif_pos hp] using Classical.choose_spec (hNext p hp)
  have hFixed {p : ℕ} (hp : p ∉ N) : next p = p := by simp [next, hp]
  have hKeep {p : ℕ} (hp : p ∈ G) : next p ∈ G := by
    by_cases hpN : p ∈ N
    · exact (hStep hpN).1
    · rwa [hFixed hpN]
  have hOutside {p : ℕ} (hp : p ∈ N) : terminal p ∉ N := by
    intro hIn
    have hOne : next p ∈ N := by
      by_contra hNot
      exact hNot (by simpa only [terminal, hFixed hNot] using hIn)
    have hTwo : next (next p) ∈ N := by
      by_contra hNot
      exact hNot (by simpa only [terminal, hFixed hNot] using hIn)
    have h01 : p < next p := (hStep hp).2.1
    have h12 : next p < next (next p) := (hStep hOne).2.1
    have h23 : next (next p) < terminal p := (hStep hTwo).2.1
    let path := [p, next p, next (next p), terminal p]
    have hPathNoDup : path.Nodup := by
      simp [path, ne_of_lt h01, ne_of_lt h12, ne_of_lt h23,
        ne_of_lt (h01.trans h12), ne_of_lt (h12.trans h23), ne_of_lt (h01.trans (h12.trans h23))]
    have hPathSub : path.toFinset ⊆ N := by
      intro a ha
      simp only [path, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hp
      · exact hOne
      · exact hTwo
      · exact hIn
    have hPathCard : path.toFinset.card = 4 := List.toFinset_card_of_nodup hPathNoDup
    have hLe := Finset.card_le_card hPathSub
    omega
  have hTerminal {p : ℕ} (hp : p ∈ N) : terminal p ∈ G \ N :=
    Finset.mem_sdiff.mpr ⟨hKeep (hKeep (hKeep (hNG hp))), hOutside hp⟩
  have hSame {p : ℕ} (hp : p ∈ N) : terminal (next p) = terminal p :=
    hFixed (hOutside hp)
  have hDirectTerminal {p : ℕ} (hp : p ∈ N) (hSmall : (C (terminal p)).card ≤ 1) :
      p < terminal p ∧ p ∣ terminal p + 1 := by
    have hNextOut : next p ∉ N := by
      intro hq
      have hpC : p ∈ C (terminal p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
      have hqC : next p ∈ C (terminal p) := Finset.mem_filter.mpr ⟨hq, hSame hp⟩
      have hPair : ({p, next p} : Finset ℕ) ⊆ C (terminal p) :=
        Finset.insert_subset hpC (Finset.singleton_subset_iff.mpr hqC)
      have hTwo := Finset.card_le_card hPair
      rw [Finset.card_pair (ne_of_lt (show p < next p from (hStep hp).2.1))] at hTwo
      omega
    have hEq : terminal p = next p := by simp only [terminal, hFixed hNextOut]
    rw [hEq]
    exact (hStep hp).2
  have hSub (z : ℕ) : C z ⊆ N := Finset.filter_subset _ _
  have hClosed (z : ℕ) : ∀ p ∈ C z, ∃ q ∈ insert z (C z), p ∣ q + 1 := by
    intro p hp
    obtain ⟨hpN, hpTerm⟩ := Finset.mem_filter.mp hp
    refine ⟨next p, ?_, (hStep hpN).2.2⟩
    by_cases hq : next p ∈ N
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, (hSame hpN).trans hpTerm⟩)
    · have hEq : terminal p = next p := by simp only [terminal, hFixed hq]
      exact Finset.mem_insert.mpr (Or.inl (hEq.symm.trans hpTerm))
  by_cases hBig : ∃ z ∈ G \ N, 2 ≤ (C z).card
  · obtain ⟨z, hz, hzCard⟩ := hBig
    have hzLe := Finset.card_le_card (hSub z)
    have hWeight := hCluster (C z) (hSub z) z hz (hClosed z)
    by_cases hzThree : (C z).card = 3
    · have hEq : C z = N := Finset.eq_of_subset_of_card_le (hSub z) (by omega)
      rw [← hEq]
      have hThreeWeight : (∑ p ∈ C z, w p) ≤ LY + 3 :=
        hWeight.trans (by split <;> omega)
      exact hThreeWeight.trans hMaxThree
    have hzTwo : (C z).card = 2 := by omega
    have hRestCard : (N \ C z).card = 1 := by
      rw [Finset.card_sdiff_of_subset (hSub z)]
      omega
    obtain ⟨p, hpRest⟩ := Finset.card_eq_one.mp hRestCard
    have hp : p ∈ N \ C z := by rw [hpRest]; simp
    obtain ⟨hpN, hpOut⟩ := Finset.mem_sdiff.mp hp
    have hpTerm : terminal p ≠ z := fun hEq => hpOut (Finset.mem_filter.mpr ⟨hpN, hEq⟩)
    have hDisjoint : C (terminal p) ⊆ N \ C z := by
      intro a ha
      obtain ⟨haN, haTerm⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_sdiff.mpr ⟨haN, fun haz => hpTerm (haTerm.symm.trans (Finset.mem_filter.mp haz).2)⟩
    have hpOne : (C (terminal p)).card ≤ 1 :=
      (Finset.card_le_card hDisjoint).trans hRestCard.le
    obtain ⟨hpLt, hpDvd⟩ := hDirectTerminal hpN hpOne
    have hpWeight := hDirect p hpN (terminal p) (hTerminal hpN) hpLt hpDvd
    have hSplit := Finset.sum_sdiff (f := w) (hSub z)
    rw [hpRest, Finset.sum_singleton] at hSplit
    by_cases hzY : z = y
    · have hpY : terminal p ≠ y := hzY ▸ hpTerm
      simp only [if_neg hpY] at hpWeight
      have hPairCap := hElevenPair (C z) (hSub z) hzTwo (by simpa only [← hzY] using hClosed z)
      have hPairWeight : (∑ p ∈ N, w p) ≤ dYY + dB := by omega
      exact hPairWeight.trans hMaxPairY
    · simp only [if_neg hzY, hzTwo] at hWeight
      have hpCoarse : w p ≤ dY := hpWeight.trans (by split <;> omega)
      have hPairWeight : (∑ p ∈ N, w p) ≤ LB + 2 + dY := by omega
      exact hPairWeight.trans hMaxPairB
  · have hOne {z : ℕ} (hz : z ∈ G \ N) : (C z).card ≤ 1 := by
      by_contra! hHigh
      exact hBig ⟨z, hz, hHigh⟩
    have hBonus : (∑ p ∈ N, if terminal p = y then dY - dB else 0) ≤ dY - dB := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ 1 * (dY - dB) := by
          apply Nat.mul_le_mul_right
          refine (Finset.card_le_card ?_).trans (hOne hy)
          intro p hp
          exact Finset.mem_filter.mpr (Finset.mem_filter.mp hp)
        _ = _ := one_mul _
    have hAdjustment : dB + (dY - dB) = dY := by omega
    have hWeightSingles : (∑ p ∈ N, w p) ≤ dY + 2 * dB := calc
      _ ≤ ∑ p ∈ N, (dB + if terminal p = y then dY - dB else 0) := by
        apply Finset.sum_le_sum
        intro p hp
        have hTerminalP := hTerminal hp
        obtain ⟨hLt, hDvd⟩ := hDirectTerminal hp (hOne hTerminalP)
        have hWeight := hDirect p hp (terminal p) hTerminalP hLt hDvd
        by_cases hpY : terminal p = y
        · simpa only [if_pos hpY, hAdjustment] using hWeight
        · simpa only [if_neg hpY, add_zero] using hWeight
      _ = N.card * dB + (∑ p ∈ N, if terminal p = y then dY - dB else 0) := by
        rw [Finset.sum_add_distrib]
        simp
      _ ≤ dY + 2 * dB := by rw [hCard]; omega
    exact hWeightSingles.trans hMaxSingles

/-- Derive the distinguished pair bound from the general cluster estimate. -/
theorem three_nonseed_terminal_weight_sum_le_of_caps {N G : Finset ℕ} {w : ℕ → ℕ}
    {y LY LB dY dB : ℕ}
    (hNG : N ⊆ G) (hCard : N.card = 3) (hy : y ∈ G \ N)
    (hNext : ∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1)
    (hCluster : ∀ C ⊆ N, ∀ z ∈ G \ N,
      (∀ p ∈ C, ∃ q ∈ insert z C, p ∣ q + 1) →
      (∑ p ∈ C, w p) ≤ (if z = y then LY else LB) + C.card)
    (hDirect : ∀ p ∈ N, ∀ z ∈ G \ N, p < z → p ∣ z + 1 →
      w p ≤ if z = y then dY else dB)
    (hL : LB ≤ LY) (hD : dB ≤ dY) :
    (∑ p ∈ N, w p) ≤ max (LY + 3) (max (LY + 2 + dB) (max (LB + 2 + dY) (dY + 2 * dB))) := by
  apply three_nonseed_terminal_weight_sum_le_of_pair_cap
    (dYY := LY + 2) hNG hCard hy hNext hCluster hDirect hL hD
  intro C hC hTwo hClosed
  simpa [hTwo] using hCluster C hC y hy hClosed

/-- Specialize the terminal group estimate to the first early-window bounds. -/
theorem three_nonseed_terminal_weight_sum_le {N G : Finset ℕ} {w : ℕ → ℕ} {y : ℕ}
    (hNG : N ⊆ G) (hCard : N.card = 3) (hy : y ∈ G \ N)
    (hNext : ∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1)
    (hCluster : ∀ C ⊆ N, ∀ z ∈ G \ N,
      (∀ p ∈ C, ∃ q ∈ insert z C, p ∣ q + 1) →
      (∑ p ∈ C, w p) ≤ (if z = y then 3411 else 3043) + C.card)
    (hDirect : ∀ p ∈ N, ∀ z ∈ G \ N, p < z → p ∣ z + 1 →
      w p ≤ if z = y then 1744 else 1526) :
    (∑ p ∈ N, w p) ≤ 4939 :=
  three_nonseed_terminal_weight_sum_le_of_caps hNG hCard hy hNext hCluster hDirect
    (by decide) (by decide)

#print axioms three_nonseed_terminal_weight_sum_le_of_pair_cap
#print axioms three_nonseed_terminal_weight_sum_le_of_caps
#print axioms three_nonseed_terminal_weight_sum_le

end OMA.Erdos1052Z11ThreeNonseedTerminalWeights
