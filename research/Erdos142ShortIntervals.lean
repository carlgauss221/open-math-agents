import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-! Exact values of the progression-free extremal function on short intervals.

For `k ≥ 2`, the maximum is `N` when `N < k` and `N - 1` when `k ≤ N < 2*k - 1`.
At `N = 2*k - 1`, it is `N - 1` for odd `k` and `N - 2` for even `k`.
The positive-step characterization follows the approach of @mucoucah in reduction R3.
-/

namespace Erdos142ShortIntervals

open Set

private noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

private theorem free_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hfree ⟨a, d, hd, hpoints⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hinj : Function.Injective f := fun _ _ h =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hinj]
    have hterms : (T : Set ℕ) = {a + i • d | (i : ℕ) (_ : i < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hpoints i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hfree _ hsub ⟨a, d, by simp [hcard], hterms⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hpoint (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hstep : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      have hsingleton : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, hz]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hpoint 0 (by omega)
      exact hk'.ne (by simpa [hsingleton] using hcard)
    exact (hno ⟨a, d, hstep, fun i hi => hsub (hpoint i hi)⟩).elim

private theorem card_le_r {k N : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hsub, hfree, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨T, hT, -, rfl⟩
  simpa using Finset.card_le_card hT

private theorem r_le {k N bound : ℕ} (hk : 1 < k)
    (h : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k →
      S.card ≤ bound) : r k N ≤ bound := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine csSup_le ?_ ?_
  · refine ⟨0, ∅, Finset.empty_subset _, (free_iff hk).mpr ?_, by simp⟩
    rintro ⟨a, d, -, hpoints⟩
    simpa using hpoints 0 (by omega)
  · rintro _ ⟨S, hs, hf, rfl⟩
    exact h S hs hf

private theorem progression_bounds {N k a d : ℕ} {S : Finset ℕ} (hk : 1 < k)
    (hsub : S ⊆ Finset.Icc 1 N) (hpoints : ∀ i < k, a + i * d ∈ (S : Set ℕ)) :
    1 ≤ a ∧ a + (k - 1) * d ≤ N := by
  refine ⟨?_, (Finset.mem_Icc.mp (hsub (hpoints (k - 1) (by omega)))).2⟩
  simpa using (Finset.mem_Icc.mp (hsub (hpoints 0 (by omega)))).1

private theorem progression_cases {N k a d : ℕ} (hk : 1 < k) (hN : N ≤ 2 * k - 1)
    (ha : 1 ≤ a) (hd : 0 < d) (hlast : a + (k - 1) * d ≤ N) :
    (d = 1 ∧ a ≤ k) ∨ (d = 2 ∧ a = 1 ∧ N = 2 * k - 1) := by
  have hsmall : d ≤ 2 := by
    by_contra! h
    have hspan : (k - 1) * 3 ≤ (k - 1) * d := Nat.mul_le_mul_left _ (by omega)
    omega
  rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
  · simp only [Nat.mul_one] at hlast
    exact Or.inl ⟨rfl, by omega⟩
  · exact Or.inr ⟨rfl, by omega, by omega⟩

theorem eq_length_of_lt {k N : ℕ} (hk : 1 < k) (hN : N < k) :
    r k N = N := by
  apply le_antisymm
  · apply r_le hk
    intro S hs _
    simpa using Finset.card_le_card hs
  · have hfree : ((Finset.Icc 1 N : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
      apply (free_iff hk).mpr
      rintro ⟨a, d, hd, hpoints⟩
      obtain ⟨ha, hlast⟩ := progression_bounds hk (Subset.rfl) hpoints
      have hspan : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right _ hd
      omega
    simpa using card_le_r (Subset.rfl) hfree

private theorem r_le_pred {k N : ℕ} (hk : 1 < k) (hkN : k ≤ N) : r k N ≤ N - 1 := by
  apply r_le hk
  intro S hsub hfree
  have hneq : S ≠ Finset.Icc 1 N := by
    intro heq
    apply (free_iff hk).mp hfree
    refine ⟨1, 1, by decide, ?_⟩
    intro i hi
    change 1 + i * 1 ∈ S
    rw [heq]
    simp only [Finset.mem_Icc, Nat.mul_one]
    omega
  have hcard : S.card < N := by
    simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩)
  omega

private theorem middle_free {k N : ℕ} (hk : 1 < k) (hN : N ≤ 2 * k - 1)
    (hcase : N < 2 * k - 1 ∨ k % 2 = 1) :
    (((Finset.Icc 1 N).erase k : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  apply (free_iff hk).mpr
  rintro ⟨a, d, hd, hpoints⟩
  obtain ⟨ha, hlast⟩ := progression_bounds hk (Finset.erase_subset _ _) hpoints
  rcases progression_cases hk hN ha hd hlast with ⟨rfl, hak⟩ | ⟨rfl, rfl, hbound⟩
  · have heq : a + (k - a) * 1 = k := by omega
    have hm := hpoints (k - a) (by omega)
    rw [heq] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  · have hodd := hcase.resolve_left (by omega)
    have heq : 1 + (k / 2) * 2 = k := by omega
    have hm := hpoints (k / 2) (by omega)
    rw [heq] at hm
    exact (Finset.mem_erase.mp hm).1 rfl

private theorem eq_pred_of_middle {k N : ℕ} (hk : 1 < k) (hkN : k ≤ N)
    (hfree : (((Finset.Icc 1 N).erase k : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) :
    r k N = N - 1 := by
  refine le_antisymm (r_le_pred hk hkN) ?_
  have hcard : ((Finset.Icc 1 N).erase k).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, hkN⟩)]
    simp
  rw [← hcard]
  exact card_le_r (Finset.erase_subset _ _) hfree

theorem eq_pred_of_lt_twice {k N : ℕ} (hk : 1 < k) (hkN : k ≤ N)
    (hN : N < 2 * k - 1) : r k N = N - 1 :=
  eq_pred_of_middle hk hkN (middle_free hk (by omega) (Or.inl hN))

theorem eq_boundary_odd {k : ℕ} (hk : 1 < k) (hodd : k % 2 = 1) :
    r k (2 * k - 1) = 2 * k - 2 := by
  rw [eq_pred_of_middle hk (by omega) (middle_free hk le_rfl (Or.inr hodd))]
  omega

theorem eq_boundary_even {k : ℕ} (hk : 1 < k) (heven : k % 2 = 0) :
    r k (2 * k - 1) = 2 * k - 3 := by
  let N := 2 * k - 1
  have hN : N = 2 * k - 1 := rfl
  have hinterval : (Finset.Icc 1 N).card = N := by simp
  have upper : r k N ≤ N - 2 := by
    apply r_le hk
    intro S hsub hfree
    by_contra! hlarge
    let missing := Finset.Icc 1 N \ S
    have hsmall : missing.card ≤ 1 := by
      change ((Finset.Icc 1 N) \ S).card ≤ 1
      rw [Finset.card_sdiff_of_subset hsub, hinterval]
      omega
    have noAP := (free_iff hk).mp hfree
    have mem_missing {x : ℕ} (hx : 1 ≤ x) (hxN : x ≤ N) (hno : x ∉ S) :
        x ∈ missing :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx, hxN⟩, hno⟩
    have gap (a : ℕ) (ha : 1 ≤ a) (hlast : a + k - 1 ≤ N) :
        ∃ x ∈ missing, a ≤ x ∧ x ≤ a + k - 1 := by
      by_contra hnogap
      apply noAP
      refine ⟨a, 1, by decide, ?_⟩
      intro i hi
      change a + i * 1 ∈ S
      rw [Nat.mul_one]
      by_contra hno
      exact hnogap ⟨a + i, mem_missing (by omega) (by omega) hno, by omega, by omega⟩
    obtain ⟨x, hx, hxlo, hxhi⟩ := gap 1 (by decide) (by omega)
    obtain ⟨y, hy, hylo, hyhi⟩ := gap k (by omega) (by omega)
    have hxy : x = y := Finset.card_le_one_iff.mp hsmall hx hy
    have hxk : x = k := by omega
    have only_k (z : ℕ) (hz : z ∈ missing) : z = k :=
      (Finset.card_le_one_iff.mp hsmall hz hx).trans hxk
    apply noAP
    refine ⟨1, 2, by decide, ?_⟩
    intro i hi
    change 1 + i * 2 ∈ S
    by_contra hno
    have heq := only_k _ (mem_missing (by omega) (by omega) hno)
    omega
  have lower : N - 2 ≤ r k N := by
    let middle := (Finset.Icc 1 N).erase k
    let S := middle.erase 1
    have hsub : S ⊆ Finset.Icc 1 N :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hkmem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have honemem : 1 ∈ middle := by
      apply Finset.mem_erase.mpr
      exact ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hcard : S.card = N - 2 := by
      change (middle.erase 1).card = N - 2
      rw [Finset.card_erase_of_mem honemem]
      change ((Finset.Icc 1 N).erase k).card - 1 = N - 2
      rw [Finset.card_erase_of_mem hkmem, hinterval]
      omega
    have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
      apply (free_iff hk).mpr
      rintro ⟨a, d, hd, hpoints⟩
      obtain ⟨ha, hlast⟩ := progression_bounds hk hsub hpoints
      rcases progression_cases hk le_rfl ha hd hlast with ⟨rfl, hak⟩ | ⟨rfl, rfl, -⟩
      · have hmid := hpoints (k - a) (by omega)
        rw [show a + (k - a) * 1 = k by omega] at hmid
        have hm : k ∈ middle := (Finset.mem_erase.mp hmid).2
        exact (Finset.mem_erase.mp hm).1 rfl
      · have hfirst : 1 ∈ S := by simpa using hpoints 0 (by omega)
        exact (Finset.mem_erase.mp hfirst).1 rfl
    rw [← hcard]
    exact card_le_r hsub hfree
  change r k N = 2 * k - 3
  omega

end Erdos142ShortIntervals
