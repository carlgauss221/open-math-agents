import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Nat.ModEq

/-! Exact values of the progression-free extremal function on short intervals.

For `k ≥ 2`, the maximum is `N` when `N < k` and `N - 1` when `k ≤ N < 2*k - 1`.
At `N = 2*k - 1`, it is `N - 1` for odd `k` and `N - 2` for even `k`.

For `k ≥ 5`, it is `N - 2` throughout `2*k ≤ N ≤ 3*k - 3`. At `N = 3*k - 2`,
two omissions suffice exactly for residues `1, 4, 5` of `k` modulo six.
At `N = 3*k - 1`, they suffice exactly for residues `1, 5`. The remaining
boundary cases and `N = 3*k` require three omissions.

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

private theorem r_lower_of_holes {k N m : ℕ} (hk : 1 < k) (D : Finset ℕ)
    (hcard : D.card ≤ m)
    (hits : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + (k - 1) * d ≤ N →
      ∃ x ∈ D, a ≤ x ∧ x ≤ a + (k - 1) * d ∧ x % d = a % d) :
    N - m ≤ r k N := by
  let S := Finset.Icc 1 N \ D
  have hsub : S ⊆ Finset.Icc 1 N := Finset.sdiff_subset
  have hsize : N - m ≤ S.card := by
    have h := Finset.card_le_card_sdiff_add_card
      (s := Finset.Icc 1 N) (t := D)
    have hN : (Finset.Icc 1 N).card = N := by simp
    change (Finset.Icc 1 N).card ≤ S.card + D.card at h
    omega
  refine hsize.trans (card_le_r hsub ((free_iff hk).mpr ?_))
  rintro ⟨a, d, hd, hpoints⟩
  obtain ⟨ha, hlast⟩ := progression_bounds hk hsub hpoints
  obtain ⟨x, hx, hax, hxl, hmod⟩ := hits a d ha hd hlast
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hax).mp (show a ≡ x [MOD d] from hmod.symm)
  have hxi : x = a + i * d := by
    rw [Nat.mul_comm i d]
    omega
  have hmul : i * d ≤ (k - 1) * d := by omega
  have hil : i ≤ k - 1 := Nat.le_of_mul_le_mul_right hmul hd
  have hmem := hpoints i (by omega)
  rw [← hxi] at hmem
  exact (Finset.mem_sdiff.mp hmem).2 hx

private theorem progression_hole {k N a d : ℕ} {S : Finset ℕ} (hk : 1 < k)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) (ha : 1 ≤ a) (hd : 0 < d)
    (hlast : a + (k - 1) * d ≤ N) :
    ∃ x ∈ Finset.Icc 1 N \ S, a ≤ x ∧ x ≤ a + (k - 1) * d ∧ x % d = a % d := by
  by_contra h
  apply (free_iff hk).mp hfree
  refine ⟨a, d, hd, ?_⟩
  intro i hi
  change a + i * d ∈ S
  by_contra hn
  have hle : a + i * d ≤ a + (k - 1) * d :=
    Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a
  exact h ⟨a + i * d, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle.trans hlast⟩, hn⟩,
    by omega, hle, by simp⟩

private theorem r_upper_of_holes {k N m : ℕ} (hk : 1 < k)
    (hholes : ∀ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree k →
      m ≤ (Finset.Icc 1 N \ S).card) :
    r k N ≤ N - m := by
  apply r_le hk
  intro S hsub hfree
  have hm := hholes S hfree
  rw [Finset.card_sdiff_of_subset hsub, show (Finset.Icc 1 N).card = N by simp] at hm
  have hs : S.card ≤ N := by simpa using Finset.card_le_card hsub
  omega

/-- Choose an omitted point in each of the first and last intervals of length `k`. -/
private theorem endpoint_holes {k N : ℕ} {S : Finset ℕ} (hk : 1 < k)
    (hN : 2 * k ≤ N) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ∃ x ∈ Finset.Icc 1 N \ S, ∃ y ∈ Finset.Icc 1 N \ S,
      1 ≤ x ∧ x ≤ k ∧ N - k + 1 ≤ y ∧ y ≤ N := by
  obtain ⟨x, hx, hxa, hxl, -⟩ := progression_hole (N := N) (a := 1) (d := 1) hk hfree
    (by decide) (by decide) (by omega)
  obtain ⟨y, hy, hya, hyl, -⟩ := progression_hole (N := N) (a := N - k + 1) (d := 1) hk hfree
    (by omega) (by decide) (by omega)
  exact ⟨x, hx, y, hy, hxa, by omega, hya, by omega⟩

private theorem r_le_sub_two {k N : ℕ} (hk : 1 < k) (hN : 2 * k ≤ N) :
    r k N ≤ N - 2 := by
  apply r_upper_of_holes hk
  intro S hfree
  obtain ⟨x, hx, y, hy, hxlo, hxhi, hylo, hyhi⟩ := endpoint_holes hk hN hfree
  have hxy : x ≠ y := by omega
  have h := Finset.card_le_card (s := {x, y}) (t := Finset.Icc 1 N \ S)
    (by simp [Finset.insert_subset_iff, hx, hy])
  simpa [hxy] using h

private theorem two_hole_pattern {k N : ℕ} {S : Finset ℕ} (hk : 1 < k)
    (hN : 2 * k ≤ N) (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hcard : (Finset.Icc 1 N \ S).card ≤ 2) :
    ∃ x y : ℕ, Finset.Icc 1 N \ S = {x, y} ∧
      1 ≤ x ∧ x ≤ k ∧ N - k + 1 ≤ y ∧ y ≤ N ∧ y ≤ x + k ∧ x % 2 ≠ y % 2 := by
  obtain ⟨x, hx, y, hy, hxlo, hxhi, hylo, hyhi⟩ := endpoint_holes hk hN hfree
  have hxy : x ≠ y := by omega
  have hsub : ({x, y} : Finset ℕ) ⊆ Finset.Icc 1 N \ S := by
    simp [Finset.insert_subset_iff, hx, hy]
  have heq : Finset.Icc 1 N \ S = {x, y} :=
    (Finset.eq_of_subset_of_card_le hsub (by simpa [hxy] using hcard)).symm
  have hgap : y ≤ x + k := by
    by_contra! hlarge
    obtain ⟨z, hz, hzlo, hzhi, -⟩ := progression_hole (N := N) (a := x + 1) (d := 1) hk hfree
      (by omega) (by decide) (by omega)
    rw [heq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    omega
  obtain ⟨oddHole, hodd, -, -, hoddMod⟩ :=
    progression_hole (N := N) (a := 1) (d := 2) hk hfree (by decide) (by decide) (by omega)
  obtain ⟨evenHole, heven, -, -, hevenMod⟩ :=
    progression_hole (N := N) (a := 2) (d := 2) hk hfree (by decide) (by decide) (by omega)
  rw [heq] at hodd heven
  simp only [Finset.mem_insert, Finset.mem_singleton] at hodd heven
  refine ⟨x, y, heq, hxlo, hxhi, hylo, hyhi, hgap, ?_⟩
  omega

private theorem step_le_three {k N a d : ℕ} (hk : 4 < k) (hN : N ≤ 3 * k)
    (ha : 1 ≤ a) (hlast : a + (k - 1) * d ≤ N) : d ≤ 3 := by
  by_contra! h
  have hspan : (k - 1) * 4 ≤ (k - 1) * d := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem lower_two_holes {k N : ℕ} (hk : 4 < k) (hN : N ≤ 3 * k - 1)
    (heven : k % 2 = 0 → N ≤ 3 * k - 2)
    (hresidue : 3 * k - 2 ≤ N → k % 3 = 1 ∨ (k % 2 = 1 ∧ k % 3 = 2)) :
    N - 2 ≤ r k N := by
  let y := if k % 2 = 0 then 2 * k - 1 else 2 * k
  have hy : (k % 2 = 0 ∧ y = 2 * k - 1 ∧ N ≤ 3 * k - 2) ∨
      (k % 2 = 1 ∧ y = 2 * k) := by
    by_cases h : k % 2 = 0
    · exact Or.inl ⟨h, by simp [y, h], heven h⟩
    · exact Or.inr ⟨by omega, by simp [y, h]⟩
  have hky : k ≠ y := by omega
  apply r_lower_of_holes (by omega) ({k, y} : Finset ℕ) (by simp [hky])
  intro a d ha hd hlast
  have hdle := step_le_three hk (by omega) ha hlast
  have hkmem : k ∈ ({k, y} : Finset ℕ) := by simp
  have hymem : y ∈ ({k, y} : Finset ℕ) := by simp
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
  · by_cases h : a ≤ k
    · exact ⟨k, hkmem, h, by omega, by omega⟩
    · exact ⟨y, hymem, by omega, by omega, by omega⟩
  · by_cases h : a % 2 = k % 2
    · exact ⟨k, hkmem, by omega, by omega, h.symm⟩
    · exact ⟨y, hymem, by omega, by omega, by omega⟩
  · have hres := hresidue (by omega)
    by_cases h : a % 3 = k % 3
    · exact ⟨k, hkmem, by omega, by omega, h.symm⟩
    · exact ⟨y, hymem, by omega, by omega, by omega⟩

theorem eq_sub_two_before_step_three {k N : ℕ} (hk : 4 < k)
    (hlo : 2 * k ≤ N) (hhi : N ≤ 3 * k - 3) :
    r k N = N - 2 :=
  le_antisymm (r_le_sub_two (by omega) hlo)
    (lower_two_holes hk (by omega) (by omega) (by omega))

private theorem choose_stride {k : ℕ} (hk : 4 < k) :
    ∃ s : ℕ, s ≤ k ∧ k + 1 ≤ 2 * s ∧ s % 2 = 1 ∧ s % 3 ≠ 0 := by
  by_cases he : k % 2 = 0
  · by_cases h : k % 3 = 1
    · exact ⟨k - 3, by omega, by omega, by omega, by omega⟩
    · exact ⟨k - 1, by omega, by omega, by omega, by omega⟩
  · by_cases h : k % 3 = 0
    · exact ⟨k - 2, by omega, by omega, by omega, by omega⟩
    · exact ⟨k, by omega, by omega, by omega, h⟩

/-- Three equally spaced omissions meet every possible common difference up to `3*k`. -/
private theorem lower_three_holes {k N : ℕ} (hk : 4 < k) (hN : N ≤ 3 * k) :
    N - 3 ≤ r k N := by
  obtain ⟨s, hsk, hslo, hsodd, hscoprime⟩ := choose_stride hk
  let x := 2 * k + 1 - 2 * s
  let y := 2 * k + 1 - s
  let z := 2 * k + 1
  have hx : x = 2 * k + 1 - 2 * s := rfl
  have hy : y = x + s := by
    dsimp [x, y]
    omega
  have hz : z = y + s := by
    dsimp [y, z]
    omega
  have hzk : z = 2 * k + 1 := rfl
  have hxy : x ≠ y := by omega
  have hxz : x ≠ z := by omega
  have hyz : y ≠ z := by omega
  apply r_lower_of_holes (by omega) ({x, y, z} : Finset ℕ) (by simp [hxy, hxz, hyz])
  intro a d ha hd hlast
  have hdle := step_le_three hk hN ha hlast
  have hxm : x ∈ ({x, y, z} : Finset ℕ) := by simp
  have hym : y ∈ ({x, y, z} : Finset ℕ) := by simp
  have hzm : z ∈ ({x, y, z} : Finset ℕ) := by simp
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
  · by_cases hax : a ≤ x
    · exact ⟨x, hxm, hax, by omega, by omega⟩
    · by_cases hay : a ≤ y
      · exact ⟨y, hym, hay, by omega, by omega⟩
      · exact ⟨z, hzm, by omega, by omega, by omega⟩
  · by_cases haeven : a % 2 = 0
    · exact ⟨y, hym, by omega, by omega, by omega⟩
    · by_cases hax : a ≤ x
      · exact ⟨x, hxm, hax, by omega, by omega⟩
      · exact ⟨z, hzm, by omega, by omega, by omega⟩
  · by_cases hax : x % 3 = a % 3
    · exact ⟨x, hxm, by omega, by omega, hax⟩
    · by_cases hay : y % 3 = a % 3
      · exact ⟨y, hym, by omega, by omega, hay⟩
      · have hyMod : y % 3 = (x % 3 + s % 3) % 3 := by rw [hy, Nat.add_mod x s 3]
        have hzMod : z % 3 = (y % 3 + s % 3) % 3 := by rw [hz, Nat.add_mod y s 3]
        have hmod : z % 3 = a % 3 := by
          rcases (show s % 3 = 1 ∨ s % 3 = 2 by omega) with hs | hs <;>
            rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with hx0 | hx0 | hx0 <;>
            rw [hs, hx0] at hyMod <;> rw [hs, hyMod] at hzMod <;> omega
        exact ⟨z, hzm, by omega, by omega, hmod⟩

private theorem r_le_sub_three_at_boundary {k N : ℕ} (hk : 4 < k)
    (hlo : 3 * k - 2 ≤ N)
    (hbad : ¬ ((k % 2 = 1 ∧ k % 3 ≠ 0 ∧ N ≤ 3 * k - 1) ∨
      (k % 6 = 4 ∧ N = 3 * k - 2))) : r k N ≤ N - 3 := by
  apply r_upper_of_holes (by omega)
  intro S hfree
  by_contra! hcard
  obtain ⟨x, y, heq, hxlo, hxhi, hylo, hyhi, hgap, hparity⟩ :=
    two_hole_pattern (N := N) (by omega) (by omega) hfree (by omega)
  obtain ⟨z, hz, -, -, hzmod⟩ :=
    progression_hole (N := N) (a := 1) (d := 3) (by omega) hfree (by decide) (by decide) (by omega)
  rw [heq] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  have hhit : x % 3 = 1 ∨ y % 3 = 1 := by rcases hz with rfl | rfl <;> omega
  rcases (show x = k - 1 ∨ x = k by omega) with hx | hx <;>
    rcases (show y = 2 * k - 1 ∨ y = 2 * k by omega) with hy | hy
  · exact hbad (Or.inl ⟨by omega, by omega, by omega⟩)
  · omega
  · exact hbad (Or.inr ⟨by omega, by omega⟩)
  · exact hbad (Or.inl ⟨by omega, by omega, by omega⟩)

theorem eq_three_mul_sub_two {k : ℕ} (hk : 4 < k) :
    r k (3 * k - 2) = 3 * k - 2 -
      (if k % 6 = 1 ∨ k % 6 = 4 ∨ k % 6 = 5 then 2 else 3) := by
  split
  · rename_i h
    exact le_antisymm (r_le_sub_two (by omega) (by omega))
      (lower_two_holes hk (by omega) (by omega) (by omega))
  · rename_i h
    exact le_antisymm (r_le_sub_three_at_boundary hk (by omega) (by omega))
      (lower_three_holes hk (by omega))

theorem eq_three_mul_sub_one {k : ℕ} (hk : 4 < k) :
    r k (3 * k - 1) = 3 * k - 1 -
      (if k % 6 = 1 ∨ k % 6 = 5 then 2 else 3) := by
  split
  · rename_i h
    exact le_antisymm (r_le_sub_two (by omega) (by omega))
      (lower_two_holes hk (by omega) (by omega) (by omega))
  · rename_i h
    exact le_antisymm (r_le_sub_three_at_boundary hk (by omega) (by omega))
      (lower_three_holes hk (by omega))

theorem eq_three_mul {k : ℕ} (hk : 4 < k) : r k (3 * k) = 3 * k - 3 :=
  le_antisymm (r_le_sub_three_at_boundary hk (by omega) (by omega)) (lower_three_holes hk le_rfl)

end Erdos142ShortIntervals
