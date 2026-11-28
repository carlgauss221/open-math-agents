import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Nat.ModEq

/-! Exact values of the progression-free extremal function on short intervals.

For `k ≥ 2`, the maximum is `N` when `N < k` and `N - 1` when `k ≤ N < 2*k - 1`.
At `N = 2*k - 1`, it is `N - 1` for odd `k` and `N - 2` for even `k`.

For `k ≥ 5`, it is `N - 2` throughout `2*k ≤ N ≤ 3*k - 3`. At `N = 3*k - 2`,
two omissions suffice exactly for residues `1, 4, 5` of `k` modulo six.
At `N = 3*k - 1`, they suffice exactly for residues `1, 5`. The remaining
boundary cases and `N = 3*k` require three omissions.

For `k ≥ 5` and `4*k - 3 ≤ N ≤ 4*k - 1`, the value is `N - 3` for residues
`1, 5` modulo six and `N - 4` for the other residues. The intervening band
`3*k ≤ N ≤ 4*k - 4` is treated separately in Left to Solve note #179083.
At those three lengths the values for `k = 3` are `5, 5, 6`, and for `k = 4`
they are `9, 9, 10`. For `k = 2` and `N ≥ 1` the value is `1`.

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

private theorem step_le_three {k N a d : ℕ} (hk : 1 < k) (hN : N ≤ 4 * k - 4)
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
  have hdle := step_le_three (by omega) (by omega) ha hlast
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

private theorem three_residue_cover {a x y z s : ℕ} (hy : y = x + s) (hz : z = y + s)
    (hs : s % 3 ≠ 0) : x % 3 = a % 3 ∨ y % 3 = a % 3 ∨ z % 3 = a % 3 := by
  by_cases hax : x % 3 = a % 3
  · exact Or.inl hax
  by_cases hay : y % 3 = a % 3
  · exact Or.inr (Or.inl hay)
  refine Or.inr (Or.inr ?_)
  have hyMod : y % 3 = (x % 3 + s % 3) % 3 := by rw [hy, Nat.add_mod x s 3]
  have hzMod : z % 3 = (y % 3 + s % 3) % 3 := by rw [hz, Nat.add_mod y s 3]
  rcases (show s % 3 = 1 ∨ s % 3 = 2 by omega) with hs' | hs' <;>
    rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with hx | hx | hx <;>
    rw [hs', hx] at hyMod <;> rw [hs', hyMod] at hzMod <;> omega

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
  have hdle := step_le_three (by omega) (by omega) ha hlast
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
  · rcases three_residue_cover (a := a) hy hz hscoprime with hmod | hmod | hmod
    · exact ⟨x, hxm, by omega, by omega, hmod⟩
    · exact ⟨y, hym, by omega, by omega, hmod⟩
    · exact ⟨z, hzm, by omega, by omega, hmod⟩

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

private theorem three_hole_pattern {k N : ℕ} {S : Finset ℕ} (hk : 1 < k)
    (hN : 3 * k ≤ N) (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hcard : (Finset.Icc 1 N \ S).card ≤ 3) :
    ∃ x y z : ℕ, Finset.Icc 1 N \ S = {x, y, z} ∧
      x ≤ k ∧ y ≤ x + k ∧ z ≤ y + k ∧ N - k + 1 ≤ z := by
  obtain ⟨x, hx, z, hz, hxlo, hxhi, hzlo, hzhi⟩ :=
    endpoint_holes (N := N) hk (by omega) hfree
  obtain ⟨y, hy, hylo, hyhi, -⟩ := progression_hole (N := N) (a := k + 1) (d := 1)
    hk hfree (by omega) (by decide) (by omega)
  have hxy : x ≠ y := by omega
  have hxz : x ≠ z := by omega
  have hyz : y ≠ z := by omega
  have hsub : ({x, y, z} : Finset ℕ) ⊆ Finset.Icc 1 N \ S := by
    simp [Finset.insert_subset_iff, hx, hy, hz]
  have heq : Finset.Icc 1 N \ S = {x, y, z} :=
    (Finset.eq_of_subset_of_card_le hsub (by simpa [hxy, hxz, hyz] using hcard)).symm
  have hit (a : ℕ) (ha : 1 ≤ a) (hlast : a + (k - 1) * 1 ≤ N) :
      (a ≤ x ∧ x ≤ a + k - 1) ∨ (a ≤ y ∧ y ≤ a + k - 1) ∨ (a ≤ z ∧ z ≤ a + k - 1) := by
    obtain ⟨u, hu, hual, huah, -⟩ := progression_hole hk hfree ha (by decide) hlast
    rw [heq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> omega
  have hgap1 : y ≤ x + k := by
    by_contra! h
    have hh := hit (x + 1) (by omega) (by omega)
    omega
  have hgap2 : z ≤ y + k := by
    by_contra! h
    have hh := hit (y + 1) (by omega) (by omega)
    omega
  exact ⟨x, y, z, heq, hxhi, hgap1, hgap2, hzlo⟩

private theorem one_of_three_holes {k N x y z a d : ℕ} {S : Finset ℕ} (hk : 1 < k)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) (heq : Finset.Icc 1 N \ S = {x, y, z})
    (ha : 1 ≤ a) (hd : 0 < d) (hlast : a + (k - 1) * d ≤ N) :
    (a ≤ x ∧ x ≤ a + (k - 1) * d ∧ x % d = a % d) ∨
      (a ≤ y ∧ y ≤ a + (k - 1) * d ∧ y % d = a % d) ∨
      (a ≤ z ∧ z ≤ a + (k - 1) * d ∧ z % d = a % d) := by
  obtain ⟨u, hu, hlu, huh, hum⟩ := progression_hole hk hf ha hd hlast
  rw [heq] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact Or.inl ⟨hlu, huh, hum⟩
  · exact Or.inr (Or.inl ⟨hlu, huh, hum⟩)
  · exact Or.inr (Or.inr ⟨hlu, huh, hum⟩)

private theorem alternating_parities {k N x y z : ℕ} {S : Finset ℕ} (hk : 1 < k)
    (hN : 3 * k ≤ N) (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (heq : Finset.Icc 1 N \ S = {x, y, z}) (hx : x ≤ k) (hz : N - k + 1 ≤ z) :
    x % 2 ≠ y % 2 ∧ y % 2 ≠ z % 2 := by
  constructor
  · have firstHits (a : ℕ) (ha : 1 ≤ a) (hal : a ≤ 2) :
        x % 2 = a % 2 ∨ y % 2 = a % 2 := by
      have h := one_of_three_holes (d := 2) hk hfree heq ha (by decide) (by omega)
      rcases h with h | h | h <;> omega
    have h1 := firstHits 1 (by decide) (by decide)
    have h2 := firstHits 2 (by decide) (by decide)
    omega
  · have lastHits (a : ℕ) (ha : N - 2 * k + 1 ≤ a) (hal : a ≤ N - 2 * k + 2) :
        y % 2 = a % 2 ∨ z % 2 = a % 2 := by
      have h := one_of_three_holes (a := a) (d := 2) hk hfree heq
        (by omega) (by decide) (by omega)
      rcases h with h | h | h <;> omega
    have h1 := lastHits (N - 2 * k + 1) (by omega) (by omega)
    have h2 := lastHits (N - 2 * k + 2) (by omega) (by omega)
    have hop : (N - 2 * k + 1) % 2 ≠ (N - 2 * k + 2) % 2 := by omega
    omega

private theorem different_residues_mod_three {k N x y z : ℕ} {S : Finset ℕ} (hk : 1 < k)
    (hN : 3 * k ≤ N) (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (heq : Finset.Icc 1 N \ S = {x, y, z}) :
    x % 3 ≠ y % 3 ∧ y % 3 ≠ z % 3 := by
  have hits (a : ℕ) (ha : 1 ≤ a) (hal : a ≤ 3) :
      x % 3 = a % 3 ∨ y % 3 = a % 3 ∨ z % 3 = a % 3 := by
    have h := one_of_three_holes (d := 3) hk hfree heq ha (by decide) (by omega)
    rcases h with h | h | h <;> omega
  have h0 := hits 3 (by decide) (by decide)
  have h1 := hits 1 (by decide) (by decide)
  have h2 := hits 2 (by decide) (by decide)
  constructor
  · intro h
    rw [h] at h0 h1 h2
    omega
  · intro h
    rw [h] at h0 h1 h2
    omega

private theorem gap_even {k a b : ℕ} (hk : k % 2 = 0)
    (hb : b ≤ a + k) (hpar : a % 2 ≠ b % 2) : b + 1 ≤ a + k := by
  by_contra! h
  have he : b = a + k := by omega
  apply hpar
  rw [he, Nat.add_mod a k 2, hk, Nat.add_zero, Nat.mod_mod]

private theorem gap_odd_multiple_three {k a b : ℕ} (hk : k % 2 = 1) (hk3 : k % 3 = 0)
    (hb : b ≤ a + k) (hpar : a % 2 ≠ b % 2) (hmod : a % 3 ≠ b % 3) :
    b + 2 ≤ a + k := by
  by_contra! h
  rcases (show b = a + k ∨ b = a + (k - 1) by omega) with he | he
  · apply hmod
    rw [he, Nat.add_mod a k 3, hk3, Nat.add_zero, Nat.mod_mod]
  · have hk' : (k - 1) % 2 = 0 := by omega
    apply hpar
    rw [he, Nat.add_mod a (k - 1) 2, hk', Nat.add_zero, Nat.mod_mod]

private theorem even_holes_avoid_first_step_four {k x : ℕ} (hk : k % 2 = 0)
    (hk' : 4 < k) (hm : x ∈ ({k, 2 * k - 1, 3 * k - 2} : Finset ℕ)) :
    x % 4 ≠ 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have hmod : k % 4 = 0 ∨ k % 4 = 2 := by omega
  rcases hm with rfl | rfl | rfl <;> rcases hmod with hr | hr <;> omega

private theorem odd_gaps_do_not_fit {k N x y z : ℕ} (hN : 4 * k - 3 ≤ N)
    (hx : x ≤ k) (hxy : y + 2 ≤ x + k) (hyz : z + 2 ≤ y + k)
    (hz : N - k + 1 ≤ z) : False := by omega

private theorem r_le_sub_four_at_step_four {k N : ℕ} (hk : 4 < k)
    (hN : 4 * k - 3 ≤ N) (hbad : ¬ (k % 2 = 1 ∧ k % 3 ≠ 0)) :
    r k N ≤ N - 4 := by
  have hthree : 3 * k ≤ N := by omega
  apply r_upper_of_holes (by omega)
  intro S hfree
  by_contra! hcard
  obtain ⟨x, y, z, heq, hx, hxy, hyz, hz⟩ :=
    three_hole_pattern (by omega) hthree hfree (by omega)
  obtain ⟨hparXY, hparYZ⟩ := alternating_parities (by omega) hthree hfree heq hx hz
  by_cases he : k % 2 = 0
  · have hxy' := gap_even he hxy hparXY
    have hyz' := gap_even he hyz hparYZ
    have hxk : x = k := by omega
    have hyk : y = 2 * k - 1 := by omega
    have hzk : z = 3 * k - 2 := by omega
    obtain ⟨w, hw, -, -, hmod⟩ := progression_hole (N := N) (a := 1) (d := 4) (by omega) hfree
      (by decide) (by decide) (by omega)
    rw [heq, hxk, hyk, hzk] at hw
    exact even_holes_avoid_first_step_four he hk hw hmod
  · have ho : k % 2 = 1 := by omega
    have hzero : k % 3 = 0 := by
      by_contra hn
      exact hbad ⟨ho, hn⟩
    obtain ⟨hmodXY, hmodYZ⟩ := different_residues_mod_three (by omega) hthree hfree heq
    have hxy' := gap_odd_multiple_three ho hzero hxy hparXY hmodXY
    have hyz' := gap_odd_multiple_three ho hzero hyz hparYZ hmodYZ
    exact odd_gaps_do_not_fit hN hx hxy' hyz' hz

private theorem step_le_four {k N a d : ℕ} (hk : 4 < k) (hN : N ≤ 4 * k - 1)
    (ha : 1 ≤ a) (hlast : a + (k - 1) * d ≤ N) : d ≤ 4 := by
  by_contra! h
  have hspan : (k - 1) * 5 ≤ (k - 1) * d := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem step_three_gap {a b : ℕ} (hle : a < b) (hmod : a % 3 = b % 3) :
    a + 3 ≤ b := by
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hle.le).mp (show a ≡ b [MOD 3] from hmod)
  omega

private theorem lower_three_holes_at_step_four {k N : ℕ} (hk : 4 < k)
    (hN : N ≤ 4 * k - 1) (hodd : k % 2 = 1) (hmod3 : k % 3 ≠ 0) :
    N - 3 ≤ r k N := by
  apply r_lower_of_holes (by omega) ({k, 2 * k, 3 * k} : Finset ℕ) Finset.card_le_three
  intro a d ha hd hlast
  have hdle := step_le_four hk hN ha hlast
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl | rfl | rfl | rfl
  · by_cases h : a ≤ k
    · exact ⟨k, by simp, h, by omega, by omega⟩
    · by_cases h' : a ≤ 2 * k
      · exact ⟨2 * k, by simp, h', by omega, by omega⟩
      · exact ⟨3 * k, by simp, by omega, by omega, by omega⟩
  · by_cases h : a % 2 = 0
    · exact ⟨2 * k, by simp, by omega, by omega, by omega⟩
    · by_cases h' : a ≤ k
      · exact ⟨k, by simp, h', by omega, by omega⟩
      · exact ⟨3 * k, by simp, by omega, by omega, by omega⟩
  · have hy : 2 * k = k + k := by omega
    have hz : 3 * k = 2 * k + k := by omega
    rcases three_residue_cover (a := a) hy hz hmod3 with hm | hm | hm
    · refine ⟨k, by simp, ?_, by omega, hm⟩
      by_contra! h
      have hl := step_three_gap h hm
      omega
    · exact ⟨2 * k, by simp, by omega, by omega, hm⟩
    · exact ⟨3 * k, by simp, by omega, by omega, hm⟩
  · by_cases h : a = 2
    · exact ⟨2 * k, by simp, by omega, by omega, by omega⟩
    · by_cases hm : k % 4 = a % 4
      · exact ⟨k, by simp, by omega, by omega, hm⟩
      · refine ⟨3 * k, by simp, by omega, by omega, ?_⟩
        rcases (show k % 4 = 1 ∨ k % 4 = 3 by omega) with h₁ | h₃ <;> omega

private theorem four_residues_finite :
    ∀ a x s : Fin 4, s.val % 2 = 1 →
      x.val = a.val ∨ (x.val + s.val) % 4 = a.val ∨
      ((x.val + s.val) % 4 + s.val) % 4 = a.val ∨
      (((x.val + s.val) % 4 + s.val) % 4 + s.val) % 4 = a.val := by decide

private theorem four_residue_cover {a x y z w s : ℕ}
    (hy : y = x + s) (hz : z = y + s) (hw : w = z + s) (hs : s % 2 = 1) :
    x % 4 = a % 4 ∨ y % 4 = a % 4 ∨ z % 4 = a % 4 ∨ w % 4 = a % 4 := by
  have hyMod : y % 4 = (x % 4 + s % 4) % 4 := by rw [hy, Nat.add_mod x s 4]
  have hzMod : z % 4 = (y % 4 + s % 4) % 4 := by rw [hz, Nat.add_mod y s 4]
  have hwMod : w % 4 = (z % 4 + s % 4) % 4 := by rw [hw, Nat.add_mod z s 4]
  have hs' : (s % 4) % 2 = 1 := by rw [Nat.mod_mod_of_dvd s (by decide : 2 ∣ 4), hs]
  have h := four_residues_finite
    ⟨a % 4, Nat.mod_lt _ (by decide)⟩ ⟨x % 4, Nat.mod_lt _ (by decide)⟩
    ⟨s % 4, Nat.mod_lt _ (by decide)⟩ hs'
  change x % 4 = a % 4 ∨ (x % 4 + s % 4) % 4 = a % 4 ∨
    ((x % 4 + s % 4) % 4 + s % 4) % 4 = a % 4 ∨
    (((x % 4 + s % 4) % 4 + s % 4) % 4 + s % 4) % 4 = a % 4 at h
  rwa [← hyMod, ← hzMod, ← hwMod] at h

private theorem lower_four_holes_at_step_four {k N s : ℕ} (hk : 4 < k) (hN : N ≤ 4 * k - 1)
    (hs : s < k) (hs2 : k + 1 ≤ 2 * s) (hs3 : 2 * k ≤ 3 * s)
    (hsodd : s % 2 = 1) (hsmod3 : s % 3 ≠ 0) :
    N - 4 ≤ r k N := by
  let y := k + s
  let z := k + 2 * s
  let w := k + 3 * s
  have hys : y = k + s := rfl
  have hzs : z = k + 2 * s := rfl
  have hws : w = k + 3 * s := rfl
  have hz : z = y + s := by omega
  have hw : w = z + s := by omega
  apply r_lower_of_holes (by omega) ({k, y, z, w} : Finset ℕ) Finset.card_le_four
  intro a d ha hd hlast
  have hdle := step_le_four hk hN ha hlast
  have hkm : k ∈ ({k, y, z, w} : Finset ℕ) := by simp
  have hym : y ∈ ({k, y, z, w} : Finset ℕ) := by simp
  have hzm : z ∈ ({k, y, z, w} : Finset ℕ) := by simp
  have hwm : w ∈ ({k, y, z, w} : Finset ℕ) := by simp
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl | rfl | rfl | rfl
  · by_cases h : a ≤ k
    · exact ⟨k, hkm, h, by omega, by omega⟩
    · by_cases hya : a ≤ y
      · exact ⟨y, hym, hya, by omega, by omega⟩
      · by_cases hza : a ≤ z
        · exact ⟨z, hzm, hza, by omega, by omega⟩
        · exact ⟨w, hwm, by omega, by omega, by omega⟩
  · by_cases h : a % 2 = k % 2
    · by_cases hka : a ≤ k
      · exact ⟨k, hkm, hka, by omega, h.symm⟩
      · exact ⟨z, hzm, by omega, by omega, by omega⟩
    · by_cases hya : a ≤ y
      · exact ⟨y, hym, hya, by omega, by omega⟩
      · exact ⟨w, hwm, by omega, by omega, by omega⟩
  · rcases three_residue_cover (a := a) hys hz hsmod3 with hm | hm | hm
    · by_cases hka : a ≤ k
      · exact ⟨k, hkm, hka, by omega, hm⟩
      · have hgap := step_three_gap (by omega : k < a) hm
        have hwm3 : w % 3 = k % 3 := by
          rw [hws, Nat.add_mod k (3 * s) 3]
          simp
        exact ⟨w, hwm, by omega, by omega, hwm3.trans hm⟩
    · exact ⟨y, hym, by omega, by omega, hm⟩
    · exact ⟨z, hzm, by omega, by omega, hm⟩
  · rcases four_residue_cover (a := a) hys hz hw hsodd with hm | hm | hm | hm
    · exact ⟨k, hkm, by omega, by omega, hm⟩
    · exact ⟨y, hym, by omega, by omega, hm⟩
    · exact ⟨z, hzm, by omega, by omega, hm⟩
    · exact ⟨w, hwm, by omega, by omega, hm⟩

theorem eq_at_first_step_four {k N : ℕ} (hk : 4 < k) (hlo : 4 * k - 3 ≤ N)
    (hhi : N ≤ 4 * k - 1) :
    r k N = N - (if k % 6 = 1 ∨ k % 6 = 5 then 3 else 4) := by
  split
  · rename_i h
    exact le_antisymm (r_le_sub_three_at_boundary hk (by omega) (by omega))
      (lower_three_holes_at_step_four hk hhi (by omega) (by omega))
  · rename_i h
    refine le_antisymm (r_le_sub_four_at_step_four hk hlo (by omega)) ?_
    by_cases he : k % 2 = 0
    · by_cases h3 : k % 3 = 1
      · apply lower_four_holes_at_step_four (s := k - 3) hk hhi <;> omega
      · apply lower_four_holes_at_step_four (s := k - 1) hk hhi <;> omega
    · apply lower_four_holes_at_step_four (s := k - 2) hk hhi <;> omega

private def blockOmissions (k : ℕ) (x y z : Fin k) : Finset ℕ :=
  {x.val + 1, k + y.val + 1, 2 * k + z.val + 1}

private abbrev hitsShortProgressions (k N : ℕ) (D : Finset ℕ) : Prop :=
  ∀ a : Fin N, ∀ d : Fin 5,
    a.val + 1 + (k - 1) * (d.val + 1) ≤ N →
      ∃ i : Fin k, a.val + 1 + i.val * (d.val + 1) ∈ D

private theorem three_9_upper :
    ∀ x y z : Fin 3, ¬ hitsShortProgressions 3 9 (blockOmissions 3 x y z) := by decide

private theorem four_13_upper :
    ∀ x y z : Fin 4, ¬ hitsShortProgressions 4 13 (blockOmissions 4 x y z) := by decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem three_10_upper :
    ∀ (x y z : Fin 3) (w : Fin 10),
      ¬ hitsShortProgressions 3 10 (insert (w.val + 1) (blockOmissions 3 x y z)) := by decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem four_14_upper :
    ∀ (x y z : Fin 4) (w : Fin 14),
      ¬ hitsShortProgressions 4 14 (insert (w.val + 1) (blockOmissions 4 x y z)) := by decide

private theorem blockOmissions_card {k : ℕ} (x y z : Fin k) :
    (blockOmissions k x y z).card = 3 := by
  have hx := x.isLt
  have hy := y.isLt
  have hxy : x.val + 1 ≠ k + y.val + 1 := by omega
  have hxz : x.val + 1 ≠ 2 * k + z.val + 1 := by omega
  have hyz : k + y.val + 1 ≠ 2 * k + z.val + 1 := by omega
  have hxout : x.val + 1 ∉ ({k + y.val + 1, 2 * k + z.val + 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxy, hxz⟩
  have hyout : k + y.val + 1 ∉ ({2 * k + z.val + 1} : Finset ℕ) := by
    simpa only [Finset.mem_singleton] using hyz
  rw [blockOmissions, Finset.card_insert_of_notMem hxout, Finset.card_insert_of_notMem hyout]
  simp

private theorem one_omission_in_each_block {k N : ℕ} {S : Finset ℕ} (hk : 1 < k)
    (hN : 3 * k ≤ N) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ∃ x y z : Fin k, blockOmissions k x y z ⊆ Finset.Icc 1 N \ S := by
  obtain ⟨a, ha, ha0, ha1, -⟩ := progression_hole (N := N) (a := 1) (d := 1)
    hk hfree (by decide) (by decide) (by omega)
  obtain ⟨b, hb, hb0, hb1, -⟩ := progression_hole (N := N) (a := k + 1) (d := 1)
    hk hfree (by omega) (by decide) (by omega)
  obtain ⟨c, hc, hc0, hc1, -⟩ := progression_hole (N := N) (a := 2 * k + 1) (d := 1)
    hk hfree (by omega) (by decide) (by omega)
  refine ⟨⟨a - 1, by omega⟩, ⟨b - (k + 1), by omega⟩, ⟨c - (2 * k + 1), by omega⟩, ?_⟩
  change ({a - 1 + 1, k + (b - (k + 1)) + 1, 2 * k + (c - (2 * k + 1)) + 1} : Finset ℕ) ⊆
    Finset.Icc 1 N \ S
  rw [show a - 1 + 1 = a by omega, show k + (b - (k + 1)) + 1 = b by omega,
    show 2 * k + (c - (2 * k + 1)) + 1 = c by omega]
  simp [Finset.insert_subset_iff, ha, hb, hc]

private theorem hits_of_omission_cover {k N : ℕ} {S D : Finset ℕ} (hk : 1 < k)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) (hcover : Finset.Icc 1 N \ S ⊆ D) :
    hitsShortProgressions k N D := by
  intro a d hlast
  by_contra hn
  apply (free_iff hk).mp hfree
  refine ⟨a.val + 1, d.val + 1, by omega, ?_⟩
  intro i hi
  change a.val + 1 + i * (d.val + 1) ∈ S
  by_contra hm
  have hle : a.val + 1 + i * (d.val + 1) ≤ N :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right (d.val + 1) (by omega : i ≤ k - 1))
      (a.val + 1)).trans hlast
  have hmissing : a.val + 1 + i * (d.val + 1) ∈ Finset.Icc 1 N \ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hm⟩
  exact hn ⟨⟨i, hi⟩, hcover hmissing⟩

private theorem r_le_sub_four_from_finite_check {k N : ℕ} (hk : 1 < k) (hN : 3 * k ≤ N)
    (cert : ∀ x y z : Fin k, ¬ hitsShortProgressions k N (blockOmissions k x y z)) :
    r k N ≤ N - 4 := by
  apply r_upper_of_holes hk
  intro S hfree
  by_contra! hcard
  obtain ⟨x, y, z, hsub⟩ := one_omission_in_each_block hk hN hfree
  have heq : blockOmissions k x y z = Finset.Icc 1 N \ S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [blockOmissions_card]; omega)
  exact cert x y z (hits_of_omission_cover hk hfree (by rw [heq]))

private theorem r_le_sub_five_from_finite_check {k N : ℕ} (hk : 1 < k) (hN : 3 * k ≤ N)
    (cert : ∀ (x y z : Fin k) (w : Fin N),
      ¬ hitsShortProgressions k N (insert (w.val + 1) (blockOmissions k x y z))) :
    r k N ≤ N - 5 := by
  apply r_upper_of_holes hk
  intro S hfree
  by_contra! hcard
  obtain ⟨x, y, z, hsub⟩ := one_omission_in_each_block hk hN hfree
  let D := Finset.Icc 1 N \ S
  let B := blockOmissions k x y z
  have hrest : (D \ B).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hsub, blockOmissions_card]
    omega
  obtain ⟨w, hw, hcover⟩ : ∃ w ∈ Finset.Icc 1 N, D ⊆ insert w B := by
    by_cases h : (D \ B).Nonempty
    · obtain ⟨w, hw⟩ := h
      refine ⟨w, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1, ?_⟩
      intro p hp
      by_cases hb : p ∈ B
      · exact Finset.mem_insert_of_mem hb
      · have heq := Finset.card_le_one_iff.mp hrest (Finset.mem_sdiff.mpr ⟨hp, hb⟩) hw
        exact Finset.mem_insert.mpr (Or.inl heq)
    · refine ⟨1, Finset.mem_Icc.mpr ⟨by decide, by omega⟩, ?_⟩
      intro p hp
      have hpB : p ∈ B := by
        by_contra hb
        exact h ⟨p, Finset.mem_sdiff.mpr ⟨hp, hb⟩⟩
      exact Finset.mem_insert_of_mem hpB
  have hw' := Finset.mem_Icc.mp hw
  let wf : Fin N := ⟨w - 1, by omega⟩
  have heq : wf.val + 1 = w := by
    dsimp [wf]
    omega
  apply cert x y z wf
  apply hits_of_omission_cover hk hfree
  rw [heq]
  exact hcover

private theorem r_lower_from_finite_hits {k N m : ℕ} (hk : 1 < k)
    (hN : N ≤ (k - 1) * 6) (D : Finset ℕ) (hcard : D.card ≤ m)
    (cert : hitsShortProgressions k N D) : N - m ≤ r k N := by
  apply r_lower_of_holes hk D hcard
  intro a d ha hd hlast
  have hdle : d ≤ 5 := by
    by_contra! h
    have hspan := Nat.mul_le_mul_left (k - 1) (show 6 ≤ d by omega)
    omega
  let ai : Fin N := ⟨a - 1, by omega⟩
  let di : Fin 5 := ⟨d - 1, by omega⟩
  have hai : ai.val + 1 = a := by
    dsimp [ai]
    omega
  have hdi : di.val + 1 = d := by
    dsimp [di]
    omega
  obtain ⟨i, hi⟩ := cert ai di (by rw [hai, hdi]; exact hlast)
  rw [hai, hdi] at hi
  have hle : a + i.val * d ≤ a + (k - 1) * d :=
    Nat.add_le_add_left (Nat.mul_le_mul_right d (by have h := i.isLt; omega)) a
  exact ⟨a + i.val * d, hi, by omega, hle, by simp⟩

private theorem upper_deficit_persists {k N M m : ℕ} (hk : 1 < k) (hNM : N ≤ M)
    (hm : m ≤ N) (hbound : r k N ≤ N - m) : r k M ≤ M - m := by
  apply r_upper_of_holes hk
  intro S hfree
  let T := (Finset.Icc 1 N).filter fun t => t ∈ S
  have hT : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hfreeT : (T : Set ℕ).IsAPOfLengthFree k := by
    apply (free_iff hk).mpr
    rintro ⟨a, d, hd, hpts⟩
    exact (free_iff hk).mp hfree ⟨a, d, hd, fun i hi => (Finset.mem_filter.mp (hpts i hi)).2⟩
  have hsize := (card_le_r hT hfreeT).trans hbound
  have hsame : Finset.Icc 1 N \ T = Finset.Icc 1 N \ S := by
    ext x
    simp only [T, Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨fun ⟨h, hn⟩ => ⟨h, fun hx => hn ⟨h, hx⟩⟩, fun ⟨h, hn⟩ => ⟨h, fun hx => hn hx.2⟩⟩
  have hmissing : m ≤ (Finset.Icc 1 N \ S).card := by
    rw [← hsame, Finset.card_sdiff_of_subset hT, show (Finset.Icc 1 N).card = N by simp]
    omega
  refine hmissing.trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨hxI, hxS⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hxI
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hr.trans hNM⟩, hxS⟩

theorem eq_first_step_four_three :
    r 3 9 = 5 ∧ r 3 10 = 5 ∧ r 3 11 = 6 := by
  have upperNine : r 3 9 ≤ 5 :=
    r_le_sub_four_from_finite_check (by decide) (by decide) three_9_upper
  have upperTen : r 3 10 ≤ 5 :=
    r_le_sub_five_from_finite_check (by decide) (by decide) three_10_upper
  have upperEleven : r 3 11 ≤ 6 :=
    upper_deficit_persists (m := 5) (by decide) (by decide) (by decide) upperTen
  refine ⟨le_antisymm upperNine ?_, le_antisymm upperTen ?_, le_antisymm upperEleven ?_⟩
  · exact r_lower_from_finite_hits (k := 3) (N := 9) (m := 4) (by decide) (by decide)
      {2, 5, 6, 7} Finset.card_le_four (by decide)
  · exact r_lower_from_finite_hits (k := 3) (N := 10) (m := 5) (by decide) (by decide)
      {1, 3, 6, 7, 8} Finset.card_le_five (by decide)
  · exact r_lower_from_finite_hits (k := 3) (N := 11) (m := 5) (by decide) (by decide)
      {2, 5, 6, 7, 9} Finset.card_le_five (by decide)

theorem eq_first_step_four_four :
    r 4 13 = 9 ∧ r 4 14 = 9 ∧ r 4 15 = 10 := by
  have upperThirteen : r 4 13 ≤ 9 :=
    r_le_sub_four_from_finite_check (by decide) (by decide) four_13_upper
  have upperFourteen : r 4 14 ≤ 9 :=
    r_le_sub_five_from_finite_check (by decide) (by decide) four_14_upper
  have upperFifteen : r 4 15 ≤ 10 :=
    upper_deficit_persists (m := 5) (by decide) (by decide) (by decide) upperFourteen
  refine ⟨le_antisymm upperThirteen ?_, le_antisymm upperFourteen ?_, le_antisymm upperFifteen ?_⟩
  · exact r_lower_from_finite_hits (k := 4) (N := 13) (m := 4) (by decide) (by decide)
      {2, 5, 9, 10} Finset.card_le_four (by decide)
  · exact r_lower_from_finite_hits (k := 4) (N := 14) (m := 5) (by decide) (by decide)
      {1, 3, 6, 10, 11} Finset.card_le_five (by decide)
  · exact r_lower_from_finite_hits (k := 4) (N := 15) (m := 5) (by decide) (by decide)
      {3, 5, 6, 10, 13} Finset.card_le_five (by decide)

theorem eq_for_two {N : ℕ} (hN : 1 ≤ N) : r 2 N = 1 := by
  apply le_antisymm
  · apply r_le (by decide)
    intro S _ hfree
    have noPair (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) : False := by
      apply (free_iff (by decide : 1 < 2)).mp hfree
      refine ⟨a, b - a, by omega, ?_⟩
      intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa using ha
      · rw [show a + 1 * (b - a) = b by omega]
        exact hb
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact (noPair a b ha hb h).elim
    · exact h
    · exact (noPair b a hb ha h).elim
  · have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N := by simp [hN]
    have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 2 := by
      apply (free_iff (by decide : 1 < 2)).mpr
      rintro ⟨a, d, hd, hpts⟩
      have h₀ := hpts 0 (by decide)
      have h₁ := hpts 1 (by decide)
      simp at h₀ h₁
      omega
    simpa using card_le_r hsub hfree

end Erdos142ShortIntervals
