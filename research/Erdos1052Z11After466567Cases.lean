import Erdos1052Z11ExtraAfter466567
import Erdos1052Z11FirstAfter234211
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11After466567Cases

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11CutoffWith58321And862117 (additional_prime_below_234253_of_balance)
open OMA.Erdos1052Z11Source5503At862117 (source5503_cases_of_balance)
open OMA.Erdos1052Z11UniqueSource16381 (source_ge720763)

set_option maxRecDepth 32768
set_option maxHeartbeats 700000

open OMA.Erdos1052Z11FirstAfter234211 (core)
open private sixty_one_dvd_seed shape_of_supported_successor candidate_of_shape from Erdos1052Z11FirstAfter234211

private theorem candidates_without_466567 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (hn131071 : 131071 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core)
    (hmin : ∀ q ∈ P, q ∉ core → q ≠ 466567 → p ≤ q) (hhi : p < 676147) :
    p = 466567 ∨ p = 468421 ∨ p = 524287 := by
  have hlo : 234253 ≤ p := by
    by_contra! hsmall
    have hsub : OMA.Erdos1052Z11CutoffWith58321And862117.core ⊆ core := by decide
    have hPrev : OMA.Erdos1052Z11CutoffWith58321And862117.core ⊆ P := hsub.trans hC
    rcases additional_prime_below_234253_of_balance hP E hm he hPrev p hp
        (fun h => hout (hsub h)) hsmall with rfl | rfl | rfl
    · exact hout (by decide)
    · exact hn131071 hp
    · exact hout (by decide)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm
  have hs : (p + 1).primeFactors ⊆ ({2, 11, 127, 58321, 234211} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hq2 : q = 2
    · subst q; decide
    by_cases hq11 : q = 11
    · subst q; decide
    have hqIn := F1 q hqP hq2 (Finset.notMem_singleton.mpr hq11) p hp hqd
    have sm := two_mul_le hqP hq2 (hP p hp).1 (hP p hp).2 hqd
    have hq2le := hqP.two_le
    have hqLt : q < p := by omega
    have hqC : q ∈ core := by
      by_contra hnq
      by_cases hq466 : q = 466567
      · subst q
        omega
      · exact (not_le_of_gt hqLt) (hmin q hqIn hnq hq466)
    have uniq (c r : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
        (hr : r ∈ core) (hdp : c ∣ p + 1) (hdr : c ∣ r + 1) : False :=
      hout ((F3 c hc hc2 (Finset.notMem_singleton.mpr hc11) p hp r (hC hr) hdp hdr) ▸ hr)
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
    rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hout ((h3 p hp hqd) ▸ (by decide : 5 ∈ core))).elim
    · exact (h5 p hp hqd).elim
    · exact (uniq 7 223 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
    · exact (uniq 31 61 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
    · exact (uniq 43 5503 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
    · exact (F8 61 hqP (by decide) (by decide) (sixty_one_dvd_seed he) p hp hqd).elim
    · decide
    · exact (uniq 223 862117 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
    · exact (uniq 241 58321 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
    · exact (uniq 967 1933 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
    · exact (uniq 1933 862117 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
    · exact (uniq 5323 234211 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
    · rcases source5503_cases_of_balance hP hm he (hC (by decide)) (hC (by decide))
        (hC (by decide)) E hp hqd with heq | hfar <;> omega
    · exact (uniq 8191 16381 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
    · have hfar := source_ge720763 hP hm he E (hC (by decide)) hp hqd
      omega
    · decide
    · omega
    · obtain ⟨r, hr, _⟩ :=
        OMA.Erdos1052Z11Source117127With862117.source_cases_of_balance hP hm he E
          (hC (by decide)) (hC (by decide)) (hC (by decide))
          (hC (by decide)) (hC (by decide)) (hC (by decide))
      have heq := F3 117127 hqP (by decide) (by decide) p hp r hr.1 hqd hr.2.1
      rcases hr.2.2 with hr' | hr' <;> omega
    · decide
  obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor hhi hs (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact F6 _ (hP _ (hC (by decide))).1 (by decide) (by decide) p hp)
  exact candidate_of_shape (hP p hp).1 hlo hhi ha hb hc hshape

/-- With 466567 in the 131071-absent branch, another simple prime below
676147 is required, and the next least one is 468421 or 524287. -/
theorem additional_divisors_of_balance {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14)
    (he4 : e % 4 = 2) (h13 : 13 ∉ P) (hno131 : 131071 ∉ P)
    (hC : OMA.Erdos1052Z11ExtraAfter466567.core ⊆ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    468421 ∈ P ∨ 524287 ∈ P := by
  let C := OMA.Erdos1052Z11ExtraAfter466567.core
  have hEq : C = insert 466567 core := by decide +kernel
  have hCore : core ⊆ P := by
    intro q hq
    apply hC
    change q ∈ C
    rw [hEq]
    exact Finset.mem_insert_of_mem hq
  obtain ⟨q, hq, hqout, hqlt⟩ :=
    OMA.Erdos1052Z11ExtraAfter466567.exists_additional_below_of_balance
      hP hm he hm4 hm28 he4 h13 hno131 hC E
  let R := P.filter (fun p => p ∉ C)
  have hr : R.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hqout⟩⟩
  let p := R.min' hr
  obtain ⟨hp, hpout⟩ := Finset.mem_filter.mp (Finset.min'_mem R hr)
  have hmin (q : ℕ) (hq : q ∈ P) (hn : q ∉ C) : p ≤ q :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hq, hn⟩)
  have hc := candidates_without_466567 hP E hm4 he4 hCore hno131 hp
    (fun h => hpout (hEq.symm ▸ Finset.mem_insert_of_mem h))
    (fun q hq hqo hq466 => hmin q hq (by rw [hEq, Finset.mem_insert]; exact fun h => h.elim hq466 hqo))
    (lt_of_le_of_lt (hmin q hq hqout) hqlt)
  rcases hc with hc | hc | hc
  · exact (hpout (hc.symm ▸ (by decide : 466567 ∈ C))).elim
  · exact Or.inl (hc ▸ hp)
  · exact Or.inr (hc ▸ hp)

end OMA.Erdos1052Z11After466567Cases
