import Erdos1052Z11FirstAfter234211
import Erdos1052Z11Source131071
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AllSmallThreePresent

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11CutoffWith58321And862117 (additional_prime_below_234253_of_balance)
open OMA.Erdos1052Z11Source5503At862117 (source5503_cases_of_balance)
open OMA.Erdos1052Z11UniqueSource16381 (source_ge720763)
open OMA.Erdos1052Z11Source131071 (source131071_cases_of_balance)
open private sixty_one_dvd_seed shape_of_supported_successor candidate_of_shape
  from Erdos1052Z11FirstAfter234211

set_option maxRecDepth 32768
set_option maxHeartbeats 700000

def core : Finset ℕ :=
  {3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1933, 5323, 5503, 8191, 16381,
    58321, 862117, 117127, 131071, 234211}

private theorem core_successor_support {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    {p q : ℕ} (hp : p ∈ P) (hout : p ∉ core) (hhi : p < 1724233)
    (hno5503 : ¬ 5503 ∣ p + 1) (hqP : q.Prime) (hqC : q ∈ core) (hqd : q ∣ p + 1) :
    q ∈ ({127, 16381, 58321, 234211} : Finset ℕ) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm
  have uniq (c r : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hr : r ∈ core) (hdp : c ∣ p + 1) (hdr : c ∣ r + 1) : False :=
    hout ((F3 c hc hc2 (Finset.notMem_singleton.mpr hc11) p hp r (hC hr) hdp hdr) ▸ hr)
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
  rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact (hno5503 hqd).elim
  · exact (uniq 8191 16381 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
  · decide
  · decide
  · have hsize := two_mul_le hqP (by decide) (hP p hp).1 (hP p hp).2 hqd
    omega
  · obtain ⟨r, hr, _⟩ :=
      OMA.Erdos1052Z11Source117127With862117.source_cases_of_balance hP hm he E
        (hC (by decide)) (hC (by decide)) (hC (by decide))
        (hC (by decide)) (hC (by decide)) (hC (by decide))
    have heq := F3 117127 hqP (by decide) (by decide) p hp r hr.1 hqd hr.2.1
    rcases hr.2.2 with hr' | hr' <;> omega
  · rcases source131071_cases_of_balance hP hm he E
      (hC (by decide)) (hC (by decide)) (hC (by decide))
      (hC (by decide)) (hC (by decide)) hp hqd with heq | ⟨heq, _, _⟩ | heq | hfar <;> omega
  · decide

/-- Every simple prime outside the complete core below 676147
has one of the three certified forms. -/
theorem additional_below_676147_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core)
    (hhi : p < 676147) :
    p = 466567 ∨ p = 468421 ∨ p = 524287 := by
  revert hp hout hhi
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hout hhi
    have hlo : 234253 ≤ p := by
      by_contra! hsmall
      have hsub : OMA.Erdos1052Z11CutoffWith58321And862117.core ⊆ core := by decide
      have hPrev : OMA.Erdos1052Z11CutoffWith58321And862117.core ⊆ P := hsub.trans hC
      rcases additional_prime_below_234253_of_balance hP E hm he hPrev p hp
          (fun h => hout (hsub h)) hsmall with rfl | rfl | rfl
      · exact hout (by decide)
      · exact hout (by decide)
      · exact hout (by decide)
    have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
      fun c hc hd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
    obtain ⟨F1, _, _, _, _, F6, _, _⟩ := facts hP hK E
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
        rcases ih q hqLt hqIn hnq (hqLt.trans hhi) with rfl | rfl | rfl <;> omega
      have hno5503 : ¬ 5503 ∣ p + 1 := by
        intro h
        rcases source5503_cases_of_balance hP hm he (hC (by decide)) (hC (by decide))
            (hC (by decide)) E hp h with heq | hfar <;> omega
      have hq' := core_successor_support hP E hm he hC hp hout (by omega) hno5503 hqP hqC hqd
      have hq16381 : q ≠ 16381 := by
        rintro rfl
        have hfar := source_ge720763 hP hm he E (hC (by decide)) hp hqd
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq' ⊢
      omega
    obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor hhi hs (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;>
        exact F6 _ (hP _ (hC (by decide))).1 (by decide) (by decide) p hp)
    exact candidate_of_shape (hP p hp).1 hlo hhi ha hb hc hshape

end OMA.Erdos1052Z11AllSmallThreePresent
