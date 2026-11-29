import Erdos1052Z11SecondWith30271
import Erdos1052Z11At166237Bounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThirdWith30271

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.Erdos1052Z11SecondWith30271
  (extendedCore candidates successor_support_of_smaller_divisors)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private shape_of_supported_successor candidate_of_shape from Erdos1052Z11SecondWith30271

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def witness : ℕ → ℕ → ℕ
  | 117127, 1 => 433
  | 117127, 2 => 3
  | 117127, 3 => 83
  | 117127, 4 => 5
  | 117127, 5 => 3
  | 117127, 6 => 7
  | 131071, 1 => 11
  | 131071, 2 => 3
  | 131071, 3 => 5
  | 131071, 4 => 13
  | 131071, 5 => 3
  | 228223, 1 => 5
  | 228223, 2 => 3
  | _, _ => 0

private def row (t k : ℕ) : Bool :=
  let p := 2 * t * k - 1
  if 0 < k ∧ p < 1500000 ∧ ¬ 3 ∣ p + 1 then
    let d := witness t k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

/-- The three small second-minimum candidates cannot occur in the
successor of an odd prime below 1500000 when 3 does not divide that successor. -/
theorem no_small_source {t p : ℕ} (ht : t = 117127 ∨ t = 131071 ∨ t = 228223)
    (hp : p.Prime) (hp2 : p ≠ 2) (hthree : ¬ 3 ∣ p + 1)
    (hbound : p < 1500000) : ¬ t ∣ p + 1 := by
  intro hd
  have hc : Nat.Coprime 2 t := by rcases ht with rfl | rfl | rfl <;> decide
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 hc hd
  have hk0 : 0 < k := by
    by_contra! h
    have hz : k = 0 := Nat.eq_zero_of_le_zero h
    simp [hz] at hk
  have hkl : k < 7 := by
    rcases ht with rfl | rfl | rfl <;> omega
  have hcert : (List.range 7).all (row t) = true := by
    rcases ht with rfl | rfl | rfl <;> decide +kernel
  have hrow := List.all_eq_true.mp hcert k (List.mem_range.mpr hkl)
  have heq : 2 * t * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  have hcond : 0 < k ∧ p < 1500000 ∧ ¬ 3 ∣ p + 1 := ⟨hk0, hbound, hthree⟩
  have hw : 1 < witness t k ∧ witness t k < p ∧ witness t k ∣ p :=
    of_decide_eq_true (by simpa only [row, heq, if_pos hcond] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 hp

/-- The core enlarged by 30271 and by a proposed second additional prime. -/
def thirdCore (t : ℕ) : Finset ℕ := insert t extendedCore

/-- The known abundance cutoff after including the indicated prime. -/
def thirdLower (t : ℕ) : ℕ :=
  if t = 117127 then 472864 else if t = 131071 then 330791 else 159469

def thirdCandidates : Finset ℕ :=
  {493567, 524287, 676147, 933151, 979423, 1283083, 1331923}

/-- If one of 117127, 131071 or 228223 is present along with 30271,
then a least prime outside this enlarged core below 1500000 is in the list.
The abundance cutoff is supplied separately. -/
theorem least_additional_cases {m e t p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (hno240283 : 240283 ∉ P)
    (ht : t = 117127 ∨ t = 131071 ∨ t = 228223)
    (hp : p ∈ P) (hout : p ∉ thirdCore t)
    (hMin : ∀ q ∈ P, q ∉ thirdCore t → p ≤ q)
    (hLo : thirdLower t ≤ p) (hHi : p < 1500000) :
    p ∈ thirdCandidates := by
  have hout' : p ∉ extendedCore := fun h => hout (Finset.mem_insert_of_mem h)
  obtain ⟨_, _, _, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have hthree : ¬ 3 ∣ p + 1 :=
    fun hd => hout' (h3 p hp hd ▸ (by decide : 5 ∈ extendedCore))
  have hnotT := no_small_source ht (hP p hp).1 (hP p hp).2 hthree hHi
  have hsmaller (q : ℕ) (hq : q ∈ P) (hlt : q < p) (hd : q ∣ p + 1) : q ∈ extendedCore := by
    by_contra hOut
    have hneT : q ≠ t := fun h => hnotT (h ▸ hd)
    have hOut' : q ∉ thirdCore t := by simp [thirdCore, hneT, hOut]
    exact (not_lt_of_ge (hMin q hq hOut')) hlt
  obtain ⟨hs, hsq⟩ := successor_support_of_smaller_divisors hP E hm he hC h30271 hp hout' hsmaller
  obtain ⟨a, ha, b, hb, c, hc, hf⟩ :=
    shape_of_supported_successor (hP 30271 h30271).1 hHi hs hsq
  have hlo : 93875 ≤ p := by
    have hl : 93875 ≤ thirdLower t := by rcases ht with rfl | rfl | rfl <;> decide
    exact hl.trans hLo
  have hpCase : p ∈ candidates :=
    candidate_of_shape (hP p hp).1 hlo hHi (fun eq => hno240283 (eq ▸ hp)) ha hb hc hf
  simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hpCase
  rcases hpCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases ht with rfl | rfl | rfl <;> norm_num [thirdLower] at hLo
  · rcases ht with rfl | rfl | rfl <;> norm_num [thirdLower] at hLo
  · rcases ht with rfl | rfl | rfl
    · norm_num [thirdLower] at hLo
    · norm_num [thirdLower] at hLo
    · exact (hout (by decide : 228223 ∈ thirdCore 228223)).elim
  all_goals decide

/-- A witness below 1500000 yields a classified least prime. -/
theorem exists_least_additional_cases {m e t : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (hno240283 : 240283 ∉ P)
    (ht : t = 117127 ∨ t = 131071 ∨ t = 228223)
    (hLo : ∀ q ∈ P, q ∉ thirdCore t → thirdLower t ≤ q)
    (hex : ∃ q ∈ P, q ∉ thirdCore t ∧ q < 1500000) :
    ∃ p ∈ P, p ∉ thirdCore t ∧ p ∈ thirdCandidates ∧ p < 1500000 ∧
      ∀ q ∈ P, q ∉ thirdCore t → p ≤ q := by
  obtain ⟨q, hq, hqout, hqbound⟩ := hex
  let R := P.filter (fun p => p ∉ thirdCore t)
  have hR : R.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hqout⟩⟩
  let p := R.min' hR
  obtain ⟨hp, hpout⟩ := Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hmin (r : ℕ) (hr : r ∈ P) (hrout : r ∉ thirdCore t) : p ≤ r :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr, hrout⟩)
  have hhi := (hmin q hq hqout).trans_lt hqbound
  exact ⟨p, hp, hpout, least_additional_cases hP E hm he hC h30271 hno240283 ht
    hp hpout hmin (hLo p hp hpout) hhi, hhi, hmin⟩

end OMA.Erdos1052Z11ThirdWith30271
