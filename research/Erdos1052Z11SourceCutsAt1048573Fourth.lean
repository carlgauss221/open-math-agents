import Erdos1052Z11FourthAt228223Second
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourceCutsAt1048573Fourth

open scoped BigOperators
open OMA.Erdos1052Z11FourthAt228223Second (coreWith524287)
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private factorization_le_of_lt_power from Erdos1052Z11Branch223Support

set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

/-- The simple primes in the core when 1048573 is fourth. -/
def coreAfter1048573 : Finset ℕ := insert 1048573 coreWith524287

private def envelope (c : ℕ) : ℕ := 2 ^ 13 * 11 ^ 3 * 1933 * (if c = 127 then 241 else 1)
private def lower (c : ℕ) : ℕ := if c = 127 then 4129 else 2176
private def limit (c : ℕ) : ℕ := if c = 127 then 10648 else 6225
private def cutoff (c : ℕ) : ℕ := if c = 127 then 2704591 else 3000000

private def witness : ℕ → ℕ → ℕ
  | 127, 5302 => 347
  | 127, 5324 => 3
  | 127, 5632 => 7
  | 127, 7712 => 3
  | 127, 7732 => 7
  | 127, 7744 => 5
  | 127, 8192 => 3
  | 127, 10604 => 3
  | 241, 2816 => 3
  | 241, 3866 => 3
  | 241, 3872 => 3
  | 241, 4096 => 13
  | 241, 5324 => 3
  | 241, 5632 => 1031
  | _, _ => 0

private def cell (c k : ℕ) : Bool :=
  if lower c ≤ k ∧ k ∣ envelope c ∧ ¬ (c = 241 ∧ k = 2662) then
    let p := 2 * c * k - 1
    let d := witness c k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked (c : ℕ) (hc : c = 127 ∨ c = 241) :
    (List.range (limit c)).all (cell c) = true := by
  rcases hc with rfl | rfl <;> decide +kernel

private theorem cofactor_dvd_envelope {c k : ℕ}
    (hc : c = 127 ∨ c = 241) (hk : 0 < k) (hbound : k < 10648)
    (hsupport : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ k →
      q ∣ envelope c ∧ ¬ q * q ∣ k) : k ∣ envelope c := by
  have hD : envelope c ≠ 0 := by rcases hc with rfl | rfl <;> decide +kernel
  have h2 : 2 ^ 13 ∣ envelope c := by rcases hc with rfl | rfl <;> decide +kernel
  have h11 : 11 ^ 3 ∣ envelope c := by rcases hc with rfl | rfl <;> decide +kernel
  apply (Nat.factorization_le_iff_dvd hk.ne' hD).mp
  intro q
  by_cases hz : k.factorization q = 0
  · simp [hz]
  have hq : q.Prime := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_prime k hn)
  have hd : q ∣ k := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_dvd hn)
  by_cases hq2 : q = 2
  · subst q
    exact (factorization_le_of_lt_power hk Nat.prime_two (by omega)).trans
      ((Nat.prime_two.pow_dvd_iff_le_factorization hD).mp h2)
  by_cases hq11 : q = 11
  · subst q
    have hPrime11 : Nat.Prime 11 := by decide
    exact (factorization_le_of_lt_power hk hPrime11 (by omega)).trans
      ((hPrime11.pow_dvd_iff_le_factorization hD).mp h11)
  obtain ⟨hDq, hSq⟩ := hsupport q hq hq2 hq11 hd
  have hOne : k.factorization q ≤ 1 := by
    by_contra! hBad
    exact hSq (by simpa only [pow_two] using
      ((hq.pow_dvd_iff_le_factorization hk.ne').mpr (show 2 ≤ k.factorization q by omega)))
  exact hOne.trans ((hq.dvd_iff_one_le_factorization hD).mp hDq)

private theorem source_gap {m e c p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreAfter1048573 ⊆ P)
    (hCut : ∀ p ∈ P, p ∉ coreAfter1048573 → 1048574 ≤ p)
    (hc : c = 127 ∨ c = 241) (hp : p ∈ P) (hd : c ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) :
    (c = 241 ∧ p = 1283083) ∨ cutoff c ≤ p := by
  by_cases hlarge : cutoff c ≤ p
  · exact Or.inr hlarge
  have hlt := Nat.lt_of_not_ge hlarge
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hNoCore : ∀ q ∈ coreAfter1048573, ¬ c ∣ q + 1 := by
    rcases hc with rfl | rfl <;> decide +kernel
  have hOut : p ∉ coreAfter1048573 := fun hm => hNoCore p hm hd
  have hpLo := hCut p hp hOut
  have hCop : Nat.Coprime 2 c := by rcases hc with rfl | rfl <;> decide
  obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2 hCop hd
  have hkPos : 0 < k := by
    by_contra! h
    have hkZero : k = 0 := by omega
    simp [hkZero] at hk
  have hkLo : lower c ≤ k := by
    rcases hc with rfl | rfl <;> norm_num [lower] at hk ⊢ <;> omega
  have hkLt : k < limit c := by
    rcases hc with rfl | rfl <;> norm_num [limit, cutoff] at hk hlt ⊢ <;> omega
  have hcLim : limit c ≤ 10648 := by rcases hc with rfl | rfl <;> decide
  have hcLo : 127 ≤ c := by rcases hc with rfl | rfl <;> decide
  have hkBound := hkLt.trans_le hcLim
  have hkD : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
  by_cases hExc : c = 241 ∧ k = 2662
  · refine Or.inl ⟨hExc.1, ?_⟩
    rw [hExc.1, hExc.2] at hk
    omega
  have hD : k ∣ envelope c := by
    refine cofactor_dvd_envelope hc hkPos hkBound ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqLo := hcLo.trans (hmin q hq hq2 (by simpa using hq11) hqd)
    have hqSize := Nat.le_of_dvd hkPos hqk
    have hqC : q ∈ coreAfter1048573 := by
      by_contra hqOut
      have hqCut := hCut q hqP hqOut
      omega
    have hCases : q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 ∨ q = 1783 ∨ q = 1933 := by
      simp only [coreAfter1048573, coreWith524287, core, OMA.Erdos1052Z11Without240283.core,
        Finset.mem_insert, Finset.mem_singleton] at hqC
      omega
    have excludes (r : ℕ) (hr : r ∈ coreAfter1048573) (hrd : q ∣ r + 1) : False :=
      hOut (F3 q hq hq2 (by simpa using hq11) p hp r (hC hr) hqd hrd ▸ hr)
    refine ⟨?_, fun hs => F6 q hq hq2 (by simpa using hq11) p hp (hs.trans hkD)⟩
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hc with rfl | rfl
      · obtain ⟨j, hj⟩ := hqk
        exact (F6 127 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
      · exact ((by decide : ¬ 241 ≤ 127)
          (hmin 127 (by decide) (by decide) (by decide) hqd)).elim
    · exact (excludes 1783 (by decide) (by decide)).elim
    · rcases hc with rfl | rfl
      · decide +kernel
      · obtain ⟨j, hj⟩ := hqk
        exact (F6 241 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
    · exact (excludes 1933 (by decide) (by decide)).elim
    · exact (excludes 228223 (by decide) (by decide)).elim
    · rcases hc with rfl | rfl <;> decide +kernel
  have hrow := List.all_eq_true.mp (checked c hc) k (List.mem_range.mpr hkLt)
  have heq : 2 * c * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  have hCond : lower c ≤ k ∧ k ∣ envelope c ∧ ¬ (c = 241 ∧ k = 2662) :=
    ⟨hkLo, hD, hExc⟩
  have hfac : 1 < witness c k ∧ witness c k < p ∧ witness c k ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hCond, heq] using hrow)
  exact (Nat.not_prime_of_dvd_of_lt hfac.2.2 hfac.1 hfac.2.1 (hP p hp).1).elim

/-- An assigned source of 127 in this branch is at least 2704591. -/
theorem assigned_source127_ge {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreAfter1048573 ⊆ P)
    (hCut : ∀ p ∈ P, p ∉ coreAfter1048573 → 1048574 ≤ p)
    {p : ℕ} (hp : p ∈ P) (hd : 127 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 127 ≤ q) :
    2704591 ≤ p := by
  rcases source_gap hP E hC hCut (Or.inl rfl) hp hd hmin with ⟨h, _⟩ | hlo
  · exact ((by decide : (127 : ℕ) ≠ 241) h).elim
  · exact hlo

/-- The only assigned source of 241 below 3000000 is 1283083. -/
theorem source241_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreAfter1048573 ⊆ P)
    (hCut : ∀ p ∈ P, p ∉ coreAfter1048573 → 1048574 ≤ p)
    {p : ℕ} (hp : p ∈ P) (hd : 241 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 241 ≤ q) :
    p = 1283083 ∨ 3000000 ≤ p := by
  rcases source_gap hP E hC hCut (Or.inr rfl) hp hd hmin with ⟨_, heq⟩ | hlo
  · exact Or.inl heq
  · exact Or.inr hlo

/-- If 1283083 is absent, an assigned source of 241 is at least 3000000. -/
theorem assigned_source241_ge {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : coreAfter1048573 ⊆ P)
    (hCut : ∀ p ∈ P, p ∉ coreAfter1048573 → 1048574 ≤ p) (hNo1283083 : 1283083 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hd : 241 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 241 ≤ q) :
    3000000 ≤ p :=
  (source241_cases hP E hC hCut hp hd hmin).resolve_left (fun h => hNo1283083 (h ▸ hp))

end OMA.Erdos1052Z11SourceCutsAt1048573Fourth
