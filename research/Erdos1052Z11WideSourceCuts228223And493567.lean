import Erdos1052Z11At166237Bounds

namespace OMA.Erdos1052Z11WideSourceCuts228223And493567

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private def factorAt (rows : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  (((rows.find? (fun row => row.1 == k)).map Prod.snd).getD 0)

private def factors228223 : List (ℕ × ℕ) := [
  (1, 5),
  (2, 3),
  (4, 17),
  (8, 3),
  (11, 3),
  (16, 5),
  (22, 13),
  (32, 3),
  (44, 3),
  (88, 139),
  (121, 5),
  (128, 3),
  (176, 3),
  (242, 3),
  (256, 5),
  (352, 7),
  (484, 1091),
  (512, 3),
  (704, 3),
  (968, 3),
  (1024, 7),
  (1331, 3),
  (1408, 59),
  (1936, 5),
  (2048, 3),
  (2662, 7),
  (2816, 3),
  (3872, 3),
  (4096, 5),
  (5324, 3),
  (5632, 37),
  (7744, 7),
  (8192, 3),
  (10648, 1409),
  (11264, 3),
  (14641, 5),
  (15488, 3),
  (16384, 31),
  (21296, 3),
  (22528, 7),
  (29282, 3),
  (30976, 5),
  (32768, 3),
  (42592, 967),
  (45056, 3),
  (58564, 7),
  (61952, 3),
  (65536, 5),
  (85184, 3),
  (90112, 13),
  (117128, 3),
  (123904, 97),
  (131072, 3),
  (161051, 3),
  (170368, 7),
  (180224, 3)
]

private def factors493567 : List (ℕ × ℕ) := [
  (1, 7),
  (2, 3),
  (4, 5),
  (8, 3),
  (11, 3),
  (16, 41),
  (22, 7),
  (32, 3),
  (44, 3),
  (64, 5),
  (88, 19),
  (121, 5501),
  (128, 3),
  (176, 3),
  (242, 3),
  (352, 73),
  (484, 5),
  (512, 3),
  (704, 3),
  (968, 3),
  (1024, 5),
  (1331, 3),
  (1408, 7),
  (1936, 5471),
  (2048, 3),
  (2662, 17),
  (2816, 3),
  (3872, 3),
  (4096, 7),
  (5324, 3),
  (5632, 151),
  (7744, 5),
  (8192, 3),
  (10648, 7),
  (11264, 3),
  (14641, 67),
  (15488, 3),
  (16384, 5),
  (21296, 3),
  (22528, 40849),
  (29282, 3),
  (30976, 7),
  (32768, 3)
]

private def cell (c N : ℕ) (rows : List (ℕ × ℕ)) (exceptions : Finset ℕ) (k : ℕ) : Bool :=
  let p := (2 * c) * k - 1
  if k < N ∧ p ∉ exceptions then
    let d := factorAt rows k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def table (c N : ℕ) (rows : List (ℕ × ℕ)) (exceptions : Finset ℕ) : Bool :=
  (List.finRange 18).all (fun a => (List.finRange 6).all (fun b =>
    cell c N rows exceptions (2 ^ (a : ℕ) * 11 ^ (b : ℕ))))

private theorem smooth_source_cases {p c N : ℕ}
    {rows : List (ℕ × ℕ)} {exceptions : Finset ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcop : Nat.Coprime 2 c)
    (hd : c ∣ p + 1) (hNpos : 0 < N) (hNc : N ≤ c) (hN : N ≤ 228223)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q)
    (certificate : table c N rows exceptions = true) :
    p ∈ exceptions ∨ (2 * c) * N - 1 ≤ p := by
  by_cases hlarge : (2 * c) * N - 1 ≤ p
  · exact Or.inr hlarge
  left
  by_contra hExc
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 hcop hd
  have hkPos : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk
  have hkLt : k < N := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (2 * c) h
    rw [← hk] at hh
    have hupper := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlarge)
    have hcPos := hNpos.trans_le hNc
    have htotal : 0 < (2 * c) * N := by positivity
    exact (Nat.not_le_of_gt (Nat.sub_lt htotal (by decide : 0 < 1))) (hh.trans hupper)
  have hK (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqk : q ∣ k) : q = 11 := by
    by_contra hq11
    have hqp : q ∣ p + 1 := hk.symm ▸ hqk.trans (dvd_mul_left k (2 * c))
    have hqc := hmin q hq hq2 (Finset.notMem_singleton.mpr hq11) hqp
    exact (not_le_of_gt hkLt) (hNc.trans (hqc.trans (Nat.le_of_dvd hkPos hqk)))
  obtain ⟨a, b, form⟩ := two_pow_mul_pow_of_odd_primes_eq hkPos.ne' hK
  have ha : a < 18 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hl : (2 : ℕ) ^ a ≤ k := by
      rw [form]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (not_le_of_gt hkLt) (hN.trans ((by decide : 228223 ≤ (2 : ℕ) ^ 18).trans (hpow.trans hl)))
  have hb : b < 6 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    have hl : (11 : ℕ) ^ b ≤ k := by
      rw [form]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    exact (not_le_of_gt hkLt) (hN.trans ((by decide : 228223 ≤ (11 : ℕ) ^ 6).trans (hpow.trans hl)))
  unfold table at certificate
  let ia : Fin 18 := ⟨a, ha⟩
  let ib : Fin 6 := ⟨b, hb⟩
  have hrow := List.all_eq_true.mp certificate ia (by simp)
  have hcell := List.all_eq_true.mp hrow ib (by simp)
  change cell c N rows exceptions (2 ^ a * 11 ^ b) = true at hcell
  rw [← form] at hcell
  have heq : (2 * c) * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  have hc : k < N ∧ p ∉ exceptions := ⟨hkLt, hExc⟩
  have hw : 1 < factorAt rows k ∧ factorAt rows k < p ∧ factorAt rows k ∣ p :=
    of_decide_eq_true (by simpa only [cell, heq, if_pos hc] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 hp

/-- If 228223 is assigned to the source, the stated gap holds. -/
theorem assigned_source228223_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 228223 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 228223 ≤ q) :
    p = 29212543 ∨ 104171475457 ≤ p := by
  have h := smooth_source_cases (N := 228223) (rows := factors228223) (exceptions := {29212543})
    hp hp2 (by decide) hd (by decide) (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

/-- If 493567 is assigned to the source, the stated gap holds. -/
theorem assigned_source493567_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 493567 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 493567 ≤ q) :
    p = 252706303 ∨ 42044011327 ≤ p := by
  have h := smooth_source_cases (N := 42592) (rows := factors493567) (exceptions := {252706303})
    hp hp2 (by decide) hd (by decide) (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

end OMA.Erdos1052Z11WideSourceCuts228223And493567
