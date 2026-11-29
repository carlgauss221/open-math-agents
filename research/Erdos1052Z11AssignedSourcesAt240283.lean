import Erdos1052Z11At166237Bounds

namespace OMA.Erdos1052Z11AssignedSourcesAt240283

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

private def limit (s : ℕ) : ℕ := if s = 58321 then 256 else if s = 228223 then 64 else 22

private def witnesses58321 : List (ℕ × ℕ) := [
  (1, 7),
  (2, 3),
  (8, 3),
  (11, 3),
  (16, 11),
  (22, 7),
  (32, 3),
  (44, 3),
  (64, 7),
  (88, 5),
  (121, 163),
  (128, 3),
  (176, 3),
  (242, 3)
]

private def witnesses228223 : List (ℕ × ℕ) := [
  (1, 5),
  (2, 3),
  (4, 17),
  (8, 3),
  (11, 3),
  (16, 5),
  (22, 13),
  (32, 3),
  (44, 3)
]

private def witnesses240283 : List (ℕ × ℕ) := [
  (1, 5),
  (2, 3),
  (4, 7),
  (8, 3),
  (11, 3),
  (16, 5)
]

private def witness (s k : ℕ) : ℕ :=
  let rows := if s = 58321 then witnesses58321 else if s = 228223 then witnesses228223 else witnesses240283
  (((rows.find? (fun r => r.1 == k)).map Prod.snd).getD 0)

private def checkedCase (s k : ℕ) : Bool :=
  if k < limit s ∧ ¬ (s = 58321 ∧ k = 4) then
    let p := 2 * s * k - 1
    let d := witness s k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def table (s : ℕ) : Bool :=
  (List.range 8).all (fun a => (List.range 3).all (fun b => checkedCase s (2 ^ a * 11 ^ b)))

private theorem source_gap {p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : s = 58321 ∨ s = 228223 ∨ s = 240283) (hd : s ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → s ≤ q) :
    (s = 58321 ∧ p = 466567) ∨ 2 * s * limit s - 1 ≤ p := by
  by_cases hlarge : 2 * s * limit s - 1 ≤ p
  · exact Or.inr hlarge
  have cop : Nat.Coprime 2 s := by rcases hs with rfl | rfl | rfl <;> decide
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 cop hd
  have hk0 : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk
  have hkl : k < limit s := by
    by_contra! h
    have hl := Nat.mul_le_mul_left (2 * s) h
    rw [← hk] at hl
    have hu := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlarge)
    have pos : 0 < 2 * s * limit s := by rcases hs with rfl | rfl | rfl <;> decide
    exact (Nat.not_le_of_gt (Nat.sub_lt pos (by decide : 0 < 1))) (hl.trans hu)
  by_cases hex : s = 58321 ∧ k = 4
  · obtain ⟨rfl, rfl⟩ := hex
    exact Or.inl ⟨rfl, Nat.succ.inj hk⟩
  exfalso
  have hmax : k < 256 :=
    lt_of_lt_of_le hkl (by rcases hs with rfl | rfl | rfl <;> decide)
  have hbelow : 256 ≤ s := by rcases hs with rfl | rfl | rfl <;> decide
  have support (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrk : r ∣ k) : r = 11 := by
    by_contra hr11
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.trans (dvd_mul_left k (2 * s))
    exact (Nat.not_le_of_gt hmax) (hbelow.trans ((hmin r hr hr2 hr11 hrd).trans (Nat.le_of_dvd hk0 hrk)))
  obtain ⟨a, b, form⟩ := two_pow_mul_pow_of_odd_primes_eq hk0.ne' support
  have ha : a < 8 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hg : (2 : ℕ) ^ a ≤ 2 ^ a * 11 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
    exact (Nat.not_le_of_gt hmax) (hpow.trans (form.symm ▸ hg))
  have hb : b < 3 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    have hg : (11 : ℕ) ^ b ≤ 2 ^ a * 11 ^ b := Nat.le_mul_of_pos_left _ (by positivity)
    have hc : 256 ≤ (11 : ℕ) ^ 3 := by decide
    exact (Nat.not_le_of_gt hmax) (hc.trans (hpow.trans (form.symm ▸ hg)))
  have checked : table s = true := by rcases hs with rfl | rfl | rfl <;> decide +kernel
  unfold table at checked
  have row := List.all_eq_true.mp checked a (List.mem_range.mpr ha)
  have cell := List.all_eq_true.mp row b (List.mem_range.mpr hb)
  rw [← form] at cell
  have cond : k < limit s ∧ ¬ (s = 58321 ∧ k = 4) := ⟨hkl, hex⟩
  have hw : 1 < witness s k ∧ witness s k < 2 * s * k - 1 ∧ witness s k ∣ 2 * s * k - 1 :=
    of_decide_eq_true (by simpa only [checkedCase, if_pos cond] using cell)
  have hpeq : 2 * s * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 (hpeq.symm ▸ hp)

/-- The small assigned sources of 58321 satisfy this gap. -/
theorem assigned_source_58321 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 58321 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 58321 ≤ q) :
    p = 466567 ∨ 29860351 ≤ p := by
  rcases source_gap hp hp2 (Or.inl rfl) hd hmin with ⟨h, hpeq⟩ | hb
  · exact Or.inl hpeq
  · exact Or.inr hb

/-- The small assigned sources of 228223 satisfy this gap. -/
theorem assigned_source_228223 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 228223 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 228223 ≤ q) :
    29212543 ≤ p := by
  rcases source_gap hp hp2 (Or.inr (Or.inl rfl)) hd hmin with ⟨h, hpeq⟩ | hb
  · exact ((by decide : (228223 : ℕ) ≠ 58321) h).elim
  · exact hb

/-- The small assigned sources of 240283 satisfy this gap. -/
theorem assigned_source_240283 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 240283 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 240283 ≤ q) :
    10572451 ≤ p := by
  rcases source_gap hp hp2 (Or.inr (Or.inr rfl)) hd hmin with ⟨h, hpeq⟩ | hb
  · exact ((by decide : (240283 : ℕ) ≠ 58321) h).elim
  · exact hb

end OMA.Erdos1052Z11AssignedSourcesAt240283
