import Erdos1052H2Z229

namespace OMA.Erdos1052Z11SourcesAfterSeven

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private def rejectedFactors : List ℕ := [3, 5, 7, 13, 19, 23, 29, 37, 47, 61]

-- Each row contains a proper divisor of the candidate or an obstructing
-- prime factor of its multiplier.
private def rows43 : List (ℕ × ℕ) :=
  [(5, 0), (3, 0), (0, 3), (7, 0), (3, 0), (5, 0), (0, 7), (3, 0), (0, 3),
   (0, 5), (3, 0), (0, 3), (0, 13), (3, 0), (0, 3), (5, 0), (3, 0), (7, 0),
   (23, 0), (3, 0), (5, 0), (31, 0), (3, 0), (0, 3), (7, 0), (3, 0), (11, 0),
   (29, 0), (3, 0), (0, 3), (5, 0), (3, 0), (0, 3), (37, 0), (3, 0), (5, 0),
   (0, 37), (3, 0), (7, 0), (19, 0), (3, 0), (23, 0), (0, 43), (3, 0), (53, 0),
   (5, 0), (3, 0), (0, 3), (11, 0), (3, 0), (5, 0), (17, 0), (3, 0), (0, 3),
   (0, 5), (3, 0), (13, 0), (0, 29), (3, 0), (7, 0), (5, 0), (3, 0), (0, 3)]

private def rows241 : List (ℕ × ℕ) :=
  [(13, 0), (3, 0), (5, 0), (41, 0), (3, 0), (7, 0), (0, 7), (3, 0), (0, 3),
   (61, 0), (3, 0), (0, 3), (5, 0), (3, 0), (0, 3), (11, 0), (3, 0), (5, 0),
   (0, 19), (3, 0), (29, 0), (23, 0), (3, 0), (43, 0), (0, 5), (3, 0), (7, 0),
   (5, 0), (3, 0), (19, 0), (67, 0), (3, 0), (5, 0), (7, 0), (3, 0), (0, 3),
   (17, 0), (3, 0), (0, 3), (13, 0), (3, 0), (31, 0), (5, 0), (3, 0), (23, 0),
   (0, 23), (3, 0), (5, 0), (11, 0), (3, 0), (47, 0), (71, 0), (3, 0), (17, 0),
   (7, 0), (3, 0), (83, 0), (5, 0), (3, 0), (11, 0), (0, 61), (3, 0), (5, 0),
   (109, 0), (3, 0), (13, 0), (43, 0), (3, 0), (7, 0), (0, 5), (3, 0), (0, 3),
   (5, 0), (3, 0), (37, 0), (7, 0), (3, 0), (5, 0), (13, 0), (3, 0), (0, 3),
   (11, 0), (3, 0), (0, 3), (53, 0), (3, 0), (19, 0), (5, 0), (3, 0), (7, 0),
   (23, 0), (3, 0), (5, 0), (0, 47), (3, 0), (0, 3), (7, 0), (3, 0), (0, 3),
   (157, 0), (3, 0), (211, 0), (5, 0), (3, 0), (13, 0), (19, 0), (3, 0), (5, 0),
   (107, 0), (3, 0), (7, 0), (37, 0), (3, 0), (23, 0), (11, 0), (3, 0), (0, 3),
   (5, 0), (3, 0), (0, 3)]

private def rowGood (q : ℕ) (rows : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  let k := 2 * (i + 1)
  let p := q * k - 1
  let w := rows[i]!
  decide ((1 < w.1 ∧ w.1 < p ∧ w.1 ∣ p) ∨
    ((w.2 = q ∨ w.2 ∈ rejectedFactors) ∧ w.2 ∣ k))

set_option maxHeartbeats 1500000 in
private theorem check43 : (List.range 63).all (rowGood 43 rows43) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private theorem check241 : (List.range 120).all (rowGood 241 rows241) = true := by decide +kernel

private theorem checked_row {q k : ℕ} (hq : q = 43 ∨ q = 241)
    (hk : 0 < k) (hEven : 2 ∣ k) (hSmall : k < (if q = 43 then 128 else 242))
    (hPrime : (q * k - 1).Prime) :
    ∃ r, (r = q ∨ r ∈ rejectedFactors) ∧ r ∣ k := by
  let i := k / 2 - 1
  have hki : 2 * (i + 1) = k := by dsimp [i]; omega
  have prove (rows : List (ℕ × ℕ)) (h : rowGood q rows i = true) :
      ∃ r, (r = q ∨ r ∈ rejectedFactors) ∧ r ∣ k := by
    have hRow := of_decide_eq_true h
    change ((1 < rows[i]!.1 ∧ rows[i]!.1 < q * (2 * (i + 1)) - 1 ∧
        rows[i]!.1 ∣ q * (2 * (i + 1)) - 1) ∨
      ((rows[i]!.2 = q ∨ rows[i]!.2 ∈ rejectedFactors) ∧ rows[i]!.2 ∣ 2 * (i + 1))) at hRow
    rw [hki] at hRow
    rcases hRow with hComp | hFactor
    · exact (Nat.not_prime_of_dvd_of_lt hComp.2.2 hComp.1 hComp.2.1 hPrime).elim
    · exact ⟨_, hFactor⟩
  rcases hq with rfl | rfl
  · have hi : i < 63 := by change k < 128 at hSmall; omega
    exact prove rows43 (List.all_eq_true.mp check43 i (List.mem_range.mpr hi))
  · have hi : i < 120 := by change k < 242 at hSmall; omega
    exact prove rows241 (List.all_eq_true.mp check241 i (List.mem_range.mpr hi))

private theorem repeated_supplies_61 {e : ℕ} (he : e % 4 = 2) : 61 ∣ 1 + 11 ^ e := by
  let j := 2 * (e / 4) + 1
  have hej : e = 2 * j := by dsimp [j]; omega
  have hOdd : Odd j := ⟨e / 4, rfl⟩
  have hD := hOdd.nat_add_dvd_pow_add_pow (11 ^ (2 : ℕ)) 1
  rw [one_pow] at hD
  rw [hej, pow_mul, Nat.add_comm]
  exact (by decide : 61 ∣ 11 ^ (2 : ℕ) + 1).trans hD

set_option maxRecDepth 8192 in
/-- Once 223 or 307 supplies 7, every simple source of 43 is at least 5503
and every simple source of 241 is at least 58321. -/
theorem lower_bound_for_sources_of_43_and_241 {m e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (h13 : 13 ∉ P)
    (h7source : 223 ∈ P ∨ 307 ∈ P) (hp : p ∈ P)
    (hq : q = 43 ∨ q = 241) (hd : q ∣ p + 1) :
    q * (if q = 43 then 128 else 242) - 1 ≤ p := by
  have hz : Nat.Prime 11 := by decide
  have hqP : q.Prime := by rcases hq with rfl | rfl <;> norm_num
  have hq2 : q ≠ 2 := by rcases hq with rfl | rfl <;> decide
  have hq11 : q ∉ ({11} : Finset ℕ) := by rcases hq with rfl | rfl <;> decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, hFive, hThree⟩ := setup5 hP hz (by decide) E hm
  have hz61 := repeated_supplies_61 he
  obtain ⟨k, hk⟩ := hd
  have hkPos : 0 < k := by
    by_contra! hn
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
  have hpOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hpEven : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hkEven : 2 ∣ k :=
    (Nat.prime_two.dvd_mul.mp (hk ▸ hpEven)).resolve_left
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqP).mp h).symm)
  by_contra! hlt
  have hkBound : k < (if q = 43 then 128 else 242) := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left q h
    omega
  have hqkP : (q * k - 1).Prime := by
    rw [← hk, Nat.add_sub_cancel]
    exact (hP p hp).1
  obtain ⟨r, hr, hrD⟩ := checked_row hq hkPos hkEven hkBound hqkP
  rcases hr with heq | hr
  · subst r
    exact F6 q hqP hq2 hq11 p hp (hk.symm ▸ Nat.mul_dvd_mul_left q hrD)
  have hpD : r ∣ p + 1 := hk.symm ▸ (hrD.trans (dvd_mul_left k q))
  have hp5 : p ≠ 5 := by
    rintro rfl
    rcases hq with rfl | rfl <;> omega
  have h19 : 19 ∉ P := fun h => hFive 19 h (by decide)
  simp only [rejectedFactors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp5 (hThree p hp hpD)
  · exact hFive p hp hpD
  · rcases h7source with h | h
    · have hp223 := F3 7 (by decide) (by decide) (by decide) p hp 223 h hpD (by decide)
      subst p
      rcases hq with rfl | rfl <;> omega
    · have hp307 := F3 7 (by decide) (by decide) (by decide) p hp 307 h hpD (by decide)
      subst p
      rcases hq with rfl | rfl <;> omega
  · exact h13 (F1 13 (by decide) (by decide) (by decide) p hp hpD)
  · exact h19 (F1 19 (by decide) (by decide) (by decide) p hp hpD)
  · have h23 := F1 23 (by decide) (by decide) (by decide) p hp hpD
    exact (by decide : (23 : ℕ) ≠ 5) (hThree 23 h23 (by decide))
  · have h29 := F1 29 (by decide) (by decide) (by decide) p hp hpD
    exact (by decide : (29 : ℕ) ≠ 5) (hThree 29 h29 (by decide))
  · have h37 := F1 37 (by decide) (by decide) (by decide) p hp hpD
    exact h19 (F1 19 (by decide) (by decide) (by decide) 37 h37 (by decide))
  · have h47 := F1 47 (by decide) (by decide) (by decide) p hp hpD
    exact (by decide : (47 : ℕ) ≠ 5) (hThree 47 h47 (by decide))
  · exact F8 61 (by decide) (by decide) (by decide) hz61 p hp hpD

end OMA.Erdos1052Z11SourcesAfterSeven
