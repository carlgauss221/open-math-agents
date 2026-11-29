import Erdos1052H2Z229

namespace OMA.Erdos1052H2ExponentCongruence

private theorem power_mod_period {a m t j : ℕ} (h : a ^ t ≡ 1 [MOD m]) :
    a ^ j ≡ a ^ (j % t) [MOD m] := by
  have hh := (Nat.ModEq.refl (a ^ (j % t))).mul (h.pow (j / t))
  simpa only [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] using hh

private theorem not_dvd_53_of_not_dvd_13 {d : ℕ} (hd : ¬ 13 ∣ d) : ¬ 53 ∣ 4 ^ d + 1 := by
  intro hd53
  have hmod : (4 ^ d + 1) % 53 = (4 ^ (d % 26) + 1) % 53 :=
    (power_mod_period (a := 4) (t := 26) (j := d) (by decide : 4 ^ 26 ≡ 1 [MOD 53])).add
      (Nat.ModEq.refl 1)
  have hr : d % 26 ≠ 13 := by
    intro h
    have hdmod : d % 13 = 0 := by omega
    exact hd (Nat.dvd_of_mod_eq_zero hdmod)
  have check : ∀ j : Fin 26, (j : ℕ) ≠ 13 → (4 ^ (j : ℕ) + 1) % 53 ≠ 0 := by decide
  exact check ⟨d % 26, Nat.mod_lt _ (by decide)⟩ hr
    (hmod ▸ Nat.mod_eq_zero_of_dvd hd53)

private theorem square_factors_have_forbidden_residue {d : ℕ}
    (hd : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ a : ℕ, a ∣ 4 ^ d + 1 ∧ a % 3 = 2 ∧ ¬ 2 ∣ a ∧ ¬ 5 ∣ a := by
  let t : ℕ := 2 ^ (d / 2)
  let a := t ^ 2 + (t + 1) ^ 2
  let b := t ^ 2 + (t - 1) ^ 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hdpos : d ≠ 0 := by rcases hd with hd | hd <;> omega
  have hdform : d = d / 2 + d / 2 + 1 := by rcases hd with hd | hd <;> omega
  have hTd : (2 : ℕ) ^ d = 2 * t * t := by
    calc
      2 ^ d = 2 ^ (d / 2 + d / 2 + 1) := congrArg (fun j : ℕ => 2 ^ j) hdform
      _ = 2 * t * t := by simp only [t, pow_succ, pow_add]; ring
  have h4d : (4 : ℕ) ^ d = 4 * t ^ 4 := by
    calc
      4 ^ d = ((2 : ℕ) ^ d) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, mul_comm 2 d]
      _ = 4 * t ^ 4 := by rw [hTd]; ring
  have hAB : a * b = 4 ^ d + 1 := by
    have hs1 : t - 1 + 1 = t := Nat.sub_add_cancel (by omega)
    have hs2 : t - 1 + 2 = t + 1 := by omega
    have hident (s : ℕ) :
        ((s + 1) ^ 2 + (s + 2) ^ 2) * ((s + 1) ^ 2 + s ^ 2) =
          4 * (s + 1) ^ 4 + 1 := by ring
    rw [h4d]
    simpa only [a, b, hs1, hs2] using hident (t - 1)
  have hda : a ∣ 4 ^ d + 1 := ⟨b, hAB.symm⟩
  have hdb : b ∣ 4 ^ d + 1 := ⟨a, hAB.symm.trans (mul_comm a b)⟩
  have hn2 : ¬ 2 ∣ 4 ^ d + 1 := by
    intro hd2
    have h0 : (4 : ℕ) ^ d ≡ 0 [MOD 2] := by
      simpa only [zero_pow hdpos] using (show 4 ≡ 0 [MOD 2] by decide).pow d
    have h1 : (4 ^ d + 1) % 2 = 1 := h0.add (Nat.ModEq.refl 1)
    have h2 := Nat.mod_eq_zero_of_dvd hd2
    omega
  have ht3 : t ≡ 2 ^ ((d / 2) % 2) [MOD 3] :=
    power_mod_period (t := 2) (by decide : 2 ^ 2 ≡ 1 [MOD 3])
  have ht5 : t ≡ 2 ^ ((d / 2) % 4) [MOD 5] :=
    power_mod_period (t := 4) (by decide : 2 ^ 4 ≡ 1 [MOD 5])
  rcases hd with h5 | h7
  · have hk2 : (d / 2) % 2 = 0 := by omega
    have hk4 : (d / 2) % 4 = 2 := by omega
    rw [hk2, pow_zero] at ht3
    rw [hk4] at ht5
    have ha3 : a % 3 = 2 := (ht3.pow 2).add ((ht3.add (Nat.ModEq.refl 1)).pow 2)
    have ha5 : a % 5 = 1 := (ht5.pow 2).add ((ht5.add (Nat.ModEq.refl 1)).pow 2)
    exact ⟨a, hda, ha3, fun h2 => hn2 (h2.trans hda),
      fun h => by have hz := Nat.mod_eq_zero_of_dvd h; omega⟩
  · have hk2 : (d / 2) % 2 = 1 := by omega
    have hk4 : (d / 2) % 4 = 3 := by omega
    rw [hk2, pow_one] at ht3
    rw [hk4] at ht5
    have ht3' : t % 3 = 2 := ht3
    have ht5' : t % 5 = 3 := ht5
    have hs3 : t - 1 ≡ 1 [MOD 3] := by
      change (t - 1) % 3 = 1
      omega
    have hs5 : t - 1 ≡ 2 [MOD 5] := by
      change (t - 1) % 5 = 2
      omega
    have hb3 : b % 3 = 2 := (ht3.pow 2).add (hs3.pow 2)
    have hb5 : b % 5 = 3 := (ht5.pow 2).add (hs5.pow 2)
    exact ⟨b, hdb, hb3, fun h2 => hn2 (h2.trans hdb),
      fun h => by have hz := Nat.mod_eq_zero_of_dvd h; omega⟩


private theorem not_dvd_23_pow_add_one (d : ℕ) : ¬ 23 ∣ 4 ^ d + 1 := by
  intro hd
  have hmod : (4 ^ d + 1) % 23 = (4 ^ (d % 11) + 1) % 23 :=
    (power_mod_period (a := 4) (t := 11) (j := d) (by decide : 4 ^ 11 ≡ 1 [MOD 23])).add
      (Nat.ModEq.refl 1)
  have checked : ∀ j : Fin 11, (4 ^ (j : ℕ) + 1) % 23 ≠ 0 := by decide
  exact checked ⟨d % 11, Nat.mod_lt _ (by decide)⟩
    (hmod ▸ Nat.mod_eq_zero_of_dvd hd)

private theorem not_dvd_41_of_not_dvd_5 {d : ℕ} (hd : ¬ 5 ∣ d) : ¬ 41 ∣ 4 ^ d + 1 := by
  intro hd41
  have hmod : (4 ^ d + 1) % 41 = (4 ^ (d % 10) + 1) % 41 :=
    (power_mod_period (a := 4) (t := 10) (j := d) (by decide : 4 ^ 10 ≡ 1 [MOD 41])).add
      (Nat.ModEq.refl 1)
  have hr : d % 10 ≠ 5 := by
    intro h
    have hdmod : d % 5 = 0 := by omega
    exact hd (Nat.dvd_of_mod_eq_zero hdmod)
  have checked : ∀ j : Fin 10, (j : ℕ) ≠ 5 → (4 ^ (j : ℕ) + 1) % 41 ≠ 0 := by decide
  exact checked ⟨d % 10, Nat.mod_lt _ (by decide)⟩ hr
    (hmod ▸ Nat.mod_eq_zero_of_dvd hd41)

private theorem pow_add_one_dvd_of_dvd_half {m d : ℕ} (hm : m % 4 = 2)
    (hd : d ∣ m / 2) : 4 ^ d + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨k, hk⟩ := hd
  have ho : Odd (d * k) := Nat.odd_iff.mpr (by omega)
  have h := Odd.nat_add_dvd_pow_add_pow (4 ^ d) 1 (Nat.Odd.of_mul_right ho)
  rw [one_pow] at h
  have hmk : m = 2 * (d * k) := by omega
  rw [hmk, pow_mul, pow_mul]
  exact h

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The simple prime balance restricts the half-exponent and the exponent modulo 16. -/
theorem exponent_congruences {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) :
    (¬ 5 ∣ m / 2) ∧ (¬ 7 ∣ m / 2) ∧ (¬ 13 ∣ m / 2) ∧
      (m % 16 = 2 ∨ m % 16 = 6) ∧ ∀ d, d ∣ m / 2 → d % 8 = 1 ∨ d % 8 = 3 := by
  have hz : z.Prime := by rcases hZ with rfl | rfl | rfl <;> norm_num
  have hz7 : 7 ≤ z := by rcases hZ with rfl | rfl | rfl <;> decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, F5, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP hz hz7 E hm4
  have h5z : 5 ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5 : ¬ 5 ∣ m / 2 := by
    intro hd
    exact F5 5 (by norm_num) (by decide) h5z
      ((by decide : 5 * 5 ∣ 4 ^ 5 + 1).trans (pow_add_one_dvd_of_dvd_half hm4 hd))
  have h7 : ¬ 7 ∣ m / 2 := by
    intro hd
    have h29z : 29 ∉ ({z} : Finset ℕ) := by rcases hZ with rfl | rfl | rfl <;> decide
    have h29 := F2 29 (by norm_num) (by decide) h29z
      ((by decide : 29 ∣ 4 ^ 7 + 1).trans (pow_add_one_dvd_of_dvd_half hm4 hd))
    exact h5no 29 h29 (by decide)
  have h13 : ¬ 13 ∣ m / 2 := by
    intro hd
    have h157z : 157 ∉ ({z} : Finset ℕ) := by rcases hZ with rfl | rfl | rfl <;> decide
    have h79z : 79 ∉ ({z} : Finset ℕ) := by rcases hZ with rfl | rfl | rfl <;> decide
    have h157 := F2 157 (by norm_num) (by decide) h157z
      ((by decide : 157 ∣ 4 ^ 13 + 1).trans (pow_add_one_dvd_of_dvd_half hm4 hd))
    have h79 := F1 79 (by norm_num) (by decide) h79z 157 h157 (by decide)
    exact h5no 79 h79 (by decide)
  have hzker : ¬ z ∣ 4 ^ (m / 2) + 1 := by
    rcases hZ with rfl | rfl | rfl
    · exact not_dvd_23_pow_add_one _
    · exact not_dvd_41_of_not_dvd_5 h5
    · exact not_dvd_53_of_not_dvd_13 h13
  have hpow : (2 : ℕ) ^ m = 4 ^ (m / 2) := by
    calc
      2 ^ m = 2 ^ (2 * (m / 2)) := congrArg (fun j : ℕ => 2 ^ j) (by omega)
      _ = (2 ^ 2) ^ (m / 2) := by rw [pow_mul]
      _ = 4 ^ (m / 2) := rfl
  have hzroot : ¬ z ∣ 2 ^ m + 1 := by simpa only [hpow] using hzker
  have hdivisor : ∀ d, d ∣ m / 2 → d % 8 = 1 ∨ d % 8 = 3 := by
    intro d hd
    have hdodd : d % 2 = 1 := by
      by_contra! h
      have hd0 : d % 2 = 0 := by omega
      have hhm := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hd0).trans hd)
      omega
    have hbad : ¬ (d % 8 = 5 ∨ d % 8 = 7) := by
      intro hres
      obtain ⟨a, ha, ha3, ha2, ha5⟩ := square_factors_have_forbidden_residue hres
      have hroot := ha.trans (pow_add_one_dvd_of_dvd_half hm4 hd)
      have haz : ¬ z ∣ a := fun h => hzroot (h.trans hroot)
      have hp3 : ∀ p ∈ a.primeFactorsList, p % 3 = 1 := by
        intro p hp
        have hpa := Nat.dvd_of_mem_primeFactorsList hp
        have hp2 : p ≠ 2 := fun h => ha2 (h ▸ hpa)
        have hpz : p ∉ ({z} : Finset ℕ) := fun h => haz (Finset.mem_singleton.mp h ▸ hpa)
        have hpP := F2 p (Nat.prime_of_mem_primeFactorsList hp) hp2 hpz (hpa.trans hroot)
        have hne0 : p % 3 ≠ 0 := by
          intro h
          have hmod := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hpa)
          omega
        have hne2 : p % 3 ≠ 2 := by
          intro h
          have h3 : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
          exact ha5 (h3source p hpP h3 ▸ hpa)
        omega
      have mod_prod (L : List ℕ) (hL : ∀ p ∈ L, p % 3 = 1) : L.prod % 3 = 1 := by
        induction L with
        | nil => decide
        | cons p L ih =>
          have hp := hL p (List.mem_cons_self ..)
          have htail := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
          rw [List.prod_cons, Nat.mul_mod, hp, htail]
      have h := mod_prod a.primeFactorsList hp3
      rw [Nat.prod_primeFactorsList (by omega : a ≠ 0)] at h
      omega
    omega
  have hhalf := hdivisor (m / 2) (dvd_refl _)
  exact ⟨h5, h7, h13, by omega, hdivisor⟩

/-- The balance congruences apply to the valuation of the original integer. -/
theorem valuation_congruences {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) :
    (¬ 5 ∣ padicValNat 2 n / 2) ∧ (¬ 7 ∣ padicValNat 2 n / 2) ∧
      (¬ 13 ∣ padicValNat 2 n / 2) ∧
        (padicValNat 2 n % 16 = 2 ∨ padicValNat 2 n % 16 = 6) ∧
          ∀ d, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact exponent_congruences hZ hP E h4

/-- For the H2 branches without a factor 3 in the valuation, only four residues modulo 48 remain. -/
theorem valuation_mod48_of_not_dvd_three {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (h3 : ¬ 3 ∣ padicValNat 2 n) :
    padicValNat 2 n % 48 = 2 ∨ padicValNat 2 n % 48 = 22 ∨
      padicValNat 2 n % 48 = 34 ∨ padicValNat 2 n % 48 = 38 := by
  have hres := (valuation_congruences h hZ hS h4).2.2.2.1
  have h3' : padicValNat 2 n % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  omega

private def smallForbiddenIndices : Finset ℕ :=
  {11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113,
   131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
set_option exponentiation.threshold 300 in
private theorem small_indices_excluded {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ∀ d, d ∈ smallForbiddenIndices → ¬ d ∣ m / 2 := by
  have hz : z.Prime := by rcases hZ with rfl | rfl | rfl <;> norm_num
  have hz7 : 7 ≤ z := by rcases hZ with rfl | rfl | rfl <;> decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP hz hz7 E hm4
  have outside (p : ℕ) (hp : p ≠ 23 ∧ p ≠ 41 ∧ p ≠ 53) : p ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    rcases hZ with rfl | rfl | rfl
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2
  have root (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
      (hpo : p ≠ 23 ∧ p ≠ 41 ∧ p ≠ 53) (hpd : p ∣ 4 ^ d + 1) (hd : d ∣ m / 2) : p ∈ P :=
    F2 p hp hp2 (outside p hpo) (hpd.trans (pow_add_one_dvd_of_dvd_half hm4 hd))
  have next (q : ℕ) {p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
      (hqo : q ≠ 23 ∧ q ≠ 41 ∧ q ≠ 53) (hp : p ∈ P) (hqd : q ∣ p + 1) : q ∈ P :=
    F1 q hq hq2 (outside q hqo) p hp hqd
  have impossible {p : ℕ} (hp : p ∈ P) (hp5 : p ≠ 5) (hd : 3 ∣ p + 1 ∨ 5 ∣ p + 1) : False :=
    hd.elim (fun h => hp5 (h3source p hp h)) (h5no p hp)
  intro d hd
  simp only [smallForbiddenIndices, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro hd
    have hp0 := root 11 397 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 199 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 17 137 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 19 229 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 41 10169 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 43 173 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 59 1181 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 67 269 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 73 293 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 83 997 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 499 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 89 1069 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 97 389 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 107 857 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 113 58309 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 131 642811237 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 10937 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 137 189061 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 94531 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 23633 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 139 557 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 163 653 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 179 31815461 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 193 773 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 211 95110361 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 227 5449 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 233 3108221 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 241 15594629 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 251 5021 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 257 360197837 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 281 3827221 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 461 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)

set_option maxRecDepth 16384 in
/-- Every prime factor of half the exponent is 3 or at least 283. -/
theorem prime_index_eq_three_or_ge_283 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) {d : ℕ} (hd : d.Prime) (hdiv : d ∣ m / 2) : d = 3 ∨ 283 ≤ d := by
  by_cases hlarge : 283 ≤ d
  · exact Or.inr hlarge
  have hres := (exponent_congruences hZ hP E hm4).2.2.2.2 d hdiv
  have cover : ∀ j : Fin 283, (j : ℕ).Prime → ((j : ℕ) % 8 = 1 ∨ (j : ℕ) % 8 = 3) →
      (j : ℕ) = 3 ∨ (j : ℕ) ∈ smallForbiddenIndices := by decide
  rcases cover ⟨d, Nat.lt_of_not_ge hlarge⟩ hd hres with h3 | hmem
  · exact Or.inl h3
  · exact (small_indices_excluded hZ hP E hm4 d hmem hdiv).elim

/-- With 3 absent from the valuation, any valuation other than 2 is at least 566. -/
theorem valuation_eq_two_or_ge_566 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (h3 : ¬ 3 ∣ padicValNat 2 n) :
    padicValNat 2 n = 2 ∨ 566 ≤ padicValNat 2 n := by
  by_cases hm2 : padicValNat 2 n = 2
  · exact Or.inl hm2
  right
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hne1 : padicValNat 2 n / 2 ≠ 1 := by omega
  have hpos : 0 < padicValNat 2 n / 2 := by omega
  have hmin := Nat.minFac_dvd (padicValNat 2 n / 2)
  rcases prime_index_eq_three_or_ge_283 hZ hP E h4 (Nat.minFac_prime hne1) hmin with hd | hd
  · rw [hd] at hmin
    obtain ⟨k, hk⟩ := hmin
    exact (h3 ⟨2 * k, by omega⟩).elim
  · have hle := Nat.minFac_le hpos
    omega

end OMA.Erdos1052H2ExponentCongruence
