import Erdos1052H2Z229
import Erdos1052PrimeIndexCertificates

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

open OMA.Erdos1052.Proth283 (factor283 prime_factor283 factor283_dvd successor73_dvd
  factor443 prime_factor443 factor443_dvd successor17_dvd)

private theorem impossible_factor_residue {a : ℕ} {P : Finset ℕ}
    (h3source : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (hmem : ∀ p ∈ a.primeFactorsList, p ∈ P) (ha3 : a % 3 = 2) (ha5 : ¬ 5 ∣ a) : False := by
  have hp3 : ∀ p ∈ a.primeFactorsList, p % 3 = 1 := by
    intro p hp
    have hpa := Nat.dvd_of_mem_primeFactorsList hp
    have hne0 : p % 3 ≠ 0 := by
      intro h
      have hmod := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hpa)
      omega
    have hne2 : p % 3 ≠ 2 := by
      intro h
      have h3 : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact ha5 (h3source p (hmem p hp) h3 ▸ hpa)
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
      apply impossible_factor_residue h3source _ ha3 ha5
      intro p hp
      have hpa := Nat.dvd_of_mem_primeFactorsList hp
      have hp2 : p ≠ 2 := fun h => ha2 (h ▸ hpa)
      have hpz : p ∉ ({z} : Finset ℕ) := fun h => haz (Finset.mem_singleton.mp h ▸ hpa)
      exact F2 p (Nat.prime_of_mem_primeFactorsList hp) hp2 hpz (hpa.trans hroot)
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

private def smallForbiddenIndices : List ℕ :=
  [9, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107,
   113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257,
   281, 283, 307, 313, 331, 337, 347, 353, 379, 401, 409, 419, 433,
   443, 449, 457, 467, 491, 499, 521, 523, 547, 563, 569, 571, 577,
   587, 593, 601, 617, 619, 641, 643, 659, 673, 683, 691, 739, 761,
   769, 787, 809, 811, 827]

private def index_check (j : ℕ) : Bool :=
  if j.Prime ∧ (j % 8 = 1 ∨ j % 8 = 3) then j == 3 || smallForbiddenIndices.contains j
  else true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
set_option exponentiation.threshold 850 in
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
  have forbid_residue (d a : ℕ) (ha : a ∣ 4 ^ d + 1) (ha3 : a % 3 = 2)
      (ha2 : ¬ 2 ∣ a) (ha5 : ¬ 5 ∣ a)
      (hao : (¬ 23 ∣ a) ∧ (¬ 41 ∣ a) ∧ (¬ 53 ∣ a)) : ¬ d ∣ m / 2 := by
    intro hd
    have haz : ¬ z ∣ a := by
      rcases hZ with rfl | rfl | rfl
      · exact hao.1
      · exact hao.2.1
      · exact hao.2.2
    have hak := ha.trans (pow_add_one_dvd_of_dvd_half hm4 hd)
    apply impossible_factor_residue h3source _ ha3 ha5
    intro p hp
    have hpa := Nat.dvd_of_mem_primeFactorsList hp
    have hp2 : p ≠ 2 := fun h => ha2 (h ▸ hpa)
    have hpz : p ∉ ({z} : Finset ℕ) := fun h => haz (Finset.mem_singleton.mp h ▸ hpa)
    exact F2 p (Nat.prime_of_mem_primeFactorsList hp) hp2 hpz (hpa.trans hak)
  intro d hd
  simp only [smallForbiddenIndices, List.mem_cons, List.not_mem_nil, or_false] at hd
  -- Large residue witnesses are factors recorded by FactorDB. Lean checks their divisibility and residues.
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro hd
    have hp0 := root 9 37 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 19 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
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
  · intro hd
    have hp0 := root 283 factor283 prime_factor283 (by decide) (by decide) factor283_dvd hd
    have hp1 := next 73 (by norm_num) (by decide) (by decide) hp0 successor73_dvd
    have hp2 := next 37 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 19 (by norm_num) (by decide) (by decide) hp2 (by decide)
    exact impossible hp3 (by decide) (by decide)
  · intro hd
    have hp0 := root 307 1229 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 313 42569 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 331 589181 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 337 5393 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 347 2777 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbid_residue 353 541028249071570661 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 379 4549 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 401 3209 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 409 1637 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 419 53633 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 433 1733 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 443 factor443 prime_factor443 (by decide) (by decide) factor443_dvd hd
    have hp1 := next 17 (by norm_num) (by decide) (by decide) hp0 successor17_dvd
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 449 3593 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 457 71293 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 43 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 11 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 467 252181 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 18013 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 9007 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 563 (by norm_num) (by decide) (by decide) hp2 (by decide)
    exact impossible hp3 (by decide) (by decide)
  · intro hd
    have hp0 := root 491 3929 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 499 1997 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 521 16673 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 523 8369 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbid_residue 547 67887077 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 563 51797 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 569 257189 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 571 2384497 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 47 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 577 2309 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 587 35221 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 11 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbid_residue 593 23360190343863455255753897 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 601 7213 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 3607 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 11 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 617 86381 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 619 2477 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbid_residue 641 62248793 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_residue 643 5926025872693688636842717229 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 659 5273 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 673 2693 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbid_residue 683 4247404264818657138999305956174050798533446150193040233 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 691 11057 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 739 2957 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 761 82189 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbid_residue 769 1508116661 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 787 406093 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 15619 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 809 6473 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 811 5336381 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 827 36389 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)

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
  have cover : (List.range 283).all index_check = true := by decide
  have checked := List.all_eq_true.mp cover d (List.mem_range.mpr (Nat.lt_of_not_ge hlarge))
  rw [index_check, if_pos ⟨hd, hres⟩] at checked
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at checked
  rcases checked with h3 | hmem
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

private theorem checked_indices_from_0 :
    (List.range' 0 64).all index_check = true := by decide

private theorem checked_indices_from_64 :
    (List.range' 64 64).all index_check = true := by decide

private theorem checked_indices_from_128 :
    (List.range' 128 64).all index_check = true := by decide

private theorem checked_indices_from_192 :
    (List.range' 192 64).all index_check = true := by decide

private theorem checked_indices_from_256 :
    (List.range' 256 64).all index_check = true := by decide

private theorem checked_indices_from_320 :
    (List.range' 320 64).all index_check = true := by decide

private theorem checked_indices_from_384 :
    (List.range' 384 64).all index_check = true := by decide

private theorem checked_indices_from_448 :
    (List.range' 448 64).all index_check = true := by decide

private theorem checked_indices_from_512 :
    (List.range' 512 64).all index_check = true := by decide

private theorem checked_indices_from_576 :
    (List.range' 576 64).all index_check = true := by decide

private theorem checked_indices_from_640 :
    (List.range' 640 64).all index_check = true := by decide

private theorem checked_indices_from_704 :
    (List.range' 704 64).all index_check = true := by decide

private theorem checked_indices_from_768 :
    (List.range' 768 64).all index_check = true := by decide

private theorem checked_indices_from_832 :
    (List.range' 832 25).all index_check = true := by decide

private theorem checked_index_below_857 {d : ℕ} (hd : d < 857) : index_check d = true := by
  have hblock : (0 ≤ d ∧ d < 64) ∨ (64 ≤ d ∧ d < 128) ∨ (128 ≤ d ∧ d < 192) ∨ (192 ≤ d ∧ d < 256) ∨ (256 ≤ d ∧ d < 320) ∨ (320 ≤ d ∧ d < 384) ∨ (384 ≤ d ∧ d < 448) ∨ (448 ≤ d ∧ d < 512) ∨ (512 ≤ d ∧ d < 576) ∨ (576 ≤ d ∧ d < 640) ∨ (640 ≤ d ∧ d < 704) ∨ (704 ≤ d ∧ d < 768) ∨ (768 ≤ d ∧ d < 832) ∨ (832 ≤ d ∧ d < 857) := by omega
  rcases hblock with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · exact List.all_eq_true.mp checked_indices_from_0 d
      (List.mem_range'.mpr ⟨d - 0, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_64 d
      (List.mem_range'.mpr ⟨d - 64, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_128 d
      (List.mem_range'.mpr ⟨d - 128, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_192 d
      (List.mem_range'.mpr ⟨d - 192, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_256 d
      (List.mem_range'.mpr ⟨d - 256, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_320 d
      (List.mem_range'.mpr ⟨d - 320, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_384 d
      (List.mem_range'.mpr ⟨d - 384, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_448 d
      (List.mem_range'.mpr ⟨d - 448, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_512 d
      (List.mem_range'.mpr ⟨d - 512, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_576 d
      (List.mem_range'.mpr ⟨d - 576, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_640 d
      (List.mem_range'.mpr ⟨d - 640, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_704 d
      (List.mem_range'.mpr ⟨d - 704, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_768 d
      (List.mem_range'.mpr ⟨d - 768, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_indices_from_832 d
      (List.mem_range'.mpr ⟨d - 832, by omega, by omega⟩)

/-- Every prime divisor of half the exponent is 3 or at least 857. -/
theorem prime_index_eq_three_or_ge_857 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) {d : ℕ} (hd : d.Prime) (hdiv : d ∣ m / 2) : d = 3 ∨ 857 ≤ d := by
  by_cases hlarge : 857 ≤ d
  · exact Or.inr hlarge
  have hres := (exponent_congruences hZ hP E hm4).2.2.2.2 d hdiv
  have checked := checked_index_below_857 (Nat.lt_of_not_ge hlarge)
  rw [index_check, if_pos ⟨hd, hres⟩] at checked
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at checked
  rcases checked with h3 | hmem
  · exact Or.inl h3
  · exact (small_indices_excluded hZ hP E hm4 d hmem hdiv).elim

private theorem exponent_small_or_ge_of_indices {m cutoff : ℕ} (hm4 : m % 4 = 2)
    (h9 : ¬ 9 ∣ m / 2)
    (hindex : ∀ {d : ℕ}, d.Prime → d ∣ m / 2 → d = 3 ∨ cutoff ≤ d) :
    m = 2 ∨ m = 6 ∨ (2 * cutoff ≤ m ∧ (3 ∣ m → 6 * cutoff ≤ m)) := by
  by_cases hm2 : m = 2
  · exact Or.inl hm2
  by_cases hm6 : m = 6
  · exact Or.inr (Or.inl hm6)
  right
  right
  have hm3 : 3 ∣ m → 3 ∣ m / 2 := by
    intro hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    exact Nat.dvd_of_mod_eq_zero (by omega)
  by_cases hd3 : 3 ∣ m / 2
  · obtain ⟨k, hk⟩ := hd3
    have hk1 : k ≠ 1 := by omega
    have hkpos : 0 < k := by omega
    have hkd : k ∣ m / 2 := ⟨3, by rw [hk, Nat.mul_comm]⟩
    have hmin := Nat.minFac_dvd k
    rcases hindex
      (Nat.minFac_prime hk1) (hmin.trans hkd) with h3 | hl
    · rw [h3] at hmin
      obtain ⟨u, hu⟩ := hmin
      exact (h9 ⟨u, by omega⟩).elim
    · have hle := Nat.minFac_le hkpos
      exact ⟨by omega, fun _ => by omega⟩
  · have hne1 : m / 2 ≠ 1 := by omega
    have hpos : 0 < m / 2 := by omega
    have hmin := Nat.minFac_dvd (m / 2)
    rcases hindex (Nat.minFac_prime hne1) hmin with h3 | hl
    · exact (hd3 (h3 ▸ hmin)).elim
    · have hle := Nat.minFac_le hpos
      exact ⟨by omega, fun h => (hd3 (hm3 h)).elim⟩

/-- Outside 2 and 6, the valuation is at least 1714, or at least 5142 when divisible by 3. -/
theorem exponent_small_or_large {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) :
    m = 2 ∨ m = 6 ∨ (1714 ≤ m ∧ (3 ∣ m → 5142 ≤ m)) := by
  exact exponent_small_or_ge_of_indices hm4 (small_indices_excluded hZ hP E hm4 9 (by decide))
    (prime_index_eq_three_or_ge_857 hZ hP E hm4)

/-- The same alternatives hold for the valuation of the original integer. -/
theorem valuation_small_or_large {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n = 2 ∨ padicValNat 2 n = 6 ∨
      (1714 ≤ padicValNat 2 n ∧ (3 ∣ padicValNat 2 n → 5142 ≤ padicValNat 2 n)) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact exponent_small_or_large hZ hP E h4


private def largerForbiddenIndices : List ℕ :=
  [857, 859, 881, 883, 907, 929, 937, 947, 953, 971, 977, 1009, 1019, 1033, 1049, 1051,
   1091, 1097, 1123, 1129, 1153, 1163, 1171, 1187, 1193, 1201, 1217, 1249, 1259, 1283,
   1289, 1291, 1297, 1307, 1321, 1361, 1409, 1427, 1433, 1451, 1459, 1481, 1483, 1489,
   1499, 1523, 1531, 1553, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699,
   1721, 1723, 1747, 1753, 1777, 1787, 1801, 1811, 1867, 1873, 1889, 1907, 1913, 1931,
   1979, 1987, 1993, 2003, 2011, 2017, 2027, 2081, 2083, 2089, 2099, 2113, 2129, 2131,
   2137, 2153, 2161, 2179, 2203, 2243, 2251, 2267, 2273, 2281, 2297, 2339, 2347, 2371,
   2377, 2393, 2411, 2417, 2441, 2459, 2467, 2473, 2521, 2531, 2539, 2579, 2593, 2609,
   2617, 2633]

private def largerIndexCheck (d : ℕ) : Bool :=
  largerForbiddenIndices.contains d || !(decide (d % 8 = 1 ∨ d % 8 = 3)) || !(decide d.Prime)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
set_option exponentiation.threshold 2657 in
private theorem larger_indices_excluded {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ∀ d, d ∈ largerForbiddenIndices → ¬ d ∣ m / 2 := by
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
  have forbidResidue (d a : ℕ) (ha : a ∣ 4 ^ d + 1) (ha3 : a % 3 = 2)
      (ha2 : ¬ 2 ∣ a) (ha5 : ¬ 5 ∣ a)
      (hao : (¬ 23 ∣ a) ∧ (¬ 41 ∣ a) ∧ (¬ 53 ∣ a)) : ¬ d ∣ m / 2 := by
    intro hd
    have haz : ¬ z ∣ a := by
      rcases hZ with rfl | rfl | rfl
      · exact hao.1
      · exact hao.2.1
      · exact hao.2.2
    have hak := ha.trans (pow_add_one_dvd_of_dvd_half hm4 hd)
    apply impossible_factor_residue h3source _ ha3 ha5
    intro p hp
    have hpa := Nat.dvd_of_mem_primeFactorsList hp
    have hp2 : p ≠ 2 := fun h => ha2 (h ▸ hpa)
    have hpz : p ∉ ({z} : Finset ℕ) := fun h => haz (Finset.mem_singleton.mp h ▸ hpa)
    exact F2 p (Nat.prime_of_mem_primeFactorsList hp) hp2 hpz (hpa.trans hak)
  intro d hd
  simp only [largerForbiddenIndices, List.mem_cons, List.not_mem_nil, or_false] at hd
  -- Lean checks all witness divisibilities and residues. Some large factors are recorded by FactorDB.
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl
  · exact forbidResidue 857 6871169125116761 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 859 41233 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 389 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 881 292493 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 883 3533 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 907 267301538121080056247956934369 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 929 7433 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 937 802073 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 947 189401 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 953 2809306768001 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 971 19421 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 977 415313933724293297909 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 1009 12109 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 1019 61141 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 1609 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 1033 4133 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1049 4640777 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1051 92489 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 1091 13093 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 6547 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 1637 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · exact forbidResidue 1097 114089 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1123 4493 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1129 4517 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 1153 152197 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 76099 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 1163 37217 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1171 2384970647060589977 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1187 9497 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1193 55665356141 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1201 2786321 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 1217 321289 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 1249 529577 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1259 28277141 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1283 790966569629 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1289 10313 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1291 5024694586458429351986046167371826130316951956646312584533 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1297 5189 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 1307 109789 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 1321 57179215517 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1361 157877 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1409 11273 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1427 713501 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1433 44461655778705001209464244077 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1451 133493 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1459 30277164043193 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1481 3424073 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1483 88843448429056637 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1489 59561 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1499 36123396542237915182866917 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1523 108020109149 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1531 108970457 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1553 16733127737 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1571 691241 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1579 6317 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1601 12809 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 1609 19309 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 1619 12953 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1627 45557 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1657 26513 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1667 38180969 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1697 13577 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 1699 20389 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 1721 96377 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 1723 OMA.Erdos1052.Proth283.factor1723 OMA.Erdos1052.Proth283.prime_factor1723
      (by decide) (by decide) OMA.Erdos1052.Proth283.factor1723_dvd hd
    have hp1 := next 19 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 1747 27953 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1753 7013 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1777 7109 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 1787 1329529 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 1801 23233706849 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1811 14489 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 1867 44809 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 1873 44953 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 19 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 1889 45337 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 22669 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 1907 1807837 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 903919 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 1913 1591150987961 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 1931 8550469 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 1979 OMA.Erdos1052.Proth283.factor1979 OMA.Erdos1052.Proth283.prime_factor1979
      (by decide) (by decide) OMA.Erdos1052.Proth283.factor1979_dvd hd
    have hp1 := next 29 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 1987 7949 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 1993 1299437 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2003 250739578049 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2011 24133 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 1097 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 2017 8069 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2027 16217 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2081 41621 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2083 5082521 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2089 83561 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2099 92357 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2113 1216494706859915129 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2129 451991976928000319496195197770521473 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2131 33584561 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2137 1162529 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2153 51673 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 3691 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 71 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · exact forbidResidue 2161 14170964957 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2179 409199473997 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2203 26437 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 13219 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 2243 71777 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2251 837373 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 5897 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 2267 OMA.Erdos1052.Proth283.factor2267 OMA.Erdos1052.Proth283.prime_factor2267
      (by decide) (by decide) OMA.Erdos1052.Proth283.factor2267_dvd hd
    have hp1 := next 2393 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 2273 27277 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 593 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 2281 164233 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 11731 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 419 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 2297 275641 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 283 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 71 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 2339 28069 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 2347 628997 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2371 493169 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2377 237701 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2393 20464937 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2411 18233804717 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2417 48341 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2441 380797 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 911 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 2459 4150793 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2467 88813 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 11 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 2473 4540429 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 2521 61260733613 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2531 20249 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2539 101561 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2579 30949 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 2593 19115597 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2609 52181 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2617 73277 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2633 4202269 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)

private theorem checked_from_857 :
    (List.range' 857 64).all largerIndexCheck = true := by decide

private theorem checked_from_921 :
    (List.range' 921 64).all largerIndexCheck = true := by decide

private theorem checked_from_985 :
    (List.range' 985 64).all largerIndexCheck = true := by decide

private theorem checked_from_1049 :
    (List.range' 1049 64).all largerIndexCheck = true := by decide

private theorem checked_from_1113 :
    (List.range' 1113 64).all largerIndexCheck = true := by decide

private theorem checked_from_1177 :
    (List.range' 1177 64).all largerIndexCheck = true := by decide

private theorem checked_from_1241 :
    (List.range' 1241 64).all largerIndexCheck = true := by decide

private theorem checked_from_1305 :
    (List.range' 1305 64).all largerIndexCheck = true := by decide

private theorem checked_from_1369 :
    (List.range' 1369 64).all largerIndexCheck = true := by decide

private theorem checked_from_1433 :
    (List.range' 1433 64).all largerIndexCheck = true := by decide

private theorem checked_from_1497 :
    (List.range' 1497 64).all largerIndexCheck = true := by decide

private theorem checked_from_1561 :
    (List.range' 1561 64).all largerIndexCheck = true := by decide

private theorem checked_from_1625 :
    (List.range' 1625 64).all largerIndexCheck = true := by decide

private theorem checked_from_1689 :
    (List.range' 1689 64).all largerIndexCheck = true := by decide

private theorem checked_from_1753 :
    (List.range' 1753 64).all largerIndexCheck = true := by decide

private theorem checked_from_1817 :
    (List.range' 1817 64).all largerIndexCheck = true := by decide

private theorem checked_from_1881 :
    (List.range' 1881 64).all largerIndexCheck = true := by decide

private theorem checked_from_1945 :
    (List.range' 1945 64).all largerIndexCheck = true := by decide

private theorem checked_from_2009 :
    (List.range' 2009 64).all largerIndexCheck = true := by decide

private theorem checked_from_2073 :
    (List.range' 2073 64).all largerIndexCheck = true := by decide

private theorem checked_from_2137 :
    (List.range' 2137 64).all largerIndexCheck = true := by decide

private theorem checked_from_2201 :
    (List.range' 2201 64).all largerIndexCheck = true := by decide

private theorem checked_from_2265 :
    (List.range' 2265 64).all largerIndexCheck = true := by decide

private theorem checked_from_2329 :
    (List.range' 2329 64).all largerIndexCheck = true := by decide

private theorem checked_from_2393 :
    (List.range' 2393 64).all largerIndexCheck = true := by decide

private theorem checked_from_2457 :
    (List.range' 2457 64).all largerIndexCheck = true := by decide

private theorem checked_from_2521 :
    (List.range' 2521 64).all largerIndexCheck = true := by decide

private theorem checked_from_2585 :
    (List.range' 2585 64).all largerIndexCheck = true := by decide

private theorem checked_from_2649 :
    (List.range' 2649 8).all largerIndexCheck = true := by decide

private theorem larger_index_coverage {d : ℕ} (hlo : 857 ≤ d) (hhi : d < 2657) :
    largerIndexCheck d = true := by
  have partition : (857 ≤ d ∧ d < 921) ∨ (921 ≤ d ∧ d < 985) ∨ (985 ≤ d ∧ d < 1049) ∨ (1049
      ≤ d ∧ d < 1113) ∨ (1113 ≤ d ∧ d < 1177) ∨ (1177 ≤ d ∧ d < 1241) ∨ (1241 ≤ d ∧ d <
      1305) ∨ (1305 ≤ d ∧ d < 1369) ∨ (1369 ≤ d ∧ d < 1433) ∨ (1433 ≤ d ∧ d < 1497) ∨ (1497
      ≤ d ∧ d < 1561) ∨ (1561 ≤ d ∧ d < 1625) ∨ (1625 ≤ d ∧ d < 1689) ∨ (1689 ≤ d ∧ d <
      1753) ∨ (1753 ≤ d ∧ d < 1817) ∨ (1817 ≤ d ∧ d < 1881) ∨ (1881 ≤ d ∧ d < 1945) ∨ (1945
      ≤ d ∧ d < 2009) ∨ (2009 ≤ d ∧ d < 2073) ∨ (2073 ≤ d ∧ d < 2137) ∨ (2137 ≤ d ∧ d <
      2201) ∨ (2201 ≤ d ∧ d < 2265) ∨ (2265 ≤ d ∧ d < 2329) ∨ (2329 ≤ d ∧ d < 2393) ∨ (2393
      ≤ d ∧ d < 2457) ∨ (2457 ≤ d ∧ d < 2521) ∨ (2521 ≤ d ∧ d < 2585) ∨ (2585 ≤ d ∧ d <
      2649) ∨ (2649 ≤ d ∧ d < 2657) := by omega
  rcases partition with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi |
    hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi |
    hi
  · exact List.all_eq_true.mp checked_from_857 d
      (List.mem_range'.mpr ⟨d - 857, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_921 d
      (List.mem_range'.mpr ⟨d - 921, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_985 d
      (List.mem_range'.mpr ⟨d - 985, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1049 d
      (List.mem_range'.mpr ⟨d - 1049, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1113 d
      (List.mem_range'.mpr ⟨d - 1113, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1177 d
      (List.mem_range'.mpr ⟨d - 1177, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1241 d
      (List.mem_range'.mpr ⟨d - 1241, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1305 d
      (List.mem_range'.mpr ⟨d - 1305, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1369 d
      (List.mem_range'.mpr ⟨d - 1369, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1433 d
      (List.mem_range'.mpr ⟨d - 1433, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1497 d
      (List.mem_range'.mpr ⟨d - 1497, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1561 d
      (List.mem_range'.mpr ⟨d - 1561, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1625 d
      (List.mem_range'.mpr ⟨d - 1625, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1689 d
      (List.mem_range'.mpr ⟨d - 1689, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1753 d
      (List.mem_range'.mpr ⟨d - 1753, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1817 d
      (List.mem_range'.mpr ⟨d - 1817, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1881 d
      (List.mem_range'.mpr ⟨d - 1881, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_1945 d
      (List.mem_range'.mpr ⟨d - 1945, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_2009 d
      (List.mem_range'.mpr ⟨d - 2009, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_2073 d
      (List.mem_range'.mpr ⟨d - 2073, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_2137 d
      (List.mem_range'.mpr ⟨d - 2137, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_2201 d
      (List.mem_range'.mpr ⟨d - 2201, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_2265 d
      (List.mem_range'.mpr ⟨d - 2265, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_2329 d
      (List.mem_range'.mpr ⟨d - 2329, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_2393 d
      (List.mem_range'.mpr ⟨d - 2393, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_2457 d
      (List.mem_range'.mpr ⟨d - 2457, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_2521 d
      (List.mem_range'.mpr ⟨d - 2521, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_2585 d
      (List.mem_range'.mpr ⟨d - 2585, by omega, by omega⟩)
  · exact List.all_eq_true.mp checked_from_2649 d
      (List.mem_range'.mpr ⟨d - 2649, by omega, by omega⟩)

/-- The larger factor certificates raise the least possible prime index other than 3 to 2657. -/
theorem prime_index_eq_three_or_ge_2657 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) {d : ℕ} (hd : d.Prime) (hdiv : d ∣ m / 2) : d = 3 ∨ 2657 ≤ d := by
  rcases prime_index_eq_three_or_ge_857 hZ hP E hm4 hd hdiv with h3 | hlo
  · exact Or.inl h3
  by_cases hhi : 2657 ≤ d
  · exact Or.inr hhi
  have hres := (exponent_congruences hZ hP E hm4).2.2.2.2 d hdiv
  have checked := larger_index_coverage hlo (Nat.lt_of_not_ge hhi)
  have hmem : d ∈ largerForbiddenIndices := by
    simpa [largerIndexCheck, hres, hd, List.contains_iff_mem] using checked
  exact (larger_indices_excluded hZ hP E hm4 d hmem hdiv).elim

/-- The larger factor certificates raise the least possible prime index other than 3 to 2203. -/
theorem prime_index_eq_three_or_ge_2203 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) {d : ℕ} (hd : d.Prime) (hdiv : d ∣ m / 2) : d = 3 ∨ 2203 ≤ d := by
  rcases prime_index_eq_three_or_ge_2657 hZ hP E hm4 hd hdiv with h3 | hlo
  · exact Or.inl h3
  · exact Or.inr (by omega)

/-- Outside 2 and 6, the valuation is at least 4406, or at least 13218 when divisible by 3. -/
theorem exponent_small_or_ge_4406 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) :
    m = 2 ∨ m = 6 ∨ (4406 ≤ m ∧ (3 ∣ m → 13218 ≤ m)) := by
  exact exponent_small_or_ge_of_indices hm4 (small_indices_excluded hZ hP E hm4 9 (by decide))
    (prime_index_eq_three_or_ge_2203 hZ hP E hm4)

/-- The same alternatives hold for the valuation of the original integer. -/
theorem valuation_small_or_ge_4406 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n = 2 ∨ padicValNat 2 n = 6 ∨
      (4406 ≤ padicValNat 2 n ∧ (3 ∣ padicValNat 2 n → 13218 ≤ padicValNat 2 n)) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact exponent_small_or_ge_4406 hZ hP E h4

/-- Outside 2 and 6, the valuation is at least 5314, or at least 15942 when divisible by 3. -/
theorem exponent_small_or_ge_5314 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) :
    m = 2 ∨ m = 6 ∨ (5314 ≤ m ∧ (3 ∣ m → 15942 ≤ m)) := by
  exact exponent_small_or_ge_of_indices hm4 (small_indices_excluded hZ hP E hm4 9 (by decide))
    (prime_index_eq_three_or_ge_2657 hZ hP E hm4)

/-- The same alternatives hold for the valuation of the original integer. -/
theorem valuation_small_or_ge_5314 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n = 2 ∨ padicValNat 2 n = 6 ∨
      (5314 ≤ padicValNat 2 n ∧ (3 ∣ padicValNat 2 n → 15942 ≤ padicValNat 2 n)) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact exponent_small_or_ge_5314 hZ hP E h4

end OMA.Erdos1052H2ExponentCongruence
