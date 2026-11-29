import Erdos1052H2PrimeHalfBelowSquare

namespace OMA.Erdos1052H2IndexRefinement

open scoped BigOperators
open OMA.Erdos1052H2ExponentCongruence (exponent_congruences prime_index_eq_three_or_ge_2657)
open OMA.Erdos1052H2PrimeHalfBelowSquare (exponent_has_one_large_prime_2657)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem pow_add_one_dvd_of_dvd_half {m d : ℕ} (hm : m % 4 = 2)
    (hd : d ∣ m / 2) : 4 ^ d + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨k, hk⟩ := hd
  have ho : Odd (d * k) := Nat.odd_iff.mpr (by omega)
  have h := Odd.nat_add_dvd_pow_add_pow (4 ^ d) 1 (Nat.Odd.of_mul_right ho)
  rw [one_pow] at h
  have hmk : m = 2 * (d * k) := by omega
  rw [hmk, pow_mul, pow_mul]
  exact h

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

/-- The remaining prime indices other than 3 below 4096 after the finite sieve. -/
def candidatePrimeIndicesBelow4096 : List ℕ := [2657, 2659, 3761]

private def excludedIndices : List ℕ :=
  [2683, 2689, 2699, 2707, 2713, 2729, 2731, 2753, 2777, 2801, 2803, 2819, 2833, 2843,
   2851, 2857, 2897, 2939, 2953, 2963, 2969, 2971, 3001, 3011, 3019, 3041, 3049, 3067,
   3083, 3089, 3121, 3137, 3163, 3169, 3187, 3203, 3209, 3217, 3251, 3257, 3259, 3299,
   3307, 3313, 3323, 3329, 3331, 3347, 3361, 3371, 3433, 3449, 3457, 3467, 3491, 3499,
   3529, 3539, 3547, 3571, 3593, 3617, 3643, 3659, 3673, 3691, 3697, 3739, 3769, 3779,
   3793, 3803, 3833, 3851, 3881, 3889, 3907, 3923, 3929, 3931, 3947, 4001, 4003, 4019,
   4027, 4049, 4051, 4057, 4073, 4091]

private def covered (d : ℕ) : Bool :=
  candidatePrimeIndicesBelow4096.contains d || excludedIndices.contains d ||
    !(decide (d % 8 = 1 ∨ d % 8 = 3)) || !(decide d.Prime)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
set_option exponentiation.threshold 4096 in
private theorem certificates_exclude {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ∀ d, d ∈ excludedIndices → ¬ d ∣ m / 2 := by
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
  simp only [excludedIndices, List.mem_cons, List.not_mem_nil, or_false] at hd
  -- The arithmetic witnesses are checked in Lean, including factors recorded by FactorDB.
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact forbidResidue 2683 10733 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2689 548557 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 1747 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 19 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · exact forbidResidue 2699 25669713977 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2707 584713 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 523 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 131 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · exact forbidResidue 2713 10853 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2729 54581 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2731 305873 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2753 99109 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 2777 2288249 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2801 22409 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2803 11213 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2819 293177 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2833 45329 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2843 45021749 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2851 250889 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2857 1279937 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2897 2204128525673029019500650719633 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2939 199853 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2953 11813 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 2963 106669 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 2969 23753 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 2971 125579422939736807686037 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3001 48017 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3011 1838247862229 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3019 3034173155873 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3041 27355152184604175317 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3049 12197 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3067 12269 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3083 39825936273533 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 3089 OMA.Erdos1052.Proth283.factor3089 OMA.Erdos1052.Proth283.prime_factor3089
      (by decide) (by decide) OMA.Erdos1052.Proth283.factor3089_dvd hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 3121 162293 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3137 25097 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3163 12653 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3169 126761 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3187 50993 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3203 9557753 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 3209 77017 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 397 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 199 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · exact forbidResidue 3217 4163542550985749 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3251 726692132140200599897 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3257 860772989 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3259 13037 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3299 26393 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3307 13229 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3313 6692261 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3323 454651783349 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3329 14088029267286578870123057 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3331 1252457 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 3347 321313 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 389 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 3361 OMA.Erdos1052.Proth283.factor3361 OMA.Erdos1052.Proth283.prime_factor3361
      (by decide) (by decide) OMA.Erdos1052.Proth283.factor3361_dvd hd
    have hp1 := next 595139 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 3371 2534993 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3433 250173846653 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 3449 41389 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 3457 13829 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3467 27737 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3491 69821 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3499 13997 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3529 183509 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3539 2491457 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3547 18955169 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3571 553747829 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3593 71861 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3617 68415036481349 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 3643 43717 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 21859 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 3659 468353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3673 187469921 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3691 103349 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 3697 621097 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 3931 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 983 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · exact forbidResidue 3739 14957 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3769 15077 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 3779 90697 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 449 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 3793 15173 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 3803 365089 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 3833 20360897 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3851 30809 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3881 124193 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3889 108893 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3907 15629 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3923 4315301 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3929 181079753 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 3931 298757 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 3947 OMA.Erdos1052.Proth283.factor3947 OMA.Erdos1052.Proth283.prime_factor3947
      (by decide) (by decide) OMA.Erdos1052.Proth283.factor3947_dvd hd
    have hp1 := next 2433833 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 4001 4113029 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4003 624469 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 4019 623766438589543103943377 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4027 64433 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4049 48589 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 4051 11634473 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4057 16229 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4073 391009 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 4091 2349406284233 (by decide) (by decide) (by decide) (by decide) (by decide)

section Coverage

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private theorem covered_from_2657 : (List.range' 2657 64).all covered = true := by decide

private theorem covered_from_2721 : (List.range' 2721 64).all covered = true := by decide

private theorem covered_from_2785 : (List.range' 2785 64).all covered = true := by decide

private theorem covered_from_2849 : (List.range' 2849 64).all covered = true := by decide

private theorem covered_from_2913 : (List.range' 2913 64).all covered = true := by decide

private theorem covered_from_2977 : (List.range' 2977 64).all covered = true := by decide

private theorem covered_from_3041 : (List.range' 3041 64).all covered = true := by decide

private theorem covered_from_3105 : (List.range' 3105 64).all covered = true := by decide

private theorem covered_from_3169 : (List.range' 3169 64).all covered = true := by decide

private theorem covered_from_3233 : (List.range' 3233 64).all covered = true := by decide

private theorem covered_from_3297 : (List.range' 3297 64).all covered = true := by decide

private theorem covered_from_3361 : (List.range' 3361 64).all covered = true := by decide

private theorem covered_from_3425 : (List.range' 3425 64).all covered = true := by decide

private theorem covered_from_3489 : (List.range' 3489 64).all covered = true := by decide

private theorem covered_from_3553 : (List.range' 3553 64).all covered = true := by decide

private theorem covered_from_3617 : (List.range' 3617 64).all covered = true := by decide

private theorem covered_from_3681 : (List.range' 3681 64).all covered = true := by decide

private theorem covered_from_3745 : (List.range' 3745 64).all covered = true := by decide

private theorem covered_from_3809 : (List.range' 3809 64).all covered = true := by decide

private theorem covered_from_3873 : (List.range' 3873 64).all covered = true := by decide

private theorem covered_from_3937 : (List.range' 3937 64).all covered = true := by decide

private theorem covered_from_4001 : (List.range' 4001 64).all covered = true := by decide

private theorem covered_from_4065 : (List.range' 4065 31).all covered = true := by decide

private theorem rangeCovered {d : ℕ} (hlo : 2657 ≤ d) (hhi : d < 4096) : covered d = true := by
  have partition : (2657 ≤ d ∧ d < 2721) ∨ (2721 ≤ d ∧ d < 2785) ∨ (2785 ≤ d ∧ d < 2849) ∨
      (2849 ≤ d ∧ d < 2913) ∨ (2913 ≤ d ∧ d < 2977) ∨ (2977 ≤ d ∧ d < 3041) ∨ (3041 ≤ d ∧ d
      < 3105) ∨ (3105 ≤ d ∧ d < 3169) ∨ (3169 ≤ d ∧ d < 3233) ∨ (3233 ≤ d ∧ d < 3297) ∨
      (3297 ≤ d ∧ d < 3361) ∨ (3361 ≤ d ∧ d < 3425) ∨ (3425 ≤ d ∧ d < 3489) ∨ (3489 ≤ d ∧ d
      < 3553) ∨ (3553 ≤ d ∧ d < 3617) ∨ (3617 ≤ d ∧ d < 3681) ∨ (3681 ≤ d ∧ d < 3745) ∨
      (3745 ≤ d ∧ d < 3809) ∨ (3809 ≤ d ∧ d < 3873) ∨ (3873 ≤ d ∧ d < 3937) ∨ (3937 ≤ d ∧ d
      < 4001) ∨ (4001 ≤ d ∧ d < 4065) ∨ (4065 ≤ d ∧ d < 4096) := by omega
  rcases partition with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
    | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
  · exact List.all_eq_true.mp covered_from_2657 d
      (List.mem_range'.mpr ⟨d - 2657, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_2721 d
      (List.mem_range'.mpr ⟨d - 2721, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_2785 d
      (List.mem_range'.mpr ⟨d - 2785, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_2849 d
      (List.mem_range'.mpr ⟨d - 2849, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_2913 d
      (List.mem_range'.mpr ⟨d - 2913, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_2977 d
      (List.mem_range'.mpr ⟨d - 2977, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3041 d
      (List.mem_range'.mpr ⟨d - 3041, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3105 d
      (List.mem_range'.mpr ⟨d - 3105, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3169 d
      (List.mem_range'.mpr ⟨d - 3169, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3233 d
      (List.mem_range'.mpr ⟨d - 3233, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3297 d
      (List.mem_range'.mpr ⟨d - 3297, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3361 d
      (List.mem_range'.mpr ⟨d - 3361, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3425 d
      (List.mem_range'.mpr ⟨d - 3425, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3489 d
      (List.mem_range'.mpr ⟨d - 3489, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3553 d
      (List.mem_range'.mpr ⟨d - 3553, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3617 d
      (List.mem_range'.mpr ⟨d - 3617, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3681 d
      (List.mem_range'.mpr ⟨d - 3681, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3745 d
      (List.mem_range'.mpr ⟨d - 3745, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3809 d
      (List.mem_range'.mpr ⟨d - 3809, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3873 d
      (List.mem_range'.mpr ⟨d - 3873, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_3937 d
      (List.mem_range'.mpr ⟨d - 3937, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4001 d
      (List.mem_range'.mpr ⟨d - 4001, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4065 d
      (List.mem_range'.mpr ⟨d - 4065, by omega, by omega⟩)

end Coverage

/-- Prime indices below 4096 are 3 or belong to the remaining three-element list. -/
theorem prime_index_eq_three_or_candidate_or_ge_4096 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) {d : ℕ} (hd : d.Prime) (hdiv : d ∣ m / 2) :
    d = 3 ∨ d ∈ candidatePrimeIndicesBelow4096 ∨ 4096 ≤ d := by
  rcases prime_index_eq_three_or_ge_2657 hZ hP E hm4 hd hdiv with h3 | hlo
  · exact Or.inl h3
  by_cases hhi : 4096 ≤ d
  · exact Or.inr (Or.inr hhi)
  have hres := (exponent_congruences hZ hP E hm4).2.2.2.2 d hdiv
  have available := rangeCovered hlo (Nat.lt_of_not_ge hhi)
  have choices : d ∈ candidatePrimeIndicesBelow4096 ∨ d ∈ excludedIndices := by
    simpa [covered, hres, hd, List.contains_iff_mem, Bool.or_eq_true] using available
  rcases choices with h | h
  · exact Or.inr (Or.inl h)
  · exact (certificates_exclude hZ hP E hm4 d h hdiv).elim

/-- The interval sieve gives explicit alternatives for the valuation above 6. -/
theorem exponent_choices_below_8192_or_24576 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 6 < m) :
    (¬ 3 ∣ m → m < 8192 → m = 5314 ∨ m = 5318 ∨ m = 7522) ∧
    (3 ∣ m → m < 24576 → m = 15942 ∨ m = 15954 ∨ m = 22566) := by
  have restrict {p : ℕ} (hp : p.Prime) (hp0 : 2657 ≤ p)
      (hpd : p ∣ m / 2) (hplt : p < 4096) : p = 2657 ∨ p = 2659 ∨ p = 3761 := by
    rcases prime_index_eq_three_or_candidate_or_ge_4096 hZ hP E hm4 hp hpd with h | h | h
    · omega
    · simpa [candidatePrimeIndicesBelow4096] using h
    · omega
  have shape := exponent_has_one_large_prime_2657 hZ hP E hm4 hm
  constructor
  · intro h3 hlt
    obtain ⟨p, hp, hp0, hmp⟩ := shape.1 h3 (hlt.trans_le (by decide))
    have hpd : p ∣ m / 2 := ⟨1, by omega⟩
    rcases restrict hp hp0 hpd (by omega) with h | h | h <;> omega
  · intro h3 hlt
    obtain ⟨p, hp, hp0, hmp⟩ := shape.2 h3 (hlt.trans_le (by decide))
    have hpd : p ∣ m / 2 := ⟨3, by omega⟩
    rcases restrict hp hp0 hpd (by omega) with h | h | h <;> omega

/-- Interval alternatives for the two-adic valuation of the original integer. -/
theorem valuation_choices_below_8192_or_24576 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    let m := padicValNat 2 n
    (¬ 3 ∣ m → m < 8192 → m = 5314 ∨ m = 5318 ∨ m = 7522) ∧
    (3 ∣ m → m < 24576 → m = 15942 ∨ m = 15954 ∨ m = 22566) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact exponent_choices_below_8192_or_24576 hZ hP E h4 hm

end OMA.Erdos1052H2IndexRefinement
