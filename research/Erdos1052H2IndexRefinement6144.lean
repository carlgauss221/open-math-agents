import Erdos1052H2IndexRefinement

namespace OMA.Erdos1052H2IndexRefinement6144

open scoped BigOperators
open OMA.Erdos1052H2ExponentCongruence (exponent_congruences)
open OMA.Erdos1052H2IndexRefinement
  (candidatePrimeIndicesBelow4096 prime_index_eq_three_or_candidate_or_ge_4096)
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

/-- The remaining prime indices other than 3 below 6144 after the finite sieve. -/
def candidatePrimeIndicesBelow6144 : List ℕ := candidatePrimeIndicesBelow4096 ++ [4561, 5227, 5323, 5939]

private def excludedIndices : List ℕ :=
  [4099, 4129, 4139, 4153, 4177, 4201, 4211, 4217, 4219, 4241, 4243, 4259, 4273, 4283,
   4289, 4297, 4337, 4339, 4363, 4409, 4441, 4451, 4457, 4481, 4483, 4507, 4513, 4523,
   4547, 4603, 4643, 4649, 4651, 4657, 4673, 4691, 4721, 4723, 4729, 4787, 4793, 4801,
   4817, 4889, 4931, 4937, 4969, 4987, 4993, 5003, 5009, 5011, 5051, 5059, 5081, 5099,
   5107, 5113, 5147, 5153, 5171, 5179, 5209, 5233, 5273, 5281, 5297, 5347, 5387, 5393,
   5417, 5419, 5441, 5443, 5449, 5483, 5507, 5521, 5531, 5563, 5569, 5641, 5651, 5657,
   5659, 5683, 5689, 5737, 5779, 5801, 5827, 5843, 5849, 5851, 5857, 5867, 5881, 5897,
   5923, 5953, 5987, 6011, 6043, 6067, 6073, 6089, 6091, 6113, 6121, 6131]

private def covered (d : ℕ) : Bool :=
  candidatePrimeIndicesBelow6144.contains d || excludedIndices.contains d ||
    !(decide (d % 8 = 1 ∨ d % 8 = 3)) || !(decide d.Prime)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
set_option exponentiation.threshold 6144 in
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
  -- Lean checks the arithmetic witnesses directly, including divisors recorded by FactorDB.
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbidResidue 4099 66485115391476389249 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4129 49549 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 4139 33113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4153 686388140561423737 OMA.Erdos1052.Proth283.prime_witness_686388140561423737 (by decide) (by decide) (by decide) hd
    have hp1 := next 34074497 OMA.Erdos1052.Proth283.prime_witness_34074497 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 4177 46431533 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4201 4100177 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4211 2235730892690987768319579173 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4217 2563937 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4219 168761 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4241 11690231681 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4243 329219402474743110960197 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4259 51109 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 4273 17093 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4283 5276657 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4289 308809 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 4297 17189 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4337 104089 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 4339 27423363107993 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4363 11780101 OMA.Erdos1052.Proth283.prime_witness_11780101 (by decide) (by decide) (by decide) hd
    have hp1 := next 5890051 OMA.Erdos1052.Proth283.prime_witness_5890051 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 210359 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · exact forbidResidue 4409 2151593 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4441 2071371221 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4451 1437405941 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4457 27045077 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4481 22458773 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4483 233117 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4507 5534597 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4513 17438233 OMA.Erdos1052.Proth283.prime_witness_17438233 (by decide) (by decide) (by decide) hd
    have hp1 := next 792647 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 4523 524669 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4547 6411470069 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4603 18413 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4643 724309 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 4649 6638773 OMA.Erdos1052.Proth283.prime_witness_6638773 (by decide) (by decide) (by decide) hd
    have hp1 := next 107077 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 37 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 19 (by norm_num) (by decide) (by decide) hp2 (by decide)
    exact impossible hp3 (by decide) (by decide)
  · exact forbidResidue 4651 212835537358194689 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4657 13795039913 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4673 672913 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 419 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 4691 37529 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4721 226609 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 4723 5459789 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4729 18917 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4787 325517 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4793 745215641 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 4801 518509 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 4817 1483637 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4889 1799153 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4931 98621 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4937 631937 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4969 496901 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4987 19949 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 4993 19973 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 5003 19991989 OMA.Erdos1052.Proth283.prime_witness_19991989 (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 5009 400721 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 5011 60133 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 281 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 5051 181837 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 67 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 17 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · exact forbidResidue 5059 202361 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5081 135272763737 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5099 54804053 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5107 7680929 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5113 6033341 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5147 19853810858477 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5153 27991097 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5171 103421 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5179 20717 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 5209 125017 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 3677 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 5233 313981 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 4243 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 1061 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 5273 4176217 OMA.Erdos1052.Proth283.prime_witness_4176217 (by decide) (by decide) (by decide) hd
    have hp1 := next 2088109 OMA.Erdos1052.Proth283.prime_witness_2088109 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 5281 211241 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5297 2966321 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5347 149717 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5387 107741 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5393 605526041 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5417 3553553 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5419 47425202189 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 5441 12144313 OMA.Erdos1052.Proth283.prime_witness_12144313 (by decide) (by decide) (by decide) hd
    have hp1 := next 1259 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 5443 21773 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5449 610289 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5483 109661 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 5507 132169 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 5521 530017 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 6163 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 67 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 17 (by norm_num) (by decide) (by decide) hp2 (by decide)
    exact impossible hp3 (by decide) (by decide)
  · exact forbidResidue 5531 44249 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5563 89009 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5569 22277 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5641 77800673 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5651 3232373 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5657 19052777 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5659 22637 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 5683 12752653 OMA.Erdos1052.Proth283.prime_witness_12752653 (by decide) (by decide) (by decide) hd
    have hp1 := next 80713 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 40357 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 1187 (by norm_num) (by decide) (by decide) hp2 (by decide)
    exact impossible hp3 (by decide) (by decide)
  · exact forbidResidue 5689 240803993 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 5737 481909 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 5779 23117 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5801 37979939794245101 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5827 9315632614949 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5843 20871197 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5849 608297 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 5851 351061 (by norm_num) (by decide) (by decide) (by decide) hd
    have hp1 := next 683 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 5857 163997 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5867 464220509 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5881 1152677 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 5897 141529 (by norm_num) (by decide) (by decide) (by decide) hd
    exact impossible hp0 (by decide) (by decide)
  · exact forbidResidue 5923 379073 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5953 23813 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 5987 184327757 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6011 578411391017008061 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6043 31423525504011315893 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6067 277465532789 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6073 97169 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6089 7501649 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp0 := root 6091 7163017 OMA.Erdos1052.Proth283.prime_witness_7163017 (by decide) (by decide) (by decide) hd
    have hp1 := next 461 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · exact forbidResidue 6113 1956161 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6121 905909 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbidResidue 6131 1152629 (by decide) (by decide) (by decide) (by decide) (by decide)

section Coverage

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private theorem covered_from_4096 : (List.range' 4096 64).all covered = true := by decide

private theorem covered_from_4160 : (List.range' 4160 64).all covered = true := by decide

private theorem covered_from_4224 : (List.range' 4224 64).all covered = true := by decide

private theorem covered_from_4288 : (List.range' 4288 64).all covered = true := by decide

private theorem covered_from_4352 : (List.range' 4352 64).all covered = true := by decide

private theorem covered_from_4416 : (List.range' 4416 64).all covered = true := by decide

private theorem covered_from_4480 : (List.range' 4480 64).all covered = true := by decide

private theorem covered_from_4544 : (List.range' 4544 64).all covered = true := by decide

private theorem covered_from_4608 : (List.range' 4608 64).all covered = true := by decide

private theorem covered_from_4672 : (List.range' 4672 64).all covered = true := by decide

private theorem covered_from_4736 : (List.range' 4736 64).all covered = true := by decide

private theorem covered_from_4800 : (List.range' 4800 64).all covered = true := by decide

private theorem covered_from_4864 : (List.range' 4864 64).all covered = true := by decide

private theorem covered_from_4928 : (List.range' 4928 64).all covered = true := by decide

private theorem covered_from_4992 : (List.range' 4992 64).all covered = true := by decide

private theorem covered_from_5056 : (List.range' 5056 64).all covered = true := by decide

private theorem covered_from_5120 : (List.range' 5120 64).all covered = true := by decide

private theorem covered_from_5184 : (List.range' 5184 64).all covered = true := by decide

private theorem covered_from_5248 : (List.range' 5248 64).all covered = true := by decide

private theorem covered_from_5312 : (List.range' 5312 64).all covered = true := by decide

private theorem covered_from_5376 : (List.range' 5376 64).all covered = true := by decide

private theorem covered_from_5440 : (List.range' 5440 64).all covered = true := by decide

private theorem covered_from_5504 : (List.range' 5504 64).all covered = true := by decide

private theorem covered_from_5568 : (List.range' 5568 64).all covered = true := by decide

private theorem covered_from_5632 : (List.range' 5632 64).all covered = true := by decide

private theorem covered_from_5696 : (List.range' 5696 64).all covered = true := by decide

private theorem covered_from_5760 : (List.range' 5760 64).all covered = true := by decide

private theorem covered_from_5824 : (List.range' 5824 64).all covered = true := by decide

private theorem covered_from_5888 : (List.range' 5888 64).all covered = true := by decide

private theorem covered_from_5952 : (List.range' 5952 64).all covered = true := by decide

private theorem covered_from_6016 : (List.range' 6016 64).all covered = true := by decide

private theorem covered_from_6080 : (List.range' 6080 64).all covered = true := by decide

private theorem rangeCovered {d : ℕ} (hlo : 4096 ≤ d) (hhi : d < 6144) : covered d = true := by
  have partition : (4096 ≤ d ∧ d < 4160) ∨ (4160 ≤ d ∧ d < 4224) ∨ (4224 ≤ d ∧ d < 4288) ∨
      (4288 ≤ d ∧ d < 4352) ∨ (4352 ≤ d ∧ d < 4416) ∨ (4416 ≤ d ∧ d < 4480) ∨ (4480 ≤ d ∧ d
      < 4544) ∨ (4544 ≤ d ∧ d < 4608) ∨ (4608 ≤ d ∧ d < 4672) ∨ (4672 ≤ d ∧ d < 4736) ∨
      (4736 ≤ d ∧ d < 4800) ∨ (4800 ≤ d ∧ d < 4864) ∨ (4864 ≤ d ∧ d < 4928) ∨ (4928 ≤ d ∧ d
      < 4992) ∨ (4992 ≤ d ∧ d < 5056) ∨ (5056 ≤ d ∧ d < 5120) ∨ (5120 ≤ d ∧ d < 5184) ∨
      (5184 ≤ d ∧ d < 5248) ∨ (5248 ≤ d ∧ d < 5312) ∨ (5312 ≤ d ∧ d < 5376) ∨ (5376 ≤ d ∧ d
      < 5440) ∨ (5440 ≤ d ∧ d < 5504) ∨ (5504 ≤ d ∧ d < 5568) ∨ (5568 ≤ d ∧ d < 5632) ∨
      (5632 ≤ d ∧ d < 5696) ∨ (5696 ≤ d ∧ d < 5760) ∨ (5760 ≤ d ∧ d < 5824) ∨ (5824 ≤ d ∧ d
      < 5888) ∨ (5888 ≤ d ∧ d < 5952) ∨ (5952 ≤ d ∧ d < 6016) ∨ (6016 ≤ d ∧ d < 6080) ∨
      (6080 ≤ d ∧ d < 6144) := by omega
  rcases partition with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
    | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi |
    hi | hi | hi
  · exact List.all_eq_true.mp covered_from_4096 d
      (List.mem_range'.mpr ⟨d - 4096, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4160 d
      (List.mem_range'.mpr ⟨d - 4160, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4224 d
      (List.mem_range'.mpr ⟨d - 4224, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4288 d
      (List.mem_range'.mpr ⟨d - 4288, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4352 d
      (List.mem_range'.mpr ⟨d - 4352, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4416 d
      (List.mem_range'.mpr ⟨d - 4416, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4480 d
      (List.mem_range'.mpr ⟨d - 4480, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4544 d
      (List.mem_range'.mpr ⟨d - 4544, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4608 d
      (List.mem_range'.mpr ⟨d - 4608, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4672 d
      (List.mem_range'.mpr ⟨d - 4672, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4736 d
      (List.mem_range'.mpr ⟨d - 4736, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4800 d
      (List.mem_range'.mpr ⟨d - 4800, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4864 d
      (List.mem_range'.mpr ⟨d - 4864, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4928 d
      (List.mem_range'.mpr ⟨d - 4928, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_4992 d
      (List.mem_range'.mpr ⟨d - 4992, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5056 d
      (List.mem_range'.mpr ⟨d - 5056, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5120 d
      (List.mem_range'.mpr ⟨d - 5120, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5184 d
      (List.mem_range'.mpr ⟨d - 5184, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5248 d
      (List.mem_range'.mpr ⟨d - 5248, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5312 d
      (List.mem_range'.mpr ⟨d - 5312, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5376 d
      (List.mem_range'.mpr ⟨d - 5376, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5440 d
      (List.mem_range'.mpr ⟨d - 5440, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5504 d
      (List.mem_range'.mpr ⟨d - 5504, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5568 d
      (List.mem_range'.mpr ⟨d - 5568, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5632 d
      (List.mem_range'.mpr ⟨d - 5632, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5696 d
      (List.mem_range'.mpr ⟨d - 5696, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5760 d
      (List.mem_range'.mpr ⟨d - 5760, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5824 d
      (List.mem_range'.mpr ⟨d - 5824, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5888 d
      (List.mem_range'.mpr ⟨d - 5888, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_5952 d
      (List.mem_range'.mpr ⟨d - 5952, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_6016 d
      (List.mem_range'.mpr ⟨d - 6016, by omega, by omega⟩)
  · exact List.all_eq_true.mp covered_from_6080 d
      (List.mem_range'.mpr ⟨d - 6080, by omega, by omega⟩)

end Coverage

/-- The prime factors of half the valuation that survive below 6144. -/
theorem prime_index_eq_three_or_candidate_or_ge_6144 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) {d : ℕ} (hd : d.Prime) (hdiv : d ∣ m / 2) :
    d = 3 ∨ d ∈ candidatePrimeIndicesBelow6144 ∨ 6144 ≤ d := by
  rcases prime_index_eq_three_or_candidate_or_ge_4096 hZ hP E hm4 hd hdiv with h3 | hsmall | hlo
  · exact Or.inl h3
  · exact Or.inr (Or.inl (List.mem_append.mpr (Or.inl hsmall)))
  by_cases hhi : 6144 ≤ d
  · exact Or.inr (Or.inr hhi)
  have hres := (exponent_congruences hZ hP E hm4).2.2.2.2 d hdiv
  have available := rangeCovered hlo (Nat.lt_of_not_ge hhi)
  have choices : d ∈ candidatePrimeIndicesBelow6144 ∨ d ∈ excludedIndices := by
    simpa [covered, hres, hd, List.contains_iff_mem, Bool.or_eq_true] using available
  rcases choices with h | h
  · exact Or.inr (Or.inl h)
  · exact (certificates_exclude hZ hP E hm4 d h hdiv).elim

/-- The small-valuation alternatives are multiples of the remaining prime indices. -/
theorem exponent_choices_below_12288_or_36864 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 6 < m) :
    (¬ 3 ∣ m → m < 12288 → ∃ p ∈ candidatePrimeIndicesBelow6144, m = 2 * p) ∧
    (3 ∣ m → m < 36864 → ∃ p ∈ candidatePrimeIndicesBelow6144, m = 6 * p) := by
  have restrict {p : ℕ} (hp : p.Prime) (hp0 : 2657 ≤ p)
      (hpd : p ∣ m / 2) (hplt : p < 6144) : p ∈ candidatePrimeIndicesBelow6144 := by
    rcases prime_index_eq_three_or_candidate_or_ge_6144 hZ hP E hm4 hp hpd with h | h | h
    · omega
    · exact h
    · omega
  have shape := exponent_has_one_large_prime_2657 hZ hP E hm4 hm
  constructor
  · intro h3 hlt
    obtain ⟨p, hp, hp0, hmp⟩ := shape.1 h3 (hlt.trans_le (by decide))
    have hpd : p ∣ m / 2 := ⟨1, by omega⟩
    exact ⟨p, restrict hp hp0 hpd (by omega), hmp⟩
  · intro h3 hlt
    obtain ⟨p, hp, hp0, hmp⟩ := shape.2 h3 (hlt.trans_le (by decide))
    have hpd : p ∣ m / 2 := ⟨3, by omega⟩
    exact ⟨p, restrict hp hp0 hpd (by omega), hmp⟩

/-- The resulting intervals for the two-adic valuation of the original integer. -/
theorem valuation_choices_below_12288_or_36864 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    let m := padicValNat 2 n
    (¬ 3 ∣ m → m < 12288 → ∃ p ∈ candidatePrimeIndicesBelow6144, m = 2 * p) ∧
    (3 ∣ m → m < 36864 → ∃ p ∈ candidatePrimeIndicesBelow6144, m = 6 * p) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact exponent_choices_below_12288_or_36864 hZ hP E h4 hm

end OMA.Erdos1052H2IndexRefinement6144
