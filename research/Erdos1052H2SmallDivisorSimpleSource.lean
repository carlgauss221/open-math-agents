import Erdos1052H2BinaryCutoff122880

namespace OMA.Erdos1052H2SmallDivisorSimpleSource

open OMA.Erdos1052H2BinaryCutoff122880 (binary_prime_cutoff_of_three_dvd_lt_122880)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- An odd prime dividing the repeated-prime term with exponent divisible
by 32 has a predecessor divisible by 64. -/
theorem sixty_four_dvd_pred_of_repeated_factor {p z e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 32 ∣ e) (hd : p ∣ 1 + z ^ e) :
    64 ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := he
  let u := (z : ZMod p) ^ k
  have hcast := (ZMod.natCast_eq_zero_iff (1 + z ^ (32 * k)) p).mpr hd
  push_cast at hcast
  have huNeg : u ^ (2 ^ (5 : ℕ)) = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm k 32]
    exact eq_neg_of_add_eq_zero_right hcast
  have hu64 : u ^ (2 ^ (5 + 1 : ℕ)) = 1 := by
    rw [pow_succ, pow_mul, huNeg]
    norm_num
  have hu0 : u ≠ 0 := by
    intro hu
    simp [hu] at hu64
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro heq
    have hTwo : (2 : ZMod p) = 0 := by linear_combination -heq
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hTwo)))
  have horder : orderOf u = 2 ^ (5 + 1 : ℕ) :=
    orderOf_eq_prime_pow (p := 2) (hnot := fun h => hneg (huNeg.symm.trans h)) hu64
  rw [show (64 : ℕ) = 2 ^ (5 + 1 : ℕ) by decide, ← horder]
  exact ZMod.orderOf_dvd_card_sub_one hu0

/-- If an odd prime divisor is excluded from the binary term and is
not one modulo 64, it has a unique simple source. -/
theorem existsUnique_simple_source_of_not_dvd_binary {n z p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = z)
    (he : 32 ∣ n.factorization z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) (hpn : p ∣ n)
    (hp64 : p % 64 ≠ 1) (hBin : ¬ p ∣ 2 ^ padicValNat 2 n + 1) :
    ∃! q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∣ n ∧ p ∣ q + 1 := by
  have hn : n ≠ 0 := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hmem (r : ℕ) : r ∈ P ↔ r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ n := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton,
      Nat.mem_primeFactors]
    tauto
  have hpP := (hmem p).mpr ⟨hp, hp2, hpz, hpn⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hRep : ¬ p ∣ 1 + z ^ n.factorization z := by
    intro hd
    have := sixty_four_dvd_pred_of_repeated_factor hp hp2 he hd
    have := hp.two_le
    exact hp64 (by omega)
  have hd : p ∣ (2 ^ padicValNat 2 n + 1) * (1 + z ^ n.factorization z) *
      ∏ q ∈ P, (q + 1) := by
    rw [show P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) from rfl, E]
    exact (Finset.dvd_prod_of_mem (fun q => q) hpP).mul_left _
  have hprod := (hp.dvd_mul.mp hd).resolve_left
    (fun h => (hp.dvd_mul.mp h).elim hBin hRep)
  obtain ⟨q, hq, hdiv⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprod
  obtain ⟨hqPrime, hq2, hqz, hqn⟩ := (hmem q).mp hq
  refine ⟨q, ⟨hqPrime, hq2, hqz, hqn, hdiv⟩, ?_⟩
  intro r hr
  exact F3 p hp hp2 (by simpa using hpz) r
    ((hmem r).mpr ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩) q hq hr.2.2.2.2 hdiv

/-- A small prime divisor away from the binary and repeated-prime terms has
exactly one simple source. -/
theorem existsUnique_simple_source_below_binary_cutoff {n z p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 122880)
    (he : 32 ∣ n.factorization z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) (hpn : p ∣ n)
    (hp5 : p ≠ 5) (hp13 : p ≠ 13) (hpLt : p < 10207256677) (hp64 : p % 64 ≠ 1) :
    ∃! q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∣ n ∧ p ∣ q + 1 := by
  apply existsUnique_simple_source_of_not_dvd_binary h hS he hp hp2 hpz hpn hp64
  intro hd
  rcases binary_prime_cutoff_of_three_dvd_lt_122880 h hZ hS h4 hm h3 hlt hp hd with h5 | h13 | hge
  · exact hp5 h5
  · exact hp13 h13
  · omega

end OMA.Erdos1052H2SmallDivisorSimpleSource
