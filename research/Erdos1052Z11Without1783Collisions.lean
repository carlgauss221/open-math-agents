import Erdos1052Z11Without1783Suppliers

namespace OMA.Erdos1052Z11Without1783

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 8192

/-- The two small sources of 1933 preclude competitors for their other supplied prime. -/
theorem supplier1933_with_collision_restrictions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14)
    (h223 : 223 ∣ n) (h1933 : 1933 ∣ n) (h1783 : ¬ 1783 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 1933 ∣ p + 1 ∧
      ((p = 166237 ∧ ¬ 5503 ∣ n ∧ ¬ 30271 ∣ n ∧ ¬ 240283 ∣ n) ∨
       (p = 862117 ∧ ¬ 9811 ∣ n) ∨ 3726823 ≤ p) := by
  obtain ⟨-, ⟨p, hp, hu⟩⟩ := suppliers h hS he hm hm28 h223 h1933 h1783
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz : Nat.Prime 11 := by decide
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hd : q ∣ n) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hd, h.2.ne'⟩⟩,
      by simpa using hq11⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ n.factorization 11 → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have ban {a b c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ∉ ({11} : Finset ℕ))
      (ha : a ∈ P) (hb : b.Prime) (hb2 : b ≠ 2) (hb11 : b ≠ 11)
      (haD : c ∣ a + 1) (hbD : c ∣ b + 1) (hab : a ≠ b) : ¬ b ∣ n := by
    intro hbn
    exact hab (F3 c hc hc2 hc11 a ha b (hmem hb hb2 hb11 hbn) haD hbD)
  refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_⟩, ?_⟩
  · rcases hp.2.2.2.2 with rfl | rfl | hlarge
    · have ha := hmem hp.1 (by decide) (by decide) hp.2.1
      have reject {b : ℕ} (hb : b.Prime) (hb2 : b ≠ 2) (hb11 : b ≠ 11)
          (hd : 43 ∣ b + 1) (hne : 166237 ≠ b) : ¬ b ∣ n :=
        ban (by decide) (by decide) (by decide) ha hb hb2 hb11 (by decide) hd hne
      exact Or.inl ⟨rfl, reject (by norm_num) (by decide) (by decide) (by decide) (by decide),
        reject (by norm_num) (by decide) (by decide) (by decide) (by decide),
        reject (by norm_num) (by decide) (by decide) (by decide) (by decide)⟩
    · have ha := hmem hp.1 (by decide) (by decide) hp.2.1
      exact Or.inr (Or.inl ⟨rfl, ban (c := 223) (by decide) (by decide) (by decide)
        ha (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    · exact Or.inr (Or.inr hlarge)
  · intro q hq
    refine hu q ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, ?_⟩
    rcases hq.2.2.2.2 with ⟨eq, _⟩ | ⟨eq, _⟩ | large
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr large)

end OMA.Erdos1052Z11Without1783
