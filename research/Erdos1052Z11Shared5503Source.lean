import Erdos1052Z11Source5503At862117

namespace OMA.Erdos1052Z11Shared5503Source

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z11Source5503At862117 (source5503_cases_of_balance)

set_option maxRecDepth 16384
set_option maxHeartbeats 7500000

/-- With the smaller odd prime 127 also supplied, the exceptional source is
assigned to 127 in the product estimate. -/
theorem assigned_source5503_ge {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (h223 : 223 ∈ P) (h5503 : 5503 ∈ P) (h862117 : 862117 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hp : p ∈ P) (hd : 5503 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 5503 ≤ q) :
    3874111 ≤ p := by
  rcases source5503_cases_of_balance hP hm he h223 h5503 h862117 E hp hd with rfl | hlo
  · have hbad := hmin 127 (by norm_num) (by decide) (by decide) (by norm_num)
    omega
  · exact hlo

/-- The exceptional prime consumes the two sources of 127 and 5503. -/
theorem shared_source_unique {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hshared : 1397761 ∣ n) :
    127 ∣ n ∧ 5503 ∣ n ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n →
        (127 ∣ p + 1 ∨ 5503 ∣ p + 1) → p = 1397761 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz : Nat.Prime 11 := by decide
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hsharedP : 1397761 ∈ P := hmem (by norm_num) (by decide) (by decide) hshared
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ n.factorization 11 → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h127d : (127 : ℕ) ∣ 1397761 + 1 := by norm_num
  have h5503d : (5503 : ℕ) ∣ 1397761 + 1 := by norm_num
  refine ⟨hpd (F1 127 (by norm_num) (by decide) (by decide) 1397761 hsharedP h127d),
    hpd (F1 5503 (by norm_num) (by decide) (by decide) 1397761 hsharedP h5503d), ?_⟩
  intro p hp hp2 hp11 hd hsupply
  have hprim := hmem hp hp2 hp11 hd
  rcases hsupply with hsupply | hsupply
  · exact F3 127 (by norm_num) (by decide) (by decide) p hprim 1397761 hsharedP hsupply h127d
  · exact F3 5503 (by norm_num) (by decide) (by decide) p hprim 1397761 hsharedP hsupply h5503d

/-- Three of the candidate competitors are incompatible with the shared source. -/
theorem shared_source_excludes_competitors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hshared : 1397761 ∣ n) :
    ¬ 676147 ∣ n ∧ ¬ 979423 ∣ n ∧ ¬ 3874111 ∣ n := by
  have hu := (shared_source_unique h hS hshared).2.2
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    exact (by decide : (676147 : ℕ) ≠ 1397761)
      (hu 676147 (by norm_num) (by decide) (by decide) hd (Or.inl (by norm_num)))
  · intro hd
    exact (by decide : (979423 : ℕ) ≠ 1397761)
      (hu 979423 (by norm_num) (by decide) (by decide) hd (Or.inl (by norm_num)))
  · intro hd
    exact (by decide : (3874111 : ℕ) ≠ 1397761)
      (hu 3874111 (by norm_num) (by decide) (by decide) hd (Or.inr (by norm_num)))

end OMA.Erdos1052Z11Shared5503Source
