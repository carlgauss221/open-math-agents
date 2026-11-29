import Erdos1052Z11After1048573At493567Third
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourceAfter2704591

open scoped BigOperators
open OMA.Erdos1052Z11After1048573At493567Third (extendedCore)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private supported_eleven no_source_of_odd_period from Erdos1052Z11UniqueSource862117
open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903
open private W from Erdos1052Z11Without240283
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

/-- The enlarged core with the least further prime adjoined. -/
def core2704591 : Finset ℕ := insert 2704591 extendedCore

/-- The enlarged core on the branch with the closest source of 2704591. -/
def core5409181 : Finset ℕ := insert 5409181 core2704591

private theorem no_seed_of_odd_period {q a f d k : ℕ} (hq : 2 < q)
    (hOdd : Odd d) (hf : d < 2 ^ f) (hCert : squarePower q a f d = 1) : ¬ q ∣ a ^ k + 1 := by
  have hm := (squarePower_modEq q a f d hf).symm
  rw [hCert] at hm
  have period : (a : ZMod q) ^ d = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (a ^ d) 1 q).mpr hm
  apply no_source_of_odd_period period hOdd
  intro heq
  have ht : (1 : ZMod q) + 1 = 0 :=
    (congrArg (fun z : ZMod q => z + 1) heq.symm).trans (neg_add_cancel 1)
  rw [one_add_one_eq_two] at ht
  have hdiv := (ZMod.natCast_eq_zero_iff 2 q).mp ht
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hdiv)

private theorem squarePower_step {a f d d' x : ℕ}
    (hd : d / 2 = d') (h : squarePower 2704591 a f d' = x) :
    squarePower 2704591 a (f + 1) d = (x * x * (if d % 2 = 1 then a else 1)) % 2704591 := by
  rw [squarePower, hd, h]

private theorem period_two : squarePower 2704591 2 21 1352295 = 1 := by
  have h0 : squarePower 2704591 2 0 0 = 1 := by decide
  have h1 : squarePower 2704591 2 1 1 = 2 :=
    (squarePower_step (by decide) h0).trans (by decide)
  have h2 : squarePower 2704591 2 2 2 = 4 :=
    (squarePower_step (by decide) h1).trans (by decide)
  have h3 : squarePower 2704591 2 3 5 = 32 :=
    (squarePower_step (by decide) h2).trans (by decide)
  have h4 : squarePower 2704591 2 4 10 = 1024 :=
    (squarePower_step (by decide) h3).trans (by decide)
  have h5 : squarePower 2704591 2 5 20 = 1048576 :=
    (squarePower_step (by decide) h4).trans (by decide)
  have h6 : squarePower 2704591 2 6 41 = 1451182 :=
    (squarePower_step (by decide) h5).trans (by decide)
  have h7 : squarePower 2704591 2 7 82 = 2119565 :=
    (squarePower_step (by decide) h6).trans (by decide)
  have h8 : squarePower 2704591 2 8 165 = 495980 :=
    (squarePower_step (by decide) h7).trans (by decide)
  have h9 : squarePower 2704591 2 9 330 = 85995 :=
    (squarePower_step (by decide) h8).trans (by decide)
  have h10 : squarePower 2704591 2 10 660 = 788231 :=
    (squarePower_step (by decide) h9).trans (by decide)
  have h11 : squarePower 2704591 2 11 1320 = 1351068 :=
    (squarePower_step (by decide) h10).trans (by decide)
  have h12 : squarePower 2704591 2 12 2641 = 1661217 :=
    (squarePower_step (by decide) h11).trans (by decide)
  have h13 : squarePower 2704591 2 13 5282 = 1675875 :=
    (squarePower_step (by decide) h12).trans (by decide)
  have h14 : squarePower 2704591 2 14 10564 = 1537585 :=
    (squarePower_step (by decide) h13).trans (by decide)
  have h15 : squarePower 2704591 2 15 21129 = 1593608 :=
    (squarePower_step (by decide) h14).trans (by decide)
  have h16 : squarePower 2704591 2 16 42259 = 2404557 :=
    (squarePower_step (by decide) h15).trans (by decide)
  have h17 : squarePower 2704591 2 17 84518 = 794312 :=
    (squarePower_step (by decide) h16).trans (by decide)
  have h18 : squarePower 2704591 2 18 169036 = 1860273 :=
    (squarePower_step (by decide) h17).trans (by decide)
  have h19 : squarePower 2704591 2 19 338073 = 1692461 :=
    (squarePower_step (by decide) h18).trans (by decide)
  have h20 : squarePower 2704591 2 20 676147 = 44388 :=
    (squarePower_step (by decide) h19).trans (by decide)
  have h21 : squarePower 2704591 2 21 1352295 = 1 :=
    (squarePower_step (by decide) h20).trans (by decide)
  exact h21

private theorem period_eleven : squarePower 2704591 11 21 1352295 = 1 := by
  have h0 : squarePower 2704591 11 0 0 = 1 := by decide
  have h1 : squarePower 2704591 11 1 1 = 11 :=
    (squarePower_step (by decide) h0).trans (by decide)
  have h2 : squarePower 2704591 11 2 2 = 121 :=
    (squarePower_step (by decide) h1).trans (by decide)
  have h3 : squarePower 2704591 11 3 5 = 161051 :=
    (squarePower_step (by decide) h2).trans (by decide)
  have h4 : squarePower 2704591 11 4 10 = 396911 :=
    (squarePower_step (by decide) h3).trans (by decide)
  have h5 : squarePower 2704591 11 5 20 = 1325353 :=
    (squarePower_step (by decide) h4).trans (by decide)
  have h6 : squarePower 2704591 11 6 41 = 252589 :=
    (squarePower_step (by decide) h5).trans (by decide)
  have h7 : squarePower 2704591 11 7 82 = 2605822 :=
    (squarePower_step (by decide) h6).trans (by decide)
  have h8 : squarePower 2704591 11 8 165 = 1116455 :=
    (squarePower_step (by decide) h7).trans (by decide)
  have h9 : squarePower 2704591 11 9 330 = 1503673 :=
    (squarePower_step (by decide) h8).trans (by decide)
  have h10 : squarePower 2704591 11 10 660 = 2528702 :=
    (squarePower_step (by decide) h9).trans (by decide)
  have h11 : squarePower 2704591 11 11 1320 = 1828463 :=
    (squarePower_step (by decide) h10).trans (by decide)
  have h12 : squarePower 2704591 11 12 2641 = 2419183 :=
    (squarePower_step (by decide) h11).trans (by decide)
  have h13 : squarePower 2704591 11 13 5282 = 854726 :=
    (squarePower_step (by decide) h12).trans (by decide)
  have h14 : squarePower 2704591 11 14 10564 = 527929 :=
    (squarePower_step (by decide) h13).trans (by decide)
  have h15 : squarePower 2704591 11 15 21129 = 2077628 :=
    (squarePower_step (by decide) h14).trans (by decide)
  have h16 : squarePower 2704591 11 16 42259 = 572220 :=
    (squarePower_step (by decide) h15).trans (by decide)
  have h17 : squarePower 2704591 11 17 84518 = 1714394 :=
    (squarePower_step (by decide) h16).trans (by decide)
  have h18 : squarePower 2704591 11 18 169036 = 132761 :=
    (squarePower_step (by decide) h17).trans (by decide)
  have h19 : squarePower 2704591 11 19 338073 = 1708496 :=
    (squarePower_step (by decide) h18).trans (by decide)
  have h20 : squarePower 2704591 11 20 676147 = 2465370 :=
    (squarePower_step (by decide) h19).trans (by decide)
  have h21 : squarePower 2704591 11 21 1352295 = 1 :=
    (squarePower_step (by decide) h20).trans (by decide)
  exact h21

/-- The two seed factors have odd periods modulo 2704591, so its simple source exists and is unique. -/
theorem source_exists_unique {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hq : 2704591 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 2704591 ∣ p + 1 := by
  have prime2704591 := (hP 2704591 hq).1
  have hb : ¬ 2704591 ∣ 2 ^ m + 1 :=
    no_seed_of_odd_period (by decide) (by decide) (by decide) period_two
  have hr : ¬ 2704591 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm]
    exact no_seed_of_odd_period (by decide) (by decide) (by decide) period_eleven
  have hd : 2704591 ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
  have hd' := (prime2704591.dvd_mul.mp hd).resolve_left
    (fun h => (prime2704591.dvd_mul.mp h).elim hb hr)
  obtain ⟨p, hp, hs⟩ := (prime2704591.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hd'
  have F3 := (facts hP (supported_eleven (e := e)) E).2.2.1
  refine ⟨p, ⟨hp, hs⟩, ?_⟩
  intro r hr'
  exact F3 2704591 prime2704591 (by decide) (by decide) r hr'.1 p hp hr'.2 hs

/-- A source assigned to 2704591 is either 5409181 or at least 119002003. -/
theorem assigned_source2704591_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2704591 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2704591 ≤ q) :
    p = 5409181 ∨ 119002003 ≤ p := by
  have h := smooth_source_cases (N := 22)
    (witness := fun k => if k = 4 then 7 else if k = 16 then 11 else 3)
    (exceptions := {5409181}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

/-- In the nearest-source branch, all other simple primes are at least 12769606. -/
theorem further_prime_ge_of_5409181 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core2704591 ⊆ P) (h5409181 : 5409181 ∈ P) :
    ∀ p ∈ P, p ∉ core5409181 → 12769606 ≤ p := by
  intro p hp hOut
  exact lower_bound_of_extension hP E (Finset.insert_subset h5409181 hC)
    (N := 12769606) (by decide +kernel) hp hOut

/-- The nearest-source branch omits both exceptional leaves and the near source of 5409181. -/
theorem excluded_primes_of_5409181 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core2704591 ⊆ P) (h5409181 : 5409181 ∈ P) :
    7496191 ∉ P ∧ 10307263 ∉ P ∧ 10818361 ∉ P := by
  have hLow := further_prime_ge_of_5409181 hP E hC h5409181
  exact ⟨fun h => (by decide : ¬ 12769606 ≤ 7496191) (hLow _ h (by decide)),
    fun h => (by decide : ¬ 12769606 ≤ 10307263) (hLow _ h (by decide)),
    fun h => (by decide : ¬ 12769606 ≤ 10818361) (hLow _ h (by decide))⟩

end OMA.Erdos1052Z11SourceAfter2704591
