import Erdos1052Z11SupportedSieveAfterCore36
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DivisorsAfterSmall1289301463Source

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11AfterMissing1714871047 (coreThroughTwelfth ordered_divisors_and_cutoff)
open OMA.Erdos1052Z11UniqueSourcesAtCore33 (coreWithSmall1289301463Source)
open OMA.Erdos1052Z11DivisorsAfterCore33 (coreThroughTwelfth_primes)
open OMA.Erdos1052Z11SupportedSieveAfterCore36 (closePrimes interval_cases_of_balance)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)
open private prime16240345087 prime27437936767 from Erdos1052Z11DivisorsAfterCore33
open private prime165030587263 from Erdos1052Z11UniqueSourcesAtCore33
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private W from Erdos1052Z11Without240283
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem factors_in_core_of_lt_twice_floor {m e p L : ℕ} {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hFloor : ∀ q ∈ P, q ∉ S → L ≤ q) (hp : p ∈ P) (hHi : p + 1 < 2 * L) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ S := by
  intro c hc hc2 hc11 hd
  by_contra hOut
  have hcP := (facts hP (supported_eleven (e := e)) E).1 c hc hc2
    (by simpa using hc11) p hp hd
  have hTwice := Nat.mul_le_mul_left 2 (hFloor c hcP hOut)
  exact (not_le_of_gt hHi) (hTwice.trans (two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hd))

/-- The product bound permits two successive interval sieves with the same support. -/
theorem floor_and_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWithSmall1289301463Source ⊆ P) :
    (∀ p ∈ P, p ∉ coreWithSmall1289301463Source → 1965081755647 ≤ p) ∧
    (∀ p ∈ P, p ∉ coreWithSmall1289301463Source → p ≤ 3930163511292 → p ∈ closePrimes) := by
  have hInitial (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWithSmall1289301463Source) :
      946965165806 ≤ p :=
    lower_bound_of_extension hP E hCore (by decide +kernel) hp hout
  have hFirst (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWithSmall1289301463Source) :
      1893930331611 ≤ p := by
    by_contra h
    have hHi : p ≤ 1893930331610 := Nat.le_of_lt_succ (lt_of_not_ge h)
    have hFac := factors_in_core_of_lt_twice_floor hP E hInitial hp
      ((Nat.succ_le_succ hHi).trans_lt (by decide : 1893930331611 < 2 * 946965165806))
    have hpCase := interval_cases_of_balance hP E hm4 he4 hCore hp hout hFac
      (hInitial p hp hout) (hHi.trans (by decide))
    exact h ((by decide : ∀ q ∈ closePrimes, 1893930331611 ≤ q) p hpCase)
  have hFloor (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWithSmall1289301463Source) :
      1965081755647 ≤ p := by
    by_contra h
    have hHi : p ≤ 1965081755646 := Nat.le_of_lt_succ (lt_of_not_ge h)
    have hFac := factors_in_core_of_lt_twice_floor hP E hFirst hp
      ((Nat.succ_le_succ hHi).trans_lt (by decide : 1965081755647 < 2 * 1893930331611))
    have hpCase := interval_cases_of_balance hP E hm4 he4 hCore hp hout hFac
      (hInitial p hp hout) (hHi.trans (by decide))
    exact h ((by decide : ∀ q ∈ closePrimes, 1965081755647 ≤ q) p hpCase)
  refine ⟨hFloor, ?_⟩
  intro p hp hout hHi
  have hFac := factors_in_core_of_lt_twice_floor hP E hFloor hp
    ((Nat.succ_le_succ hHi).trans_lt (by decide : 3930163511293 < 2 * 1965081755647))
  exact interval_cases_of_balance hP E hm4 he4 hCore hp hout hFac (hInitial p hp hout) hHi

/-- The listed lower bounds come from the product after adjoining each ordered pair. -/
def pairCutoffs : Finset (ℕ × ℕ × ℕ) :=
  {(1965081755647, 2078764168447, 15136533752146),
   (1965081755647, 2414538435583, 7520915139636),
   (1965081755647, 2697800418367, 5667391102328),
   (2078764168447, 2414538435583, 6219208197932),
   (2078764168447, 2697800418367, 4895297873237),
   (2414538435583, 2697800418367, 3687657202172)}

/-- Every triple among the four close candidates exceeds abundance two. -/
theorem no_three_of_balance {m e a b c : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWithSmall1289301463Source ⊆ P)
    (ha : a ∈ closePrimes) (hb : b ∈ closePrimes) (hc : c ∈ closePrimes)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (haP : a ∈ P) (hbP : b ∈ P) (hcP : c ∈ P) :
    False := by
  have hCap : ∀ a ∈ closePrimes, ∀ b ∈ closePrimes, ∀ c ∈ closePrimes,
      a ≠ b → a ≠ c → b ≠ c →
      (2 : ℚ) ≤ ∏ p ∈ insert a (insert b (insert c coreWithSmall1289301463Source)), W p := by
    decide +kernel
  exact lower_kill hP (by decide : Nat.Prime 11) E
    (Finset.insert_subset haP (Finset.insert_subset hbP (Finset.insert_subset hcP hCore)))
    (hCap a ha b hb c hc hab hac hbc)

/-- The product floor for each pair and the exclusion of a third prime in the same interval. -/
theorem further_ge_after_pair_of_balance {m e a b N p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWithSmall1289301463Source ⊆ P)
    (hPair : (a, b, N) ∈ pairCutoffs) (haP : a ∈ P) (hbP : b ∈ P)
    (hp : p ∈ P) (hout : p ∉ insert a (insert b coreWithSmall1289301463Source)) :
    max N 3930163511293 ≤ p := by
  have hCap : ∀ t ∈ pairCutoffs,
      (2 : ℚ) ≤ W (t.2.2 - 1) * ∏ p ∈ insert t.1 (insert t.2.1 coreWithSmall1289301463Source), W p := by
    decide +kernel
  refine max_le (lower_bound_of_extension hP E
    (Finset.insert_subset haP (Finset.insert_subset hbP hCore)) (hCap (a, b, N) hPair) hp hout) ?_
  by_contra h
  have hHi : p ≤ 3930163511292 := Nat.le_of_lt_succ (lt_of_not_ge h)
  have hpCase := (floor_and_cases_of_balance hP E hm4 he4 hCore).2 p hp
    (fun hc => hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc))) hHi
  have hPairs : ∀ t ∈ pairCutoffs, t.1 ∈ closePrimes ∧ t.2.1 ∈ closePrimes ∧ t.1 ≠ t.2.1 := by decide
  obtain ⟨ha, hb, hab⟩ := hPairs (a, b, N) hPair
  have hap : a ≠ p := fun h => hout (Finset.mem_insert.mpr (Or.inl h.symm))
  have hbp : b ≠ p := fun h => hout (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h.symm)))
  exact no_three_of_balance hP E hCore ha hb hpCase hab hap hbp haP hbP hp

private theorem prime1965081755647 : (1965081755647 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 41) (by decide)
    [2, 3, 3, 23, 71, 241, 457, 607] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime79701103 : (79701103 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 27) (by decide)
    [2, 3, 3, 13, 43, 89, 89] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime2078764168447 : (2078764168447 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 41) (by decide)
    [2, 3, 3, 3, 3, 7, 23, 79701103] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime79701103 | norm_num

private theorem prime2414538435583 : (2414538435583 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide)
    [2, 3, 3, 3, 7, 13, 13, 127, 297613] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime13788629 : (13788629 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide)
    [2, 2, 7, 41, 12011] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime2697800418367 : (2697800418367 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide)
    [2, 3, 32609, 13788629] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | exact prime13788629 | norm_num

private theorem closePrimes_prime (p : ℕ) (hp : p ∈ closePrimes) :
    p.Prime ∧ p ≠ 2 ∧ p ≠ 11 := by
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨prime1965081755647, by decide, by decide⟩
  · exact ⟨prime2078764168447, by decide, by decide⟩
  · exact ⟨prime2414538435583, by decide, by decide⟩
  · exact ⟨prime2697800418367, by decide, by decide⟩

/-- The refined floor, finite interval, and every pair cutoff, on the divisors of n. -/
theorem floor_cases_and_pairs {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1714 : ¬ 1714871047 ∣ n) (h1624 : 16240345087 ∣ n) (h2743 : 27437936767 ∣ n)
    (h165 : 165030587263 ∣ n) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWithSmall1289301463Source →
      1965081755647 ≤ p ∧ (p ≤ 3930163511292 → p ∈ closePrimes)) ∧
    (∀ a ∈ closePrimes, ∀ b ∈ closePrimes, ∀ c ∈ closePrimes,
      a ≠ b → a ≠ c → b ≠ c → a ∣ n → b ∣ n → c ∣ n → False) ∧
    (∀ a b N : ℕ, (a, b, N) ∈ pairCutoffs → a ∣ n → b ∣ n →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n →
      p ∉ insert a (insert b coreWithSmall1289301463Source) → max N 3930163511293 ≤ p) := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  obtain ⟨h738, _, _, _⟩ := fourth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  have hD33 := (ordered_divisors_and_cutoff h hS hm4 he4 hD h779 h870 h453 hThird hNo1714).2.1
  have hCore33 : coreThroughTwelfth ⊆ P := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11⟩ := coreThroughTwelfth_primes h738 hq
    exact hmem hqPrime hq2 hq11 (hD33 q hq)
  have hCore : coreWithSmall1289301463Source ⊆ P :=
    Finset.insert_subset (hmem prime165030587263 (by decide) (by decide) h165)
      (Finset.insert_subset (hmem prime27437936767 (by decide) (by decide) h2743)
        (Finset.insert_subset (hmem prime16240345087 (by decide) (by decide) h1624) hCore33))
  have hClose {q : ℕ} (hq : q ∈ closePrimes) (hd : q ∣ n) : q ∈ P := by
    obtain ⟨hqp, hq2, hq11⟩ := closePrimes_prime q hq
    exact hmem hqp hq2 hq11 hd
  obtain ⟨hFloor, hCases⟩ := floor_and_cases_of_balance hP E hm4 he4 hCore
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp2 hp11 hd hout
    have hpP := hmem hp hp2 hp11 hd
    exact ⟨hFloor p hpP hout, hCases p hpP hout⟩
  · intro a ha b hb c hc hab hac hbc had hbd hcd
    exact no_three_of_balance hP E hCore ha hb hc hab hac hbc
      (hClose ha had) (hClose hb hbd) (hClose hc hcd)
  · intro a b N hPair had hbd p hp hp2 hp11 hd hout
    have hPairs : ∀ t ∈ pairCutoffs, t.1 ∈ closePrimes ∧ t.2.1 ∈ closePrimes := by decide
    obtain ⟨ha, hb⟩ := hPairs (a, b, N) hPair
    exact further_ge_after_pair_of_balance hP E hm4 he4 hCore hPair
      (hClose ha had) (hClose hb hbd) (hmem hp hp2 hp11 hd) hout

end OMA.Erdos1052Z11DivisorsAfterSmall1289301463Source
