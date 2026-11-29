import Erdos1052Z11ExactBalanceValuations
import Erdos1052Z11Core43ValuationCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ValuationResiduesAfterCore43

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11DivisorsAfter16630113370111 (core_subset_of_conditions)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners coreWithSmallestPair)
open OMA.Erdos1052Z11Core43ValuationCertificates (valuation_certificates)
open OMA.Erdos1052Z11ExactBalanceValuations (outside_residues_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private prime237406436816383 from Erdos1052Z11DivisorsAfter16630113370111
open private prime599713149831883 from Erdos1052Z11DivisorsAfterCore40
open private prime28770761984442367 prime57541523965341613 prime57541523968855453
  from Erdos1052Z11DivisorsAfterCore41

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The exterior successor product must supply these valuations modulo four. -/
theorem residues_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hCore : coreWithSmallestPair b ⊆ P) :
    (∏ p ∈ P \ coreWithSmallestPair b, (p + 1)).factorization 2 % 4 = 1 ∧
    (∏ p ∈ P \ coreWithSmallestPair b, (p + 1)).factorization 11 % 4 =
      (if b = 57541523965341613 then 3 else 1) := by
  obtain ⟨h2, h11⟩ := outside_residues_of_balance hP E hm4 he4 hCore
  obtain ⟨hCore2, hCore11⟩ := valuation_certificates hb
  rw [hCore2] at h2
  rw [hCore11] at h11
  exact ⟨h2, h11.trans (by split_ifs <;> decide)⟩

/-- Directly on n, the exterior product supplies the residues and at least one 11-adic factor. -/
theorem residues_and_eleven_divisor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1714 : ¬ 1714871047 ∣ n)
    (h1624 : 16240345087 ∣ n) (h2743 : 27437936767 ∣ n) (h165 : 165030587263 ∣ n)
    (h1965 : 1965081755647 ∣ n) (h2078 : 2078764168447 ∣ n) (h1663 : 16630113370111 ∣ n)
    (h237 : 237406436816383 ∣ n) (h599 : 599713149831883 ∣ n) (h2877 : 28770761984442367 ∣ n)
    (hb : b ∈ partners) (hbD : b ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := P \ coreWithSmallestPair b
    (∏ p ∈ D, (p + 1)).factorization 2 % 4 = 1 ∧
    (∏ p ∈ D, (p + 1)).factorization 11 % 4 = (if b = 57541523965341613 then 3 else 1) ∧
    11 ^ (if b = 57541523965341613 then 3 else 1) ∣ ∏ p ∈ D, (p + 1) ∧
    ∃ p ∈ D, 11 ∣ p + 1 := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := P \ coreWithSmallestPair b
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hPartner : b ∈ P := by
    have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
      simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
    rcases hbCases with rfl | rfl
    · exact hmem prime57541523965341613 (by decide) (by decide) hbD
    · exact hmem prime57541523968855453 (by decide) (by decide) hbD
  have hCore : coreWithSmallestPair b ⊆ P :=
    Finset.insert_subset hPartner
      (Finset.insert_subset (hmem prime28770761984442367 (by decide) (by decide) h2877)
        (Finset.insert_subset (hmem prime599713149831883 (by decide) (by decide) h599)
          (Finset.insert_subset (hmem prime237406436816383 (by decide) (by decide) h237)
            (core_subset_of_conditions h hS hm4 he4 hD h779 h870 h453 hThird hNo1714
              h1624 h2743 h165 h1965 h2078 h1663))))
  obtain ⟨h2, h11⟩ := residues_of_balance hP E hm4 he4 hb hCore
  have h11D : (∏ p ∈ D, (p + 1)).factorization 11 % 4 =
      (if b = 57541523965341613 then 3 else 1) := h11
  have hPrime : Nat.Prime 11 := by decide
  have hPos : (∏ p ∈ D, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hLower := h11D ▸ Nat.mod_le ((∏ p ∈ D, (p + 1)).factorization 11) 4
  have hPower := (hPrime.pow_dvd_iff_le_factorization hPos).mpr hLower
  have hPositive : 1 ≤ (if b = 57541523965341613 then 3 else 1) := by split_ifs <;> decide
  have hDvd := (hPrime.dvd_iff_one_le_factorization hPos).mpr (hPositive.trans hLower)
  refine ⟨h2, h11D, hPower, ?_⟩
  exact (hPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hDvd

end OMA.Erdos1052Z11ValuationResiduesAfterCore43
