import Erdos1052Z11WeightedExteriorAfterCore45

namespace OMA.Erdos1052Z11ElevenSmallFactor

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)

/-- A small divisor of the eleven term, coprime to 22, has a prime factor in the core. -/
theorem small_eleven_divisor_has_core_factor {m e b d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hd : 1 < d) (hdSmall : d < 25364273089539473407)
    (hd2 : ¬ 2 ∣ d) (hd11 : ¬ 11 ∣ d) (hdSeed : d ∣ 11 ^ e + 1) :
    ∃ p ∈ coreWith2179742219647188991 b, p.Prime ∧ p ∣ d := by
  obtain ⟨p,hpPrime,hpDvd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    exact hd2 hpDvd
  have hp11 : p ≠ 11 := by
    intro h
    subst p
    exact hd11 hpDvd
  have hK (r : ℕ) (hr : r.Prime) (hrDvd : r ∣ 11 ^ e) : r ∈ ({11} : Finset ℕ) :=
    Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hrDvd))
  obtain ⟨_,_,_,_,_,_,seed,_⟩ := facts hP hK E
  have hpSeed : p ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm]
    exact hpDvd.trans hdSeed
  have hpP := seed p hpPrime hp2 (by simpa only [Finset.mem_singleton] using hp11) hpSeed
  have hpSmall := (Nat.le_of_dvd (by omega : 0 < d) hpDvd).trans_lt hdSmall
  have hpCore : p ∈ coreWith2179742219647188991 b := by
    by_contra hpOut
    exact (not_lt_of_ge (floor_and_cases_of_balance hP E hm4 he4 hb hCore p hpP hpOut).1)
      hpSmall
  exact ⟨p,hpCore,hpPrime,hpDvd⟩

end OMA.Erdos1052Z11ElevenSmallFactor
