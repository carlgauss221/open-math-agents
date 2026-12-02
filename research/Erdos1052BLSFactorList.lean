import Erdos1052BLSRemainderPrime

namespace OMA.Erdos1052BLSFactorList

open OMA.Erdos1052BLSRemainderPrime (prime_of_bls_remainder)

/-- The remainder criterion with a list of certified factors and a shared base. -/
theorem prime_of_bls_factor_list {n : ℕ} (a : ZMod n) (factors : List (ℕ × ℕ))
    (hn : 2 ≤ n)
    (hF : (factors.map fun r => r.1 ^ r.2).prod ∣ n - 1)
    (hSize : let F := (factors.map fun r => r.1 ^ r.2).prod
      n < F ^ 2 * (F - 1))
    (hGap : let F := (factors.map fun r => r.1 ^ r.2).prod
      let R := (n - 1) / F
      4 * (R / F) < 2 * (R % F) - 1)
    (hPrime : ∀ r ∈ factors, r.1.Prime)
    (hOne : a ^ (n - 1) = 1)
    (hUnit : ∀ r ∈ factors, IsUnit (a ^ ((n - 1) / r.1) - 1)) : n.Prime := by
  refine prime_of_bls_remainder hn hF hSize hGap ?_
  intro q hq hDvd
  obtain ⟨x, hx, hPowerDvd⟩ := (Prime.dvd_prod_iff hq.prime).mp hDvd
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  have hEq := (Nat.prime_dvd_prime_iff_eq hq (hPrime r hr)).mp
    (hq.dvd_of_dvd_pow hPowerDvd)
  exact ⟨a, hOne, hEq.symm ▸ hUnit r hr⟩

#print axioms prime_of_bls_factor_list

end OMA.Erdos1052BLSFactorList
