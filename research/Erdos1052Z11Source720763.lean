import Erdos1052Z11SmallSourceCutoffs

namespace OMA.Erdos1052Z11Source720763

open OMA.Erdos1052Z11At166237Bounds (twice_dvd)

private def factorForCofactor (k : ℕ) : ℕ :=
  (#[0, 5, 3, 227, 7, 3, 5, 43, 3, 659] : Array ℕ).getD k 0

private theorem checkedProperDivisors : ∀ k : Fin 10, 0 < (k : ℕ) →
    1 < factorForCofactor k ∧ factorForCofactor k < 1441526 * (k : ℕ) - 1 ∧
      factorForCofactor k ∣ 1441526 * (k : ℕ) - 1 := by decide +kernel

/-- Every odd prime whose successor is divisible by 720763 is at least 14415259. -/
theorem source720763_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 720763 ∣ p + 1) :
    14415259 ≤ p := by
  by_contra! hlo
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 (by decide) hd
  have heq : p + 1 = 1441526 * k := hk
  have hk0 : 0 < k := by omega
  have hfactor := checkedProperDivisors ⟨k, by omega⟩ hk0
  change 1 < factorForCofactor k ∧ factorForCofactor k < 1441526 * k - 1 ∧
    factorForCofactor k ∣ 1441526 * k - 1 at hfactor
  rw [← heq, Nat.add_sub_cancel] at hfactor
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 hp

end OMA.Erdos1052Z11Source720763
