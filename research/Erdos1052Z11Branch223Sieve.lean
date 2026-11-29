import Erdos1052H2Z229

namespace OMA.Erdos1052Z11Branch223Sieve

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Envelope for a successor below 1784 supported on 2, 11, and unused core primes. -/
def successorEnvelope : ℕ := 2 ^ 10 * 11 ^ 3 * 43 * 127 * 223 * 241 * 967

/-- Envelope for the cofactor after removing 2 and 127. -/
def supplierEnvelope : ℕ := 2 ^ 10 * 11 ^ 3 * 43 * 223 * 241 * 967

private def core : List ℕ := [3, 5, 7, 31, 43, 61, 127, 223, 241, 967]

private def witnesses : ℕ → ℕ → ℕ
  | 1, 11 => 2
  | 1, 16 => 3
  | 1, 22 => 3
  | 1, 43 => 2
  | 1, 64 => 3
  | 1, 86 => 5
  | 1, 88 => 3
  | 1, 121 => 2
  | 1, 127 => 2
  | 1, 172 => 3
  | 1, 176 => 5
  | 1, 223 => 2
  | 1, 241 => 2
  | 1, 254 => 11
  | 1, 256 => 3
  | 1, 344 => 7
  | 1, 352 => 3
  | 1, 446 => 5
  | 1, 473 => 2
  | 1, 482 => 13
  | 1, 484 => 3
  | 1, 508 => 3
  | 1, 512 => 7
  | 1, 688 => 3
  | 1, 704 => 19
  | 1, 892 => 3
  | 1, 946 => 3
  | 1, 964 => 3
  | 1, 967 => 2
  | 1, 1016 => 5
  | 1, 1024 => 3
  | 1, 1331 => 2
  | 1, 1376 => 5
  | 1, 1397 => 2
  | 1, 1408 => 3
  | 254, 1 => 11
  | 254, 2 => 3
  | 254, 4 => 5
  | 254, 8 => 3
  | 254, 11 => 3
  | 254, 16 => 17
  | 254, 22 => 37
  | 254, 32 => 3
  | 254, 43 => 67
  | 254, 44 => 3
  | 254, 64 => 5
  | 254, 86 => 3
  | 254, 88 => 7
  | 254, 121 => 73
  | 254, 128 => 3
  | 254, 172 => 7
  | 254, 176 => 3
  | 254, 223 => 13
  | 254, 241 => 41
  | 254, 242 => 3
  | 254, 256 => 7
  | 254, 344 => 3
  | 254, 352 => 29
  | 254, 446 => 3
  | 254, 473 => 3
  | 254, 482 => 3
  | 254, 484 => 5
  | 254, 512 => 3
  | 254, 688 => 37
  | 254, 704 => 3
  | 254, 892 => 11
  | 254, 964 => 5
  | 254, 967 => 23
  | 254, 968 => 3
  | 254, 1024 => 5
  | 254, 1331 => 3
  | 254, 1376 => 3
  | 254, 1408 => 43
  | _, _ => 0

private def validCell (envelope scale : ℕ) (exceptions : List ℕ) (k : Fin 1784) : Bool :=
  let p := scale * (k : ℕ) - 1
  if (k : ℕ) ∣ envelope ∧ 2 ≤ p ∧ p ∉ exceptions then
    let d := witnesses scale k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified_successors :
    (List.finRange 1784).all (validCell successorEnvelope 1 core) = true := by decide +kernel

private theorem verified_suppliers :
    (List.finRange 1784).all (validCell supplierEnvelope 254 [240283]) = true := by decide +kernel

private theorem exclude_cell {envelope scale : ℕ} {exceptions : List ℕ} (k : Fin 1784)
    (certificate : (List.finRange 1784).all (validCell envelope scale exceptions) = true)
    (hdiv : (k : ℕ) ∣ envelope) (hprime : (scale * (k : ℕ) - 1).Prime) :
    scale * (k : ℕ) - 1 ∈ exceptions := by
  by_contra hne
  have hcell := List.all_eq_true.mp certificate k (by simp)
  have hcond : (k : ℕ) ∣ envelope ∧ 2 ≤ scale * (k : ℕ) - 1 ∧
      scale * (k : ℕ) - 1 ∉ exceptions := ⟨hdiv, hprime.two_le, hne⟩
  have hdv := of_decide_eq_true (by simpa only [validCell, if_pos hcond] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hdv.2.2 hdv.1 hdv.2.1 hprime

theorem prime_below_1783_of_supported_successor {p : ℕ} (hp : p.Prime) (hlo : p < 1783)
    (hd : p + 1 ∣ successorEnvelope) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 31 ∨ p = 43 ∨ p = 61 ∨
      p = 127 ∨ p = 223 ∨ p = 241 ∨ p = 967 := by
  let k : Fin 1784 := ⟨p + 1, by omega⟩
  have heq : 1 * (k : ℕ) - 1 = p := by dsimp [k]; omega
  have hmem := exclude_cell k verified_successors hd (heq.symm ▸ hp)
  rw [heq] at hmem
  simpa [core] using hmem

theorem supplier_127_below_452881_of_supported_cofactor {p k : ℕ}
    (hp : p.Prime) (hlo : p < 452881) (heq : p + 1 = 254 * k)
    (hd : k ∣ supplierEnvelope) : p = 240283 := by
  let ki : Fin 1784 := ⟨k, by omega⟩
  have hp' : 254 * (ki : ℕ) - 1 = p := by dsimp [ki]; omega
  have hmem := exclude_cell ki verified_suppliers hd (hp'.symm ▸ hp)
  simpa [hp'] using hmem

end OMA.Erdos1052Z11Branch223Sieve
