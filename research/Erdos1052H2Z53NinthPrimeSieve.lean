import Erdos1052H2Z53After304899883

namespace OMA.Erdos1052Z53With421.Branch6781

/-- The possible ninth simple primes from the bounded successor shapes. -/
def ninthCandidates : Finset ℕ :=
  {1073733343, 1210948663, 2147483647, 5779718143, 11781799807, 14220685183, 14227051183}

/-- The possible single source factors of the successor, apart from 2 and 53.
    The factor 1 represents the case with no other source factor. -/
def ninthSource : Fin 8 → ℕ := ![1, 53887, 176383, 430783, 16777183, 33554167, 92045311, 111099103]

/-- A lower bound for a simple prime with the indicated source factor. -/
def ninthSourceFloor : Fin 8 → ℕ :=
  ![304899884, 1210948663, 5779718143, 4748951791, 14227051183,
    1073733343, 11781799807, 14220685183]

private def ninthDivisorTable : Fin 8 → Fin 7 → Array ℕ := ![
  ![#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 233, 3, 0, 3, 7, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 11, 3, 47, 3, 7], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 577, 3, 41, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 3, 14197, 3, 43], #[0, 0, 0, 0, 0, 0, 3, 7, 3, 7841, 3, 5743], #[0, 3, 7, 3, 70621, 3], #[]],
  ![#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 1021, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 3, 5], #[0, 0, 0, 0, 3, 5, 3], #[0, 3], #[], #[], #[]],
  ![#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5], #[0, 0, 0, 0, 3, 82307], #[], #[], #[], #[]],
  ![#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 37], #[0, 0, 0, 0, 0, 0, 0, 0, 79, 3], #[0, 0, 3, 5], #[], #[], #[], #[]],
  ![#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3], #[], #[], #[], #[], #[], #[]],
  ![#[0, 0, 0, 0, 0, 0, 3, 5, 3, 17], #[0, 3, 13, 3], #[], #[], #[], #[], #[]],
  ![#[], #[], #[], #[], #[], #[], #[]],
  ![#[], #[], #[], #[], #[], #[], #[]]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem checked_ninth_candidate (a : Fin 8) (j : Fin 7) :
    ∀ i : Fin 35, 0 < (i : ℕ) →
      let p := (2 ^ (i : ℕ) * 53 ^ (j : ℕ)) * ninthSource a - 1
      let d := (ninthDivisorTable a j).getD i 0
      ninthSourceFloor a ≤ p → p < 17179869184 →
      p ∈ ninthCandidates ∨ (1 < d ∧ d < p ∧ d ∣ p) := by
  fin_cases a <;> fin_cases j <;> decide +kernel

/-- All prime values in the bounded one-source successor shapes are in the list. -/
theorem ninth_prime_of_one_source_shape {p k j : ℕ} (a : Fin 8)
    (hp : p.Prime) (hcut : p < 17179869184) (hk : 0 < k)
    (hFloor : ninthSourceFloor a ≤ p)
    (hshape : p + 1 = (2 ^ k * 53 ^ j) * ninthSource a) :
    p ∈ ninthCandidates := by
  have haPos : 0 < ninthSource a := (show ∀ a : Fin 8, 0 < ninthSource a by decide +kernel) a
  have hProd : 2 ^ k * 53 ^ j ≤ p + 1 := by
    rw [hshape]
    exact Nat.le_mul_of_pos_right _ haPos
  have hPow2 : 2 ^ k ≤ p + 1 :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (53 : ℕ) ^ j)).trans hProd
  have hPow53 : 53 ^ j ≤ p + 1 :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2 : ℕ) ^ k)).trans hProd
  have hiLim : k < 35 := by
    by_contra! hi
    have he := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi).trans hPow2
    have hbound : 34359738368 ≤ p + 1 := he
    omega
  have hjLim : j < 7 := by
    by_contra! hj
    have he := (Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj).trans hPow53
    have hbound : 1174711139837 ≤ p + 1 := he
    omega
  have hpEq : p = (2 ^ k * 53 ^ j) * ninthSource a - 1 := by rw [← hshape, Nat.add_sub_cancel]
  rcases checked_ninth_candidate a ⟨j, hjLim⟩ ⟨k, hiLim⟩ hk (hpEq ▸ hFloor) (hpEq ▸ hcut) with pm | ⟨d1,d2,dd⟩
  · exact hpEq.symm ▸ pm
  · exact (Nat.not_prime_of_dvd_of_lt dd d1 d2 (hpEq ▸ hp)).elim

end OMA.Erdos1052Z53With421.Branch6781
