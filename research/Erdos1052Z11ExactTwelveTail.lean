import Erdos1052Z11ExactBalanceValuations
import Mathlib.Data.Finset.Max

namespace OMA.Erdos1052Z11ExactTwelveTail

open scoped BigOperators
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)

/-- A finite set of three natural numbers has a strictly increasing enumeration. -/
theorem ordered_triple_of_card_three {T : Finset ℕ} (hT : T.card = 3) :
    ∃ x y z : ℕ, x < y ∧ y < z ∧ T = {x, y, z} := by
  have hNonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  let x := T.min' hNonempty
  have hx : x ∈ T := T.min'_mem hNonempty
  have hErase : (T.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hT]
  have hEraseNonempty : (T.erase x).Nonempty := Finset.card_pos.mp (by omega)
  let y := (T.erase x).min' hEraseNonempty
  have hy : y ∈ T.erase x := (T.erase x).min'_mem hEraseNonempty
  have hSingle : ((T.erase x).erase y).card = 1 := by rw [Finset.card_erase_of_mem hy, hErase]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hSingle
  have hzMem : z ∈ (T.erase x).erase y := hz ▸ Finset.mem_singleton_self z
  obtain ⟨hyx, hyT⟩ := Finset.mem_erase.mp hy
  obtain ⟨hzy, hzErase⟩ := Finset.mem_erase.mp hzMem
  refine ⟨x, y, z, lt_of_le_of_ne (T.min'_le y hyT) hyx.symm,
    lt_of_le_of_ne ((T.erase x).min'_le z hzErase) hzy.symm, ?_⟩
  calc
    T = insert x (T.erase x) := (Finset.insert_erase hx).symm
    _ = insert x (insert y ((T.erase x).erase y)) := congrArg (insert x) (Finset.insert_erase hy).symm
    _ = {x, y, z} := by rw [hz]

/-- Split the binary valuation into the prefix and the three remaining successors. -/
theorem binary_valuation_of_three_tail {m e x y z : ℕ} {P D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hD : D ⊆ P)
    (hTail : P \ D = {x, y, z}) (hxy : x < y) (hyz : y < z)
    (hZVal : padicValNat 2 (z + 1) = 1) :
    m = (∑ p ∈ D, padicValNat 2 (p + 1)) + padicValNat 2 (x + 1) + padicValNat 2 (y + 1) + 1 := by
  have hxOut : x ∉ ({y, z} : Finset ℕ) := by simp [hxy.ne, (hxy.trans hyz).ne]
  have hyOut : y ∉ ({z} : Finset ℕ) := by simpa using hyz.ne
  calc
    m = (∏ p ∈ P, (p + 1)).factorization 2 := ((exact_of_balance hP E hm4 he4).1).symm
    _ = ∑ p ∈ P, padicValNat 2 (p + 1) := by
      simpa only [Nat.factorization_def _ Nat.prime_two] using
        (show (∏ p ∈ P, (p + 1)).factorization 2 = ∑ p ∈ P, (p + 1).factorization 2 from
          Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p))
    _ = _ := by
      rw [← Finset.sum_sdiff hD, hTail, Finset.sum_insert hxOut, Finset.sum_insert hyOut,
        Finset.sum_singleton, hZVal]
      ac_rfl

end OMA.Erdos1052Z11ExactTwelveTail
