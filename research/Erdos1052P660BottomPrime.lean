import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

namespace OMA.Erdos1052P660BottomPrime

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem base_prime_p660 : Nat.Prime 1105290351402646921 := by
  refine lucas_primality 1105290351402646921 (13 : ZMod 1105290351402646921) ?_ ?_
  · change (13 : ZMod 1105290351402646921) ^ (1105290351402646920 : ℕ) = 1
    reduce_mod_char
  · intro q hq hqd
    have hm : 1105290351402646921 - 1 = ([2, 2, 2, 3, 5, 7, 47, 2236733, 12516563] : List ℕ).prod := by decide +kernel
    rw [hm] at hqd
    obtain ⟨d, hd, hqd⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    have hdprime : d.Prime := by
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hqdEq := (Nat.prime_dvd_prime_iff_eq hq hdprime).mp hqd
    subst q
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 1105290351402646921) ^ (552645175701323460 : ℕ) ≠ 1
      have h : (13 : ZMod 1105290351402646921) ^ (552645175701323460 : ℕ) = 1105290351402646920 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (13 : ZMod 1105290351402646921) ^ (552645175701323460 : ℕ) ≠ 1
      have h : (13 : ZMod 1105290351402646921) ^ (552645175701323460 : ℕ) = 1105290351402646920 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (13 : ZMod 1105290351402646921) ^ (552645175701323460 : ℕ) ≠ 1
      have h : (13 : ZMod 1105290351402646921) ^ (552645175701323460 : ℕ) = 1105290351402646920 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (13 : ZMod 1105290351402646921) ^ (368430117134215640 : ℕ) ≠ 1
      have h : (13 : ZMod 1105290351402646921) ^ (368430117134215640 : ℕ) = 238885272545873666 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (13 : ZMod 1105290351402646921) ^ (221058070280529384 : ℕ) ≠ 1
      have h : (13 : ZMod 1105290351402646921) ^ (221058070280529384 : ℕ) = 189383096646388538 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (13 : ZMod 1105290351402646921) ^ (157898621628949560 : ℕ) ≠ 1
      have h : (13 : ZMod 1105290351402646921) ^ (157898621628949560 : ℕ) = 186776656941122418 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (13 : ZMod 1105290351402646921) ^ (23516815987290360 : ℕ) ≠ 1
      have h : (13 : ZMod 1105290351402646921) ^ (23516815987290360 : ℕ) = 1097889590643151266 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (13 : ZMod 1105290351402646921) ^ (494153907240 : ℕ) ≠ 1
      have h : (13 : ZMod 1105290351402646921) ^ (494153907240 : ℕ) = 994122982092690279 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (13 : ZMod 1105290351402646921) ^ (88306218840 : ℕ) ≠ 1
      have h : (13 : ZMod 1105290351402646921) ^ (88306218840 : ℕ) = 887488077891075622 := by reduce_mod_char
      rw [h]
      decide +kernel

#print axioms base_prime_p660

end OMA.Erdos1052P660BottomPrime
