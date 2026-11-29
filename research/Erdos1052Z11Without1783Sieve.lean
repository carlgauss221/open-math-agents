import Erdos1052Z11Branch223Support

namespace OMA.Erdos1052Z11Without1783

open OMA.Erdos1052Z11Branch223Sieve (successorEnvelope)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def witness : ℕ → ℕ → ℕ
  | 446, 1 => 5
  | 446, 2 => 3
  | 446, 8 => 3
  | 446, 11 => 3
  | 446, 16 => 5
  | 446, 32 => 3
  | 446, 43 => 127
  | 446, 44 => 3
  | 446, 64 => 17
  | 446, 86 => 3
  | 446, 88 => 13
  | 446, 121 => 5
  | 446, 127 => 13
  | 446, 128 => 3
  | 446, 172 => 41
  | 446, 176 => 3
  | 446, 223 => 271
  | 446, 241 => 5
  | 446, 242 => 3
  | 446, 254 => 3
  | 446, 256 => 5
  | 446, 344 => 3
  | 446, 352 => 37
  | 446, 446 => 3
  | 446, 473 => 3
  | 446, 482 => 3
  | 3866, 1 => 5
  | 3866, 2 => 3
  | 3866, 4 => 7
  | 3866, 8 => 3
  | 3866, 11 => 3
  | 3866, 16 => 5
  | 3866, 22 => 17
  | 3866, 32 => 3
  | 3866, 44 => 3
  | 3866, 64 => 11
  | 3866, 86 => 3
  | 3866, 88 => 7
  | 3866, 121 => 5
  | 3866, 127 => 23
  | 3866, 128 => 3
  | 3866, 172 => 7
  | 3866, 176 => 3
  | 3866, 241 => 5
  | 3866, 242 => 3
  | 3866, 254 => 3
  | 3866, 256 => 5
  | 3866, 344 => 3
  | 3866, 352 => 41
  | 3866, 446 => 3
  | 3866, 473 => 3
  | 3866, 482 => 3
  | 3866, 484 => 331
  | 3866, 508 => 7
  | 3866, 512 => 3
  | 3866, 688 => 613
  | 3866, 704 => 3
  | 3866, 892 => 13
  | 3866, 946 => 5
  | _, _ => 0

private def cell (s : ℕ) (exceptions : List ℕ) (k : ℕ) : Bool :=
  let p := s * k - 1
  let d := witness s k
  if k ∣ successorEnvelope ∧ 2 ≤ p ∧ p ∉ exceptions then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked223 : (List.range 484).all (cell 446 [1783, 9811]) = true := by decide +kernel
private theorem checked1933 : (List.range 964).all (cell 3866 [166237, 862117]) = true := by decide +kernel

private theorem cell_mem {s N k : ℕ} {X : List ℕ}
    (cert : (List.range N).all (cell s X) = true) (hk : k < N)
    (hd : k ∣ successorEnvelope) (hp : (s * k - 1).Prime) :
    s * k - 1 ∈ X := by
  by_contra hn
  have hc := List.all_eq_true.mp cert k (List.mem_range.mpr hk)
  have hcnd : k ∣ successorEnvelope ∧ 2 ≤ s * k - 1 ∧ s * k - 1 ∉ X := ⟨hd, hp.two_le, hn⟩
  have hw := of_decide_eq_true (by simpa only [cell, if_pos hcnd] using hc)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 hp

theorem sieve223 {p k : ℕ} (hp : p.Prime) (h : p + 1 = 446 * k)
    (hd : k ∣ successorEnvelope) : p = 1783 ∨ p = 9811 ∨ 215863 ≤ p := by
  by_cases hl : 215863 ≤ p
  · exact Or.inr (Or.inr hl)
  have he : 446 * k - 1 = p := by omega
  have hm := cell_mem checked223 (show k < 484 by omega) hd (he.symm ▸ hp)
  rw [he] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm.elim Or.inl (fun h9811 => Or.inr (Or.inl h9811))

theorem sieve1933 {p k : ℕ} (hp : p.Prime) (h : p + 1 = 3866 * k)
    (hd : k ∣ successorEnvelope) : p = 166237 ∨ p = 862117 ∨ 3726823 ≤ p := by
  by_cases hl : 3726823 ≤ p
  · exact Or.inr (Or.inr hl)
  have he : 3866 * k - 1 = p := by omega
  have hm := cell_mem checked1933 (show k < 964 by omega) hd (he.symm ▸ hp)
  rw [he] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm.elim Or.inl (fun h862117 => Or.inr (Or.inl h862117))

end OMA.Erdos1052Z11Without1783
