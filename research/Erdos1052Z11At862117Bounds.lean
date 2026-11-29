import Erdos1052Z11At166237Bounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11At862117Bounds

open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open private smooth_under_22 from Erdos1052Z11At166237Bounds

set_option maxRecDepth 8192

private theorem small_assigned_cofactor {p c k : ℕ} (hc : 22 ≤ c)
    (hk : p + 1 = (2 * c) * k) (hk22 : k < 22)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → c ≤ q) :
    k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 11 ∨ k = 16 := by
  have hpos : 0 < k := by
    by_contra! hn
    have : k = 0 := by omega
    simp [this] at hk
  apply smooth_under_22 hpos hk22
  intro q hq hq2 hqk
  by_contra hn
  have hqd : q ∣ p + 1 := hk.symm ▸ (hqk.trans (dvd_mul_left k (2 * c)))
  have h₁ := hmin q hq hq2 hn hqd
  have h₂ := Nat.le_of_dvd hpos hqk
  omega

theorem source5503_assigned_lower {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 5503 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 5503 ≤ q) :
    242131 ≤ p := by
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 (by decide) hd
  by_contra! hlo
  have ht := small_assigned_cofactor (by decide : 22 ≤ 5503) hk (by omega) hmin
  have hp' : ((2 * 5503) * k - 1).Prime := by rwa [← hk, Nat.add_sub_cancel]
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp'

theorem source8191_assigned_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 8191 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 8191 ≤ q) :
    p = 16381 ∨ 262111 ≤ p := by
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 (by decide) hd
  by_cases hlarge : 262111 ≤ p
  · exact Or.inr hlarge
  have ht := small_assigned_cofactor (by decide : 22 ≤ 8191) hk (by omega) hmin
  have hp' : ((2 * 8191) * k - 1).Prime := by rwa [← hk, Nat.add_sub_cancel]
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by omega)
  · norm_num at hp'
  · norm_num at hp'
  · norm_num at hp'
  · norm_num at hp'
  · exact Or.inr (by omega)

end OMA.Erdos1052Z11At862117Bounds
