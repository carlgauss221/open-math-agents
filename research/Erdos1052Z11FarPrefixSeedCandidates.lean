import Erdos1052Z11Core45SeedCoreOrders
import Erdos1052Z11ThirdExteriorCandidates

namespace OMA.Erdos1052Z11FarPrefixSeedCandidates

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11ThirdExteriorCandidates (thirdCandidates)
open private no_seed_divisor_of_order from Erdos1052Z11Core45SeedCoreOrders
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

set_option maxRecDepth 12000 in
private theorem far_residue_cases :
    ∀ b ∈ partners, ∀ p ∈ farCandidates b ∪ thirdCandidates b,
      p % 4 = 3 ∨ p = 842465452428012702013 ∨ p = 891203123142730227457 ∨
        p = 1360574061077725959937 ∨ p = 1149339649797187947661 := by
  decide +kernel

/-- An eligible far-prefix prime cannot divide the binary seed when three does not divide its index. -/
theorem far_candidate_not_dvd_binary {b p m : ℕ}
    (hb : b ∈ partners) (hpList : p ∈ farCandidates b ∪ thirdCandidates b)
    (hpPrime : p.Prime) (hmEven : m % 2 = 0) (hm3 : ¬ 3 ∣ m) :
    ¬ p ∣ 2 ^ m + 1 := by
  rcases far_residue_cases b hb p hpList with hp3 | rfl | rfl | rfl | rfl
  · exact no_even_seed_of_mod_four hpPrime hp3 hmEven
  all_goals
    exact no_seed_divisor_of_order (a := 2) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hm3

/-- The eleven seed has two possible far-prefix divisors without excluding the factor five in its index. -/
theorem far_candidate_dvd_eleven_cases {b p e : ℕ}
    (hb : b ∈ partners) (hpList : p ∈ farCandidates b ∪ thirdCandidates b)
    (hpPrime : p.Prime) (heEven : e % 2 = 0) (he3 : ¬ 3 ∣ e)
    (hd : p ∣ 1 + 11 ^ e) :
    p = 842465452428012702013 ∨ p = 1149339649797187947661 := by
  have hd' : p ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hd
  rcases far_residue_cases b hb p hpList with hp3 | rfl | rfl | rfl | rfl
  · exact (no_even_seed_of_mod_four hpPrime hp3 heEven hd').elim
  · exact Or.inl rfl
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) he3 hd').elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) he3 hd').elim
  · exact Or.inr rfl

/-- The factor-five index exclusion rules out the extra candidate from the supplying pair. -/
theorem far_candidate_dvd_eleven_eq {b p e : ℕ}
    (hb : b ∈ partners) (hpList : p ∈ farCandidates b ∪ thirdCandidates b)
    (hpPrime : p.Prime) (heEven : e % 2 = 0) (he3 : ¬ 3 ∣ e) (he5 : ¬ 5 ∣ e)
    (hd : p ∣ 1 + 11 ^ e) : p = 842465452428012702013 := by
  rcases far_candidate_dvd_eleven_cases hb hpList hpPrime heEven he3 hd with hp | rfl
  · exact hp
  have hd' : 1149339649797187947661 ∣ 11 ^ e + 1 := by
    simpa only [Nat.add_comm] using hd
  exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_five
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) he5 hd').elim

end OMA.Erdos1052Z11FarPrefixSeedCandidates
