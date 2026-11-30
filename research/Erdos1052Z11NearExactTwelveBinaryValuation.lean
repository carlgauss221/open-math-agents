import Erdos1052Z11NearExactTwelveSeedPrimes
import Erdos1052Z11ExactBalanceValuations
import Erdos1052Z11TwelveValuationWindows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveBinaryValuation

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)
open private successor_val_le sum_fold_insert_le from Erdos1052Z11TwelveValuationWindows
open private seed_divisor_mod_four from Erdos1052Z11NearExactTenSeedLarge

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

private theorem core_binary_value {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (∑ d ∈ insert c (coreWith2179742219647188991 b), padicValNat 2 (d + 1)) = 409 := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

private theorem successor_binary_one {d : ℕ} (hd : d % 4 = 1) :
    padicValNat 2 (d + 1) = 1 := by
  have hEven : 2 ∣ d + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hNoFour : ¬ 4 ∣ d + 1 := by
    intro h
    have hMod := Nat.dvd_iff_mod_eq_zero.mp h
    omega
  have hLe : padicValNat 2 (d + 1) ≤ 1 := by
    by_contra! h
    have hPow : (2 : ℕ) ^ 2 ∣ d + 1 :=
      (pow_dvd_pow 2 h).trans pow_padicValNat_dvd
    exact hNoFour hPow
  have hGe : 1 ≤ padicValNat 2 (d + 1) :=
    (Nat.pow_dvd_iff_le_padicValNat (p := 2) (n := d + 1) (by decide) (Nat.succ_ne_zero d)).mp (by simpa using hEven)
  omega

/-- The two seed primes contribute one binary factor each. The ninth cut
and the preceding caps then force the exponent into the checked seed window. -/
theorem binary_valuation_le_1306 {m e b c p q r s t u v w z x y : ℕ} {P : Finset ℕ}
    (hP : ∀ d ∈ P, d.Prime ∧ d ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ d ∈ P, (d + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ d ∈ P, d)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ∪ ([p,q,r,s,t,u,v,w] : List ℕ).toFinset ⊆ P)
    (hTail : P \ (insert c (coreWith2179742219647188991 b) ∪
      ([p,q,r,s,t,u,v,w] : List ℕ).toFinset) = {z,x,y})
    (hOrder : ([p,q,r,s,t,u,v,w] : List ℕ).Pairwise (· < ·))
    (huCap : u < 481 * 10 ^ 26) (hvCap : v < 851 * 10 ^ 27) (hwCap : w < 201 * 10 ^ 29)
    (hzCap : z < 3 * 10 ^ 37 + 7) (hzx : z < x) (hzy : z < y) (hxy : x ≠ y)
    (hxSeed : x ∣ 2 ^ m + 1) (hySeed : y ∣ elevenSeed e) :
    m ≤ 1306 := by
  let C := insert c (coreWith2179742219647188991 b)
  let xs := ([p,q,r,s,t,u,v,w] : List ℕ)
  let D := C ∪ xs.toFinset
  let f := fun d => padicValNat 2 (d + 1)
  have hxP : x ∈ P := Finset.mem_sdiff.mp (hTail.symm ▸ (by simp : x ∈ ({z,x,y} : Finset ℕ))) |>.1
  have hyP : y ∈ P := Finset.mem_sdiff.mp (hTail.symm ▸ (by simp : y ∈ ({z,x,y} : Finset ℕ))) |>.1
  have hxMod := seed_divisor_mod_four (m := m) (e := e) (hP x hxP).1 (hP x hxP).2
    (by omega) (by omega) (.inl hxSeed)
  have hyMod := seed_divisor_mod_four (m := m) (e := e) (hP y hyP).1 (hP y hyP).2
    (by omega) (by omega) (.inr hySeed)
  have hxVal : f x = 1 := successor_binary_one hxMod
  have hyVal : f y = 1 := successor_binary_one hyMod
  have hzOut : z ∉ ({x,y} : Finset ℕ) := by simp [hzx.ne,hzy.ne]
  have hValue : m = (∑ d ∈ D, f d) + f z + 2 := by
    have hAll : m = ∑ d ∈ P, f d := by
      rw [← (exact_of_balance hP E hm4 he4).1,
        Nat.factorization_prod_apply (fun d _ => Nat.succ_ne_zero d)]
      simp only [f, Nat.factorization_def _ Nat.prime_two]
    change P \ D = {z,x,y} at hTail
    change D ⊆ P at hD
    rw [← Finset.sum_sdiff hD, hTail, Finset.sum_insert hzOut, Finset.sum_pair hxy,
      hxVal, hyVal] at hAll
    omega
  have hInserts : D = xs.foldl (fun S d => insert d S) C := by
    ext d
    simp [D,C,xs,or_left_comm]
  have hSum := sum_fold_insert_le f xs C
  rw [← hInserts, core_binary_value hb hc] at hSum
  simp at hOrder
  have hpVal : f p ≤ 95 := successor_val_le (by decide) (show p < 481 * 10^26 by omega) (by decide)
  have hqVal : f q ≤ 95 := successor_val_le (by decide) (show q < 481 * 10^26 by omega) (by decide)
  have hrVal : f r ≤ 95 := successor_val_le (by decide) (show r < 481 * 10^26 by omega) (by decide)
  have hsVal : f s ≤ 95 := successor_val_le (by decide) (show s < 481 * 10^26 by omega) (by decide)
  have htVal : f t ≤ 95 := successor_val_le (by decide) (show t < 481 * 10^26 by omega) (by decide)
  have huVal : f u ≤ 95 := successor_val_le (by decide) huCap (by decide)
  have hvVal : f v ≤ 99 := successor_val_le (by decide) hvCap (by decide)
  have hwVal : f w ≤ 103 := successor_val_le (by decide) hwCap (by decide)
  have hzVal : f z ≤ 124 := successor_val_le (by decide) hzCap (by decide)
  simp only [xs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hSum
  omega

end OMA.Erdos1052Z11NearExactTwelveBinaryValuation

#print axioms OMA.Erdos1052Z11NearExactTwelveBinaryValuation.binary_valuation_le_1306
