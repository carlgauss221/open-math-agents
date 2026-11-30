import Erdos1052Z11SeedRepresentativesAtEighteen
import Erdos1052Z11LargeQuotientFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeOfShortSeed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open private exists_large_factor_of_dvd_prime_product from Erdos1052Z11LargeQuotientFactors
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 10000
set_option exponentiation.threshold 1800

/-- After omitting six short exteriors, two binary representatives and three
large nonseed primes, at most seven primes can supply the eleven quotient. -/
theorem core45_six_large_of_short_seed_prefix {n b : ℕ} {U N : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let m := padicValNat 2 n
    let e := n.factorization 11
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → U ⊆ T → U.card = 6 → (∀ p ∈ U, p < 10 ^ 47) →
    (∀ p ∈ U, ¬ p ∣ 1 + 11 ^ e) → N ⊆ T → N.card = 3 →
    (∀ p ∈ N, 10 ^ 47 < p ∧ (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e)) →
    ∃ H ⊆ T, H.card = 6 ∧ ∀ p ∈ H, 10 ^ 47 < p := by
  dsimp only
  let m := padicValNat 2 n
  let e := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  intro hCount hU hUCard hUSmall hUNo hN hNCard hNInfo
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨_, _, u, hu, v, hv, y, _, hDistinct, _, _, _, huSeed, hvSeed, _, huBig, hvBig, _⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have huv : u ≠ v := by
    intro hEq
    subst v
    simp at hDistinct
  have huNo : u ∉ N := fun huN => (hNInfo u huN).2.1 huSeed
  have hvNo : v ∉ N := fun hvN => (hNInfo v hvN).2.1 hvSeed
  let G := insert u (insert v N)
  have hG : G ⊆ T := Finset.insert_subset hu (Finset.insert_subset hv hN)
  have hGCard : G.card = 5 := by
    have huOut : u ∉ insert v N := fun huIn => (Finset.mem_insert.mp huIn).elim huv huNo
    rw [show G = insert u (insert v N) from rfl, Finset.card_insert_of_notMem huOut,
      Finset.card_insert_of_notMem hvNo, hNCard]
  have hGBig (p : ℕ) (hp : p ∈ G) : (10 : ℕ) ^ 47 < p := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact huBig
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hvBig
    · exact (hNInfo p hp).1
  have hDisjoint : Disjoint U G := Finset.disjoint_left.mpr fun p hpU hpG =>
    (hUSmall p hpU).not_ge (hGBig p hpG).le
  let R := U ∪ G
  have hR : R ⊆ T := Finset.union_subset hU hG
  have hRCard : R.card = 11 := by
    rw [show R = U ∪ G from rfl, Finset.card_union_of_disjoint hDisjoint, hUCard, hGCard]
  obtain ⟨hDiv, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hDiv
  change X.Coprime Y at hCoprime
  have hY : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hDiv
  have h122 : 122 ∣ 1 + 11 ^ e := calc
    (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
      Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
    _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hYSeed : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
  have hBinaryNo {p : ℕ} (hp : p ∈ T) (hpBig : (10 : ℕ) ^ 47 < p)
      (hpBinary : p ∣ 2 ^ m + 1) : ¬ p ∣ Y := by
    have h5 := five_dvd_binary_seed hm4
    have hpX : p ∣ X := by
      have hpProd : p ∣ 5 * X := by
        dsimp only [X]
        rwa [Nat.mul_div_cancel' h5]
      have hp5 : 5 < p := (by decide : 5 ≤ (10 : ℕ) ^ 47).trans_lt hpBig
      exact ((hPrime p hp).dvd_mul.mp hpProd).resolve_left fun hDvd =>
        hp5.not_ge (Nat.le_of_dvd (by decide : 0 < (5 : ℕ)) hDvd)
    exact (hPrime p hp).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hpX)
  have hRNo (p : ℕ) (hp : p ∈ R) : ¬ p ∣ Y := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact fun hpY => hUNo p hp (hpY.trans hYSeed)
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hBinaryNo hu huBig huSeed
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hBinaryNo hv hvBig hvSeed
    · exact fun hpY => (hNInfo p hp).2.2 (hpY.trans hYSeed)
  have hRPrime : Y.Coprime (∏ p ∈ R, p) := Nat.Coprime.prod_right fun p hp =>
    ((hPrime p (hR hp)).coprime_iff_not_dvd.mpr (hRNo p hp)).symm
  have hYRest : Y ∣ ∏ p ∈ T \ R, p := by
    apply hRPrime.dvd_of_dvd_mul_right
    rwa [Finset.prod_sdiff hR]
  have hRest : (T \ R).card ≤ 7 := by
    rw [Finset.card_sdiff_of_subset hR, hRCard]
    change T.card ≤ 18 at hCount
    omega
  have hYBig : ((10 : ℕ) ^ 47) ^ 7 < Y := by
    change e = 382 ∨ e = 386 at heShort
    dsimp only [Y]
    rcases heShort with he | he <;> rw [he] <;> decide +kernel
  obtain ⟨q, hq, _, hqBig⟩ := exists_large_factor_of_dvd_prime_product
    (fun p hp => hPrime p (Finset.mem_sdiff.mp hp).1) hRest (by decide) hYRest hYBig
  have hqG : q ∉ G := fun hqG => (Finset.mem_sdiff.mp hq).2 (Finset.mem_union_right U hqG)
  refine ⟨insert q G, Finset.insert_subset (Finset.mem_sdiff.mp hq).1 hG, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hqG, hGCard]
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hqBig
    · exact hGBig p hp

#print axioms core45_six_large_of_short_seed_prefix

end OMA.Erdos1052Z11SixLargeOfShortSeed
