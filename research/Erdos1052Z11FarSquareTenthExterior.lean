import Erdos1052Z11FarSquareTwoLargeNonseed
import Erdos1052Z11FarSixteenHalfIndexCounts
import Erdos1052Z11LargeSeedAfterExclusions
import Erdos1052Z11FarFourteenCompositeTenthBound
import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSquareTenthExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11FarSquareTwoLargeNonseed (core45_square_two_large_nonseed_at_cut)
open OMA.Erdos1052Z11BinarySeedQuotientChain (binary_seed_quotient_chain)
open OMA.Erdos1052Z11SeparateLargeListFactors (separate_large_list_factors)
open OMA.Erdos1052Z11LargeSeedAfterExclusions (exists_large_prime_of_prefix_product)
open OMA.Erdos1052Z11FarFourteenCompositeTenthBound (far_tenth_bound_of_tail_cap)
open OMA.Erdos1052Z11AbundanceTailWithFourLarge (abundance_tail_le_pow_of_five_large)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private nine_short_primes_product_le from Erdos1052Z11FarSixteenHalfIndexCounts
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 1500

/-- The supplied prefix leaves at least five distinct primes above the cutoff. -/
theorem core45_far_square_five_large_after_prefix {n b a L : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (ha : a.Prime) (haLo : 2503 ≤ a) (hSquare : padicValNat 2 n / 2 = a ^ 2)
    (hL : 10 ^ 39 ≤ L) (hLHi : L + 1 < 2 ^ 203) (hBlockSize : L ^ 16 ≤ (10 ^ 107) ^ 14) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 16 → U ⊆ T → U.card = 9 → (∀ p ∈ U, p < 10 ^ 39) →
      (∏ p ∈ U, p) * L ^ 3 < Y → ∃ H ⊆ T, H.card = 5 ∧ ∀ p ∈ H, L ≤ p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → U ⊆ T → _ → _ → _
  intro hCount hU hUCard hSmall hGap
  have hSq : m / 2 = a ^ 2 := hSquare
  have hm : m = 2 * (a ^ 2) := by rw [← hSq]; omega
  have haOdd : Odd a := ha.odd_of_ne_two (by omega)
  have hFactors (p : ℕ) (hp : p ∈ ([a, a] : List ℕ)) : Odd p ∧ 2503 ≤ p := by
    have hpEq : p = a := by simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using hp
    rw [hpEq]
    exact ⟨haOdd, haLo⟩
  obtain ⟨D, hLen, hLarge, hSeed⟩ := binary_seed_quotient_chain hFactors
  have hDLen : D.length = 2 := hLen
  have hDProd : D.prod = X := by
    change D.prod = (2 ^ m + 1) / 5
    rw [show ([a, a] : List ℕ).prod = a ^ 2 by simp [pow_two]] at hSeed
    rw [hm, hSeed,
      Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
  obtain ⟨hDvd, hXY⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hDvd
  change X.Coprime Y at hXY
  have hX : X ∣ ∏ p ∈ T, p := (dvd_mul_right X Y).trans hDvd
  have hY : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hDvd
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  have hLPos : 0 < L := (by decide : (0 : ℕ) < 10 ^ 39).trans_le hL
  obtain ⟨B, hB, hBCard, hBInfo⟩ := separate_large_list_factors
    (D := D) (K := 16) (L := L) hPrime hCount hLPos
    (fun d hd => hBlockSize.trans_lt (hLarge d hd)) (hDProd.symm ▸ hX)
  have hBSize : B.card = 2 := hBCard.trans hDLen
  obtain ⟨N, hN, hNCard, hNInfo⟩ :=
    core45_square_two_large_nonseed_at_cut h hS hm4 he4 hb hCore heSmall ha haLo hSquare
      hL hLHi hCount hU hUCard hSmall
  have hBU : B ⊆ T \ U := fun p hp =>
    Finset.mem_sdiff.mpr ⟨hB hp, fun hpU => (hSmall p hpU).not_ge (hL.trans (hBInfo p hp).2.le)⟩
  have hXSeed : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYSeed : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hBN : Disjoint B N := Finset.disjoint_left.mpr fun p hpB hpN =>
    (hNInfo p hpN).2.1 (((hDProd ▸ (hBInfo p hpB).1)).trans hXSeed)
  let R := B ∪ N
  have hR : R ⊆ T \ U := Finset.union_subset hBU hN
  have hRCard : R.card = 4 := by
    rw [show R = B ∪ N from rfl, Finset.card_union_of_disjoint hBN, hBSize, hNCard]
  have hExclude (r : ℕ) (hr : r ∈ R) : ¬ r ∣ Y := by
    rcases Finset.mem_union.mp hr with hrB | hrN
    · have hInX : r ∣ X := hDProd ▸ (hBInfo r hrB).1
      exact ((hPrime r (hB hrB)).coprime_iff_not_dvd.mp (hXY.coprime_dvd_left hInX))
    · exact fun hrY => (hNInfo r hrN).2.2 (hrY.trans hYSeed)
  have hDisjoint : Disjoint U R := Finset.disjoint_left.mpr fun p hpU hpR =>
    (Finset.mem_sdiff.mp (hR hpR)).2 hpU
  have hUR : U ∪ R ⊆ T := Finset.union_subset hU (hR.trans Finset.sdiff_subset)
  have hTail : (T \ (U ∪ R)).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset hUR, Finset.card_union_of_disjoint hDisjoint, hUCard, hRCard]
    omega
  obtain ⟨q, hq, _, hqBig⟩ := exists_large_prime_of_prefix_product hPrime hU
    hExclude hTail hY hLPos hGap
  have hqT := (Finset.mem_sdiff.mp hq).1
  have hqR : q ∉ R := fun hMem => (Finset.mem_sdiff.mp hq).2 (Finset.mem_union_right U hMem)
  refine ⟨insert q R, Finset.insert_subset hqT (hR.trans Finset.sdiff_subset), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hqR, hRCard]
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hqBig.le
    · exact (Finset.mem_union.mp hp).elim (fun hpB => (hBInfo p hpB).2.le) (fun hpN => (hNInfo p hpN).1.le)

/-- In the prime-square binary case two seed primes, two large nonseed
primes and one eleven-seed prime contribute five large exteriors. -/
theorem core45_far_square_five_large {n b a : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (ha : a.Prime) (haLo : 2503 ≤ a) (hSquare : padicValNat 2 n / 2 = a ^ 2) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ H ⊆ T, H.card = 5 ∧ ∀ p ∈ H, 10 ^ 39 ≤ p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨U, hU, hUCard, hSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  have hProd := nine_short_primes_product_le hUCard hSmall
  have hSmallCut : (180000000000000000000000000000 : ℕ) ≤ 10 ^ 39 := by decide
  have hYBig : (10 : ℕ) ^ 381 < (1 + 11 ^ n.factorization 11) / 122 := by
    rcases heSmall with he | he <;> rw [he] <;> decide +kernel
  have hGap : (∏ p ∈ U, p) * (10 ^ 39) ^ 3 < (1 + 11 ^ n.factorization 11) / 122 :=
    ((Nat.mul_le_mul_right _ hProd).trans (by decide +kernel)).trans_lt hYBig
  exact core45_far_square_five_large_after_prefix h hS hm4 he4 hb hCore heSmall ha haLo hSquare
    (le_refl _) (by decide +kernel) (by decide +kernel)
    hCount hU hUCard (fun p hp => (hSmall p hp).trans_le hSmallCut) hGap

/-- Five large exteriors give the tail bound used by the far prefix certificate. -/
theorem far_tail_cap_from_five_large {P C H : Finset ℕ}
    (hCoreP : C ⊆ P) (hCount : (P \ C).card ≤ 16) (hH : H ⊆ P \ C)
    (hHCard : H.card = 5) (hHBig : ∀ p ∈ H, 10 ^ 39 ≤ p)
    (D : Finset ℕ) (j L : ℕ) (hDP : D ⊆ P) (hDC : D.card = C.card + j)
      (hSmall : ∀ p ∈ D \ C, p < 10 ^ 39) (hL : 0 < L) (hLHi : L ≤ 10 ^ 30)
      (hFloor : ∀ p ∈ P \ D, L ≤ p) :
      (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j) := by
  have hHAfter : H ⊆ P \ D := by
    intro p hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hH hp)
    exact Finset.mem_sdiff.mpr
      ⟨hpP, fun hpD => (hSmall p (Finset.mem_sdiff.mpr ⟨hpD, hpC⟩)).not_ge (hHBig p hp)⟩
  have hCard : (P \ D).card ≤ (12 - j) + 4 := by
    have hC := Finset.card_sdiff_add_card_eq_card hCoreP
    change (P \ C).card + C.card = P.card at hC
    have hD := Finset.card_sdiff_add_card_eq_card hDP
    omega
  exact abundance_tail_le_pow_of_five_large hHAfter hHCard hCard hHBig hL hLHi hFloor

/-- The certified tenth-prime cutoff holds in the prime-square binary
case of the far sixteen-exterior profiles. -/
theorem core45_far_square_tenth_bound {n b a : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (ha : a.Prime) (haLo : 2503 ≤ a) (hSquare : padicValNat 2 n / 2 = a ^ 2) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 52 * 10 ^ 28) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 806 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨H, hH, hHCard, hHBig⟩ :=
    core45_far_square_five_large h hS hm4 he4 hb hCore hAbsent heSmall ha haLo hSquare hCount
  obtain ⟨_, _, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hCardLo : 10 ≤ T.card :=
    (by decide : 10 ≤ 14).trans (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).1
  have hTail := far_tail_cap_from_five_large hCoreP hCount hH hHCard hHBig
  exact far_tenth_bound_of_tail_cap h hS hm4 he4 hb hCore hAbsent hCardLo hTail

end OMA.Erdos1052Z11FarSquareTenthExterior
