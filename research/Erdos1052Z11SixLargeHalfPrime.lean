import Erdos1052Z11SixLargeSmallSupport
import Erdos1052Z11FourLargeReducedGap
import Erdos1052Z11PrimeBinaryHalfAllFiveLarge
import Erdos1052Z11FourSophieBinaryBlocks
import Erdos1052Z11SixLargeBinaryAnchors
import Erdos1052Z11UniqueLargeNonseedSupplier

namespace OMA.Erdos1052Z11SixLargeHalfPrime

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FourLargeReducedGap (core45_no_balance_of_large_exterior_tail)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11CompositeBinaryHalfFactors (core45_composite_binary_half_factors)
open OMA.Erdos1052Z11FourSophieBinaryBlocks (binary_seed_four_sophie_blocks_with_sizes)
open OMA.Erdos1052Z11PrimeBinaryHalfAllFiveLarge
  (core45_seven_large_of_composite_binary_half_short_eleven)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11SixLargeBinaryAnchors (six_large_binary_anchors)
open OMA.Erdos1052Z11UniqueLargeNonseedSupplier (core45_unique_large_nonseed_supplier)

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4000

private theorem nested_block_gap_cutoff {p q : ℕ} (hp : 2503 ≤ p) (hq : 2503 ≤ q) :
    let L := 10 ^ 559 * (2 : ℕ) ^ (2 * p + 1)
    let M := 10 ^ 361 * (2 : ℕ) ^ (2 * p + 1)
    L + 1 < 2 ^ (2 * (p * q) - 2172) ∧
      10 ^ 361 * L < 2 ^ (p * q - p - 2) ∧ 1022 * (10 ^ 194 * M) < L := by
  let R := (2 : ℕ) ^ (2 * p + 1)
  let L := 10 ^ 559 * R
  let M := 10 ^ 361 * R
  change L + 1 < 2 ^ (2 * (p * q) - 2172) ∧
      10 ^ 361 * L < 2 ^ (p * q - p - 2) ∧ 1022 * (10 ^ 194 * M) < L
  have hR : 0 < R := Nat.pow_pos Nat.zero_lt_two
  have hPq : p * 5 ≤ p * q := Nat.mul_le_mul_left p (by omega)
  have hLExp : L < 2 ^ (1858 + (2 * p + 1)) := calc
    _ < 2 ^ 1858 * R := Nat.mul_lt_mul_of_pos_right (by decide +kernel) hR
    _ = _ := (pow_add ..).symm
  have hExp₁ : 1858 + (2 * p + 1) < 2 * (p * q) - 2172 := by omega
  have hExp₂ : 3057 + (2 * p + 1) ≤ p * q - p - 2 := by omega
  refine ⟨(Nat.succ_le_of_lt hLExp).trans_lt
    (Nat.pow_lt_pow_right (by decide) hExp₁), ?_, ?_⟩
  · calc
      _ = 10 ^ 920 * R := by
        dsimp only [L]
        rw [← Nat.mul_assoc, ← pow_add]
      _ < 2 ^ 3057 * R := Nat.mul_lt_mul_of_pos_right (by decide +kernel) hR
      _ = 2 ^ (3057 + (2 * p + 1)) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two hExp₂
  · calc
      _ = (1022 * (10 ^ 194 * 10 ^ 361)) * R := by
        dsimp only [M]
        ac_rfl
      _ < L := Nat.mul_lt_mul_of_pos_right (by decide +kernel) hR

private theorem gap_after_short_block_anchors {n b p q r y a a' c d C D : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hm : padicValNat 2 n = 2 * (p * q)) (hp : 2503 ≤ p) (hq : 2503 ≤ q)
    (hry : r < y) (hy : y ∣ 1 + 11 ^ n.factorization 11)
    (hrPower : 2 ^ (padicValNat 2 n - 2172) ∣ r + 1)
    (haa' : a ≠ a') (hPair : a * a' ≤ 2 ^ (2 * p + 1))
    (hCLo : 2 ^ (p * q - p - 2) ≤ C) (hDLo : 2 ^ (p * q - p - 2) ≤ D)
    (hCHi : C ≤ 10 ^ 361 * c) (hDHi : D ≤ 10 ^ 361 * d) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let G := T.filter (fun x => 10 ^ 45 < x)
    G.card ≤ 6 → G = {r, y, a, a', c, d} → (∏ x ∈ S, x) ≤ 10 ^ 361 → False := by
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun x => x ≤ 10 ^ 45)
  let G := T.filter (fun x => 10 ^ 45 < x)
  let L := 10 ^ 559 * (2 : ℕ) ^ (2 * p + 1)
  let M := 10 ^ 361 * (2 : ℕ) ^ (2 * p + 1)
  let R : Finset ℕ := {a, a'}
  let U := S ∪ R
  change G.card ≤ 6 → G = {r, y, a, a', c, d} → (∏ x ∈ S, x) ≤ 10 ^ 361 → False
  intro hGCount hAnchors hSmall
  obtain ⟨hrCut, hBlockCut, hScale⟩ := nested_block_gap_cutoff hp hq
  change L + 1 < 2 ^ (2 * (p * q) - 2172) at hrCut
  change 10 ^ 361 * L < 2 ^ (p * q - p - 2) at hBlockCut
  change 1022 * (10 ^ 194 * M) < L at hScale
  have hrSize : L < r := by
    rw [hm] at hrPower
    have hPowLe := Nat.le_of_dvd (Nat.succ_pos r) hrPower
    omega
  have hmSize : L ≤ 2 ^ padicValNat 2 n := by
    rw [hm]
    exact (by omega : L ≤ 2 ^ (2 * (p * q) - 2172)).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le _ _))
  have heSize : L ≤ 11 ^ n.factorization 11 := by
    have hySize := Nat.le_of_dvd (by positivity : 0 < 1 + (11 : ℕ) ^ n.factorization 11) hy
    omega
  have hcSize : L < c := Nat.lt_of_mul_lt_mul_left (hBlockCut.trans_le (hCLo.trans hCHi))
  have hdSize : L < d := Nat.lt_of_mul_lt_mul_left (hBlockCut.trans_le (hDLo.trans hDHi))
  have hRG : R ⊆ G := by
    rw [hAnchors]
    intro x hx
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hSR : Disjoint S R := by
    refine Finset.disjoint_left.mpr (fun x hxS hxR => ?_)
    exact (Finset.mem_filter.mp (hRG hxR)).2.not_ge (Finset.mem_filter.mp hxS).2
  have hUT : U ⊆ T := Finset.union_subset (Finset.filter_subset _ _) (hRG.trans (Finset.filter_subset _ _))
  have hTailG : T \ U ⊆ G := by
    intro x hx
    obtain ⟨hxT, hxU⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_filter.mpr ⟨hxT, lt_of_not_ge fun hxSmall =>
      hxU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxT, hxSmall⟩))⟩
  have hTailCount : (T \ U).card ≤ 7 :=
    (Finset.card_le_card hTailG).trans (hGCount.trans (by decide))
  have hProd : (∏ x ∈ U, x) ≤ M := by
    dsimp only [U, M, R]
    rw [Finset.prod_union hSR, Finset.prod_pair haa']
    exact Nat.mul_le_mul hSmall hPair
  have hFloors (x : ℕ) (hx : x ∈ T \ U) : L ≤ x := by
    have hxG := hTailG hx
    rw [hAnchors] at hxG
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxG
    have hxR : x ∉ R := fun hIn => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ hIn)
    rcases hxG with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hrSize.le
    · exact hrSize.le.trans hry.le
    · exact False.elim (hxR (Finset.mem_insert_self _ _))
    · exact False.elim (hxR (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact hcSize.le
    · exact hdSize.le
  exact core45_no_balance_of_large_exterior_tail h hS hb hCore hmSize heSize hScale hUT
    hTailCount hProd hFloors

/-- With at most eighteen exterior primes and at most six above \(10^{45}\),
the binary half-index is prime in either 45-prime core. -/
theorem core45_binary_half_prime_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun x => 10 ^ 45 < x)
    T.card ≤ 18 → G.card ≤ 6 → (padicValNat 2 n / 2).Prime := by
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun x => 10 ^ 45 < x)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 18 → G.card ≤ 6 → (m / 2).Prime
  intro hCount hG
  by_contra hComposite
  by_cases heHigh : 838 ≤ e
  swap
  · have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at heCases
    have heShort : e = 382 ∨ e = 386 := by omega
    have hSeven := core45_seven_large_of_composite_binary_half_short_eleven
      h hS hm4 he4 hb hCore heShort hComposite hCount
    change 7 ≤ G.card at hSeven
    omega
  obtain ⟨hSmallCount, hSmallProd⟩ := core45_small_support_product_at_eighteen
    h hS hm4 he4 hb hCore hCount
  obtain ⟨p, q, hm, _, hpOdd, hqOdd, hpLo, hqLo⟩ :=
    core45_composite_binary_half_factors h hS hm4 he4 hb hCore hComposite
  obtain ⟨A, B, C, D, hBase, hBlocks, hABig, hBBig, hCBig, hDBig, hCLo, hDLo⟩ :=
    binary_seed_four_sophie_blocks_with_sizes hpOdd hqOdd hpLo hqLo
  have hBlocksX : (A * B) * (C * D) = X := by
    dsimp only [X, m]
    rw [hm]
    exact hBlocks
  obtain ⟨r, hr, _, _, _, _, y, hy, _, hrBig, hrNotB, hrNotE, _, _, hyRaw, _, _, hyBig⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPrime (x : ℕ) (hx : x ∈ T) : x.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hx).1))
  have hrG : r ∈ G :=
    Finset.mem_filter.mpr ⟨hr, (by decide +kernel : (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hrBig⟩
  have hyG : y ∈ G :=
    Finset.mem_filter.mpr ⟨hy, (by decide +kernel : (10 : ℕ) ^ 45 ≤ 10 ^ 47).trans_lt (hyBig heHigh)⟩
  have hry : r ≠ y := fun eq => hrNotE (eq.symm ▸ hyRaw)
  obtain ⟨hJoint, hXY⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ x ∈ T, x at hJoint
  change X.Coprime Y at hXY
  have hXRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hyBefore : y ∣ 122 * Y := by
    dsimp only [Y]
    rwa [Nat.mul_div_cancel' h122]
  have hyY : y ∣ Y := ((hPrime y hy).dvd_mul.mp hyBefore).resolve_left fun hDiv =>
    ((by decide +kernel : (122 : ℕ) ≤ 10 ^ 47).trans_lt (hyBig heHigh)).not_ge
      (Nat.le_of_dvd (by decide) hDiv)
  have hrNoX : ¬ r ∣ X := fun hDiv => hrNotB (hDiv.trans hXRaw)
  have hyNoX : ¬ y ∣ X :=
    (hPrime y hy).coprime_iff_not_dvd.mp (hXY.coprime_dvd_right hyY).symm
  have hBlockDvd : (A * B) * (C * D) ∣ ∏ x ∈ T, x := by
    rw [hBlocksX]
    exact (dvd_mul_right X Y).trans hJoint
  obtain ⟨a, a', c, d, hDistinct, hExact, haA, haB, hcC, hdD, hCHi, hDHi, hPairDvd⟩ :=
    six_large_binary_anchors hPrime hG hSmallProd hrG hyG hry
      (by simpa only [hBlocksX] using hrNoX) (by simpa only [hBlocksX] using hyNoX)
      hBlockDvd hABig hBBig hCBig hDBig
  change G = {r, y, a, a', c, d} at hExact
  have hABRaw : A * B ∣ 2 ^ m + 1 := (dvd_mul_right _ (C * D)).trans (hBlocksX.symm ▸ hXRaw)
  have hCDRaw : C * D ∣ 2 ^ m + 1 := (dvd_mul_left _ (A * B)).trans (hBlocksX.symm ▸ hXRaw)
  have hType (x : ℕ) (hx : x ∈ G) (hxr : x ≠ r) : x ∣ 2 ^ m + 1 ∨ x = y := by
    rw [hExact] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hxr rfl).elim
    · exact Or.inr rfl
    · exact Or.inl (haA.trans ((dvd_mul_right A B).trans hABRaw))
    · exact Or.inl (haB.trans ((dvd_mul_left B A).trans hABRaw))
    · exact Or.inl (hcC.trans ((dvd_mul_right C D).trans hCDRaw))
    · exact Or.inl (hdD.trans ((dvd_mul_left D C).trans hCDRaw))
  obtain ⟨hrPower, hrLt, _⟩ := core45_unique_large_nonseed_supplier h hS hm4 he4 hb hCore
    hSmallCount hG hrG hyG hry hrNotB hrNotE hyRaw hType
  have haa' : a ≠ a' := by
    intro eq
    subst a'
    simp [List.nodup_cons] at hDistinct
  have hPair : a * a' ≤ 2 ^ (2 * p + 1) := calc
    _ ≤ A * B := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hPairDvd
    _ = (2 ^ (2 * p) + 1) / 5 := hBase
    _ ≤ 2 ^ (2 * p) + 1 := Nat.div_le_self _ _
    _ ≤ _ := by
      rw [pow_succ]
      have hPos : 0 < (2 : ℕ) ^ (2 * p) := Nat.pow_pos Nat.zero_lt_two
      omega
  exact gap_after_short_block_anchors h hS hb hCore hm hpLo hqLo hrLt hyRaw hrPower haa'
    hPair hCLo hDLo hCHi hDHi hG hExact hSmallProd

#print axioms core45_binary_half_prime_at_six_large

end OMA.Erdos1052Z11SixLargeHalfPrime
