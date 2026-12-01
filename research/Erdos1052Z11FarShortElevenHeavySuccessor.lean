import Erdos1052Z11FarShortElevenExponentWindow
import Erdos1052Z11FarThreeBinarySuccessor
import Erdos1052Z11FarShortSophieSupplierChain
import Erdos1052Z11FarElevenPairPower
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenHeavySuccessor

open scoped BigOperators
open OMA.Erdos1052Z11FarShortElevenExponentWindow (core45_far_large_seed_counts_of_short_eleven)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11FarThreeBinarySuccessor (core45_far_three_large_binary_has_nonseed_successor_divisor)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (binary_successor_weight_le_of_binary_supplier)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11SixLargeElevenSupplier (ShortSuccessorChain)
open OMA.Erdos1052Z11FarShortSophieSupplierChain (no_short_sophie_supplier_chain_of_weight)
open OMA.Erdos1052Z11FarElevenPairPower (star_pair_power_le chain_pair_power_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

private theorem two_nonseed_weight_bounds {m q r s : ℕ}
    (hm : 26530 ≤ m) (hq : q ≤ m / 4 + 5)
    (hSum : m ≤ 1304 + (q + (r + s))) :
    3 * (m / 4) - 1320 ≤ r + s - 3 ∧
      (s < m / 4 + 8 → m / 2 - 1320 ≤ r) ∧
      (r < m / 4 + 8 → m / 2 - 1320 ≤ s) := by
  omega

/-- Below the three-quarter threshold, the sole large eleven factor directly
supplies a nonseed of binary weight at least half the exponent minus 1320. -/
theorem core45_far_three_nonseed_heavy_successor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    let G := T.filter (fun p => 10 ^ 45 < p)
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → B.card = 3 → E.card = 1 → N.card = 3 →
      1 + 11 ^ e < 2 ^ (3 * (m / 4) - 1320) →
      ∃ y r : ℕ, y ∣ 1 + 11 ^ e ∧ r + 1 ≤ y ∧ r ∣ y + 1 ∧
        2 ^ (m / 2 - 1320) ∣ r + 1 := by
  intro P T m e G B E N hCount hm hB hE hN hShort
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ≠ 2 := hP p (hGP hp)
  have hNG : N ⊆ G := Finset.filter_subset _ _
  obtain ⟨_, hGCard, _, _, hSmallWeight⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change G.card = 7 at hGCard
  change (∑ p ∈ S, w p) ≤ 918 at hSmallWeight
  have hSeedCard : (G \ N).card ≤ 7 :=
    (Finset.card_le_card Finset.sdiff_subset).trans hGCard.le
  have hSeedWeight (p : ℕ) (hp : p ∈ G \ N) : w p = 1 := by
    obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hPrimeG p hpG
    have hSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      by_contra! hNeither
      exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hNeither.1, hNeither.2⟩)
    rcases hSeed with hpB | hpE
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega) hpB
    · exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hpE)
  have hSeedSum : (∑ p ∈ G \ N, w p) ≤ 7 := calc
    _ = ∑ _p ∈ G \ N, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = (G \ N).card := by simp
    _ ≤ _ := hSeedCard
  have hTail : T \ S = G := by
    ext p
    simp only [S, G, Finset.mem_sdiff, Finset.mem_filter]
    rw [← not_le]
    tauto
  have hTailSum : (∑ p ∈ G, w p) + ∑ p ∈ S, w p = ∑ p ∈ T, w p := by
    rw [← hTail]
    exact Finset.sum_sdiff (Finset.filter_subset _ _)
  have hGSum : (∑ p ∈ G \ N, w p) + ∑ p ∈ N, w p = ∑ p ∈ G, w p :=
    Finset.sum_sdiff hNG
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  have hBudget : m ≤ 1304 + ∑ p ∈ N, w p := by omega
  have hGPrime (p : ℕ) (hp : p ∈ G) : p.Prime := (hPrimeG p hp).1
  have hGSize (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨y, hySingle⟩ := Finset.card_eq_one.mp hE
  have hyE : y ∈ E := hySingle ▸ Finset.mem_singleton_self y
  have hyG := (Finset.mem_filter.mp hyE).1
  have hyRaw : y ∣ 1 + 11 ^ e :=
    (eleven_normalized_dvd_iff he4 (hGPrime y hyG) (hGSize y hyG)).mp (Finset.mem_filter.mp hyE).2
  obtain ⟨p, hpB, q, hqN, hpq⟩ := core45_far_three_large_binary_has_nonseed_successor_divisor
    h hS hm4 he4 hb hCore hAbsent hCount hm hB
  change p ∈ B at hpB
  change q ∈ N at hqN
  have hpG := (Finset.mem_filter.mp hpB).1
  have hqG := hNG hqN
  have hpRaw : p ∣ 2 ^ m + 1 := (binary_normalized_dvd_iff hm4 (hGPrime p hpG)
    ((by decide : (5 : ℕ) ≤ 122).trans_lt (hGSize p hpG))).mp (Finset.mem_filter.mp hpB).2
  have hqLt : q < p := by
    have hqLe := Nat.le_of_dvd (Nat.succ_pos p) hpq
    have hqNe : q ≠ p := fun hEq => (Finset.mem_filter.mp hqN).2.1 (hEq.symm ▸ hpRaw)
    have hpOdd := Nat.Prime.odd_of_ne_two (hPrimeG p hpG).1 (hPrimeG p hpG).2
    have hqOdd := Nat.Prime.odd_of_ne_two (hPrimeG q hqG).1 (hPrimeG q hqG).2
    rw [Nat.odd_iff] at hpOdd hqOdd
    omega
  have hqWeight : w q ≤ m / 4 + 5 := binary_successor_weight_le_of_binary_supplier hm4 (by omega)
    (hGPrime p hpG) (hGPrime q hqG).pos hpRaw hpq
  have hErase : (N.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqN, hN]
  obtain ⟨r, s, hrs, hPair⟩ := Finset.card_eq_two.mp hErase
  have hrErase : r ∈ N.erase q := by rw [hPair]; simp
  have hsErase : s ∈ N.erase q := by rw [hPair]; simp
  have hrN := Finset.mem_of_mem_erase hrErase
  have hsN := Finset.mem_of_mem_erase hsErase
  have hrNeQ := (Finset.mem_erase.mp hrErase).1
  have hsNeQ := (Finset.mem_erase.mp hsErase).1
  have hNSet : N = {q, r, s} := by rw [← Finset.insert_erase hqN, hPair]
  have hTotal : m ≤ 1304 + (w q + (w r + w s)) := by
    simpa only [hNSet, Finset.sum_insert (by simp [hrNeQ.symm, hsNeQ.symm] : q ∉ ({r, s} : Finset ℕ)),
      Finset.sum_pair hrs] using hBudget
  let L := m / 4 + 8
  obtain ⟨F, J, hRaw, _, _, hFHi, hJHi, hFMod, hJMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega)
  have hOne : 1 < (2 : ℕ) ^ (m / 4) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ m / 4 by omega)
    change 2 ≤ (2 : ℕ) ^ (m / 4) at hh
    omega
  have residue {A : ℕ} (hMod : ∃ d : ℕ, A = 2 ^ (m / 4) * d + 1) :
      A % 2 ^ (m / 4) = 1 := by
    obtain ⟨d, hd⟩ := hMod
    simp [hd, Nat.add_mod, Nat.mod_eq_of_lt hOne]
  have noBinaryChain {u a : ℕ} (hw : L ≤ w u) (ha : a ∈ G)
      (haRaw : a ∣ 2 ^ m + 1) (hChain : ShortSuccessorChain u a) : False := by
    have hPow : (2 : ℕ) ^ L ∣ u + 1 := (pow_dvd_pow 2 hw).trans pow_padicValNat_dvd
    have hLHi : L ≤ m / 2 := by dsimp [L]; omega
    rw [hRaw] at haRaw
    rcases (hGPrime a ha).dvd_mul.mp haRaw with haF | haJ
    · exact (no_short_sophie_supplier_chain_of_weight (le_refl L) hLHi hFHi
        (residue hFMod) haF hPow) hChain
    · exact (no_short_sophie_supplier_chain_of_weight (le_refl L) hLHi hJHi
        (residue hJMod) haJ hPow) hChain
  have supplierCases {a : ℕ} (ha : a ∈ G) : a = y ∨ a ∣ 2 ^ m + 1 ∨ a ∈ N := by
    by_cases haE : a ∣ 1 + 11 ^ e
    · have haY := (eleven_normalized_dvd_iff he4 (hGPrime a ha) (hGSize a ha)).mpr haE
      have haMem : a ∈ E := Finset.mem_filter.mpr ⟨ha, haY⟩
      exact Or.inl (Finset.mem_singleton.mp (hySingle ▸ haMem))
    by_cases haB : a ∣ 2 ^ m + 1
    · exact Or.inr (Or.inl haB)
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨ha, haB, haE⟩))
  have reaches {u : ℕ} (hu : u ∈ N) (huQ : u ≠ q) (hw : L ≤ w u) :
      (u + 1 ≤ y ∧ u ∣ y + 1) ∨
      ∃ a ∈ N, a ≠ q ∧ u < a ∧ u ∣ a + 1 ∧ a + 1 ≤ y := by
    obtain ⟨a, haG, hua, huDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hu
    change a ∈ G at haG
    rcases supplierCases haG with hEq | haB | haN
    · exact Or.inl ⟨hEq ▸ hua, hEq ▸ huDvd⟩
    · exact (noBinaryChain hw haG haB (Or.inl ⟨by omega, huDvd⟩)).elim
    have haQ : a ≠ q := by
      intro hEq
      subst a
      exact noBinaryChain hw hpG hpRaw
        (Or.inr (Or.inl ⟨q, by omega, hqLt, huDvd, hpq⟩))
    obtain ⟨v, hvG, hav, haDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore haN
    change v ∈ G at hvG
    rcases supplierCases hvG with hEq | hvB | hvN
    · exact Or.inr ⟨a, haN, haQ, by omega, huDvd, hEq ▸ hav⟩
    · exact (noBinaryChain hw hvG hvB (Or.inr (Or.inl ⟨a, by omega, by omega, huDvd, haDvd⟩))).elim
    have hvQ : v = q := by
      rw [hNSet] at hvN hu haN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvN hu haN
      omega
    subst v
    exact (noBinaryChain hw hpG hpRaw
      (Or.inr (Or.inr ⟨a, q, by omega, by omega, hqLt, huDvd, haDvd, hpq⟩))).elim
  let k := m / 2 - 1320
  have hyBound : y ≤ 1 + 11 ^ e := Nat.le_of_dvd (by positivity) hyRaw
  obtain ⟨hSum, hRWeight, hSWeight⟩ := two_nonseed_weight_bounds hm hqWeight hTotal
  have sum_too_large : 2 ^ (w r + w s - 3) ≤ y → False := by
    intro hPower
    exact hShort.not_ge
      (((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hSum).trans hPower).trans hyBound)
  have chain_impossible {u a : ℕ} (hu : u ∈ N)
      (ha : a ∈ N) (hw : L ≤ w u) (hPair : w u + w a = w r + w s)
      (huDvd : u ∣ a + 1) (haY : a + 1 ≤ y) : False := by
    have huPos : 0 < w u := by dsimp only [L] at hw; omega
    have huPower : (2 : ℕ) ^ w u ≤ u + 1 :=
      Nat.le_of_dvd (Nat.succ_pos u) pow_padicValNat_dvd
    have hBound := chain_pair_power_le (hGPrime u (hNG hu)) (hPrimeG u (hNG hu)).2
      huPos huPower (show 2 ^ w a ∣ a + 1 from pow_padicValNat_dvd) huDvd haY
    rw [hPair] at hBound
    exact sum_too_large hBound
  have reach_direct {u v : ℕ} (hu : u ∈ N) (huQ : u ≠ q)
      (hw : L ≤ w u) (hUV : N = {q, u, v}) (hPair : w u + w v = w r + w s) :
      u + 1 ≤ y ∧ u ∣ y + 1 := by
    rcases reaches hu huQ hw with hDirect | ⟨a, haN, haQ, hua, huDvd, haY⟩
    · exact hDirect
    · have haEq : a = v := by
        rw [hUV] at haN
        simp only [Finset.mem_insert, Finset.mem_singleton] at haN
        omega
      subst a
      exact (chain_impossible hu haN hw hPair huDvd haY).elim
  have hrDirect (hrHigh : L ≤ w r) : r + 1 ≤ y ∧ r ∣ y + 1 :=
    reach_direct hrN hrNeQ hrHigh hNSet rfl
  have hsDirect (hsHigh : L ≤ w s) : s + 1 ≤ y ∧ s ∣ y + 1 := by
    have hSet : N = {q, s, r} := by rw [hNSet, Finset.pair_comm r s]
    exact reach_direct hsN hsNeQ hsHigh hSet (Nat.add_comm _ _)
  by_cases hrHigh : L ≤ w r
  · by_cases hsHigh : L ≤ w s
    · have hRPos : 0 < w r := by dsimp only [L] at hrHigh; omega
      have hSPos : 0 < w s := by dsimp only [L] at hsHigh; omega
      have hRS : 3 ≤ w r + w s := by dsimp only [L] at hrHigh hsHigh; omega
      have hrPower : (2 : ℕ) ^ w r ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) pow_padicValNat_dvd
      have hsPower : (2 : ℕ) ^ w s ≤ s + 1 := Nat.le_of_dvd (Nat.succ_pos s) pow_padicValNat_dvd
      exact (sum_too_large (star_pair_power_le (hGPrime r (hNG hrN)) (hGPrime s (hNG hsN)) hrs
        hRPos hSPos hRS hrPower hsPower (hrDirect hrHigh).2 (hsDirect hsHigh).2)).elim
    · have hWeight : k ≤ w r := hRWeight (Nat.lt_of_not_ge hsHigh)
      exact ⟨y, r, hyRaw, (hrDirect hrHigh).1, (hrDirect hrHigh).2,
        (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd⟩
  · have hWeight : k ≤ w s := hSWeight (Nat.lt_of_not_ge hrHigh)
    have hsHigh : L ≤ w s := (show L ≤ k by dsimp only [L, k]; omega).trans hWeight
    exact ⟨y, s, hyRaw, (hsDirect hsHigh).1, (hsDirect hsHigh).2,
      (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd⟩

/-- In the short eleven window the counts are forced, so the direct supplier
exists for either far profile. -/
theorem core45_far_short_eleven_heavy_successor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → 26530 ≤ m → 1 + 11 ^ e < 2 ^ (m / 2 - 655) →
      ∃ y r : ℕ, y ∣ 1 + 11 ^ e ∧ r + 1 ≤ y ∧ r ∣ y + 1 ∧
        2 ^ (m / 2 - 1320) ∣ r + 1 := by
  intro P T m e hCount hm hShort
  obtain ⟨hB, hE, hN⟩ :=
    core45_far_large_seed_counts_of_short_eleven h hS hm4 he4 hb hCore hAbsent hCount hm hShort
  have hScale : m / 2 - 655 ≤ 3 * (m / 4) - 1320 := by omega
  have hShortThree : 1 + 11 ^ e < 2 ^ (3 * (m / 4) - 1320) :=
    hShort.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hScale)
  exact core45_far_three_nonseed_heavy_successor
    h hS hm4 he4 hb hCore hAbsent hCount hm hB hE hN hShortThree

#print axioms core45_far_three_nonseed_heavy_successor
#print axioms core45_far_short_eleven_heavy_successor

end OMA.Erdos1052Z11FarShortElevenHeavySuccessor
