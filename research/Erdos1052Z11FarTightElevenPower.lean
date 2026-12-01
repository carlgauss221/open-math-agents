import Erdos1052Z11FarMiddleElevenSingle
import Erdos1052Z11FarCloseTwoBinaryMiddleWindow
import Erdos1052Z11FarTwoNonseedsHeavyChain
import Erdos1052Z11FarThreeBinarySuccessor
import Erdos1052Z11FarShortSophieSupplierChain
import Erdos1052Z11FarElevenPairPower
import Erdos1052Z11FarBinaryElevenLinearBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTightElevenPower

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (large_seed_support_partition binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11FarCloseTwoBinaryMiddleWindow (core45_far_three_large_binary_of_26530_le)
open OMA.Erdos1052Z11FarMiddleElevenSingle (core45_far_eleven_support_pos)
open OMA.Erdos1052Z11FarTwoNonseedsHeavyChain (core45_far_eleven_pow_bound_of_at_most_two_nonseeds)
open OMA.Erdos1052Z11FarThreeBinarySuccessor (core45_far_three_large_binary_has_nonseed_successor_divisor)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (binary_successor_weight_le_of_binary_supplier)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11SixLargeElevenSupplier (ShortSuccessorChain)
open OMA.Erdos1052Z11FarShortSophieSupplierChain (no_short_sophie_supplier_chain_of_weight)
open OMA.Erdos1052Z11FarElevenPairPower (star_pair_power_le chain_pair_power_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private linear_bound_of_eleven_power from Erdos1052Z11FarBinaryElevenLinearBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The far profiles require an eleven power above the scale of half the binary valuation. -/
theorem core45_far_eleven_pow_bound_of_26530_le {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → 26530 ≤ m → 2 ^ (m / 2 - 1320) ≤ 1 + 11 ^ e := by
  intro P T m e hCount hm
  let G := T.filter (fun p => 10 ^ 45 < p)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  by_cases hFew : N.card ≤ 2
  · exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)).trans
      (core45_far_eleven_pow_bound_of_at_most_two_nonseeds h hS hm4 he4 hb hCore hAbsent hCount hm hFew)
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
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  have hGPrime (p : ℕ) (hp : p ∈ G) : p.Prime := (hPrimeG p hp).1
  have hGSize (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hGPrime hGSize hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hCounts := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
    Finset.card_union_of_disjoint hBE] at hCounts
  change G.card = B.card + E.card + N.card at hCounts
  have hELo : 0 < E.card := core45_far_eleven_support_pos h hS hm4 he4 hb hCore hAbsent hCount
  have hBLo : 3 ≤ B.card := core45_far_three_large_binary_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  have hE : E.card = 1 := by omega
  have hB : B.card = 3 := by omega
  have hN : N.card = 3 := by omega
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
  have single {u : ℕ} (hu : u ∈ N) (huQ : u ≠ q) (hw : k ≤ w u) : 2 ^ k ≤ y := by
    have hLo : L ≤ w u := by dsimp [L, k] at *; omega
    have hNext : u + 1 ≤ y := by
      rcases reaches hu huQ hLo with hd | ⟨a, _, _, hua, _, hay⟩
      · exact hd.1
      · omega
    exact (Nat.le_of_dvd (Nat.succ_pos u) ((pow_dvd_pow 2 hw).trans pow_padicValNat_dvd)).trans hNext
  by_cases hrHigh : L ≤ w r
  · by_cases hsHigh : L ≤ w s
    · have hrReach := reaches hrN hrNeQ hrHigh
      have hsReach := reaches hsN hsNeQ hsHigh
      have hLead : 2 ^ (w r + w s - 3) ≤ y := by
        have hRPos : 0 < w r := by dsimp [L] at hrHigh; omega
        have hSPos : 0 < w s := by dsimp [L] at hsHigh; omega
        have hRS : 3 ≤ w r + w s := by dsimp [L] at hrHigh hsHigh; omega
        have hrPower : (2 : ℕ) ^ w r ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) pow_padicValNat_dvd
        have hsPower : (2 : ℕ) ^ w s ≤ s + 1 := Nat.le_of_dvd (Nat.succ_pos s) pow_padicValNat_dvd
        rcases hrReach with ⟨_, hrDvd⟩ | ⟨a, haN, haQ, hra, hrDvd, hay⟩
        · rcases hsReach with ⟨_, hsDvd⟩ | ⟨a, haN, haQ, hsa, hsDvd, hay⟩
          · exact star_pair_power_le (hGPrime r (hNG hrN)) (hGPrime s (hNG hsN)) hrs
              hRPos hSPos hRS hrPower hsPower hrDvd hsDvd
          · have haEq : a = r := by
              rw [hNSet] at haN
              simp only [Finset.mem_insert, Finset.mem_singleton] at haN
              omega
            subst a
            rw [add_comm (w r)]
            exact chain_pair_power_le (hGPrime s (hNG hsN)) (hPrimeG s (hNG hsN)).2
              hSPos hsPower pow_padicValNat_dvd hsDvd hay
        · have haEq : a = s := by
            rw [hNSet] at haN
            simp only [Finset.mem_insert, Finset.mem_singleton] at haN
            omega
          subst a
          exact chain_pair_power_le (hGPrime r (hNG hrN)) (hPrimeG r (hNG hrN)).2
            hRPos hrPower pow_padicValNat_dvd hrDvd hay
      have hKLe : k ≤ w r + w s - 3 := by dsimp only [k]; omega
      exact ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hKLe).trans hLead).trans hyBound
    · exact (single hrN hrNeQ (by dsimp [L, k] at *; omega)).trans hyBound
  · exact (single hsN hsNeQ (by dsimp [L, k] at *; omega)).trans hyBound

/-- The half-scale power comparison improves the linear bound on the binary valuation. -/
theorem core45_far_stronger_binary_eleven_linear_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → 26530 ≤ m → 37 * m ≤ 256 * e + 97752 := by
  intro P T m e hCount hm
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hPow : 2 ^ (m / 2 - 1320) ≤ 1 + 11 ^ e :=
    core45_far_eleven_pow_bound_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  have hLin := linear_bound_of_eleven_power (by omega : 0 < e) hPow
  omega

#print axioms core45_far_eleven_pow_bound_of_26530_le
#print axioms core45_far_stronger_binary_eleven_linear_bound

end OMA.Erdos1052Z11FarTightElevenPower
