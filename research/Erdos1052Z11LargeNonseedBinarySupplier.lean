import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11SixLargeShortEleven

namespace OMA.Erdos1052Z11LargeNonseedBinarySupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeElevenSupplier
  (core45_large_nonseed_has_successor_supplier core45_direct_eleven_supplier_of_unique_large_nonseed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SixLargeShortEleven (core45_eleven_ge_838_of_five_large)

private theorem prime_of_mem_large_exterior {n b p : ℕ} :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    p ∈ G → p.Prime := by
  dsimp only
  intro hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))

/-- If the nonseed product fails to divide the successors outside the binary
seed support, some nonseed prime has suppliers exclusively inside that support. -/
theorem core45_nonseed_with_only_binary_suppliers_of_no_off_binary_product {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    (¬ (∏ r ∈ N, r) ∣ ∏ q ∈ G \ B, (q + 1)) →
      ∃ r ∈ N, (∃ q ∈ B, r ∣ q + 1) ∧ (∀ q ∈ G, r ∣ q + 1 → q ∈ B) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let B := G.filter (fun p => p ∣ X)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let F := ∏ q ∈ G \ B, (q + 1)
  change ¬ (∏ r ∈ N, r) ∣ F →
    ∃ r ∈ N, (∃ q ∈ B, r ∣ q + 1) ∧ (∀ q ∈ G, r ∣ q + 1 → q ∈ B)
  intro hOff
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have hMissing : ∃ r ∈ N, ¬ r ∣ F := by
    by_contra! hAll
    apply hOff
    have hSubset : N ⊆ F.primeFactors := by
      intro r hr
      have hrPrime := prime_of_mem_large_exterior (n := n) (b := b) (Finset.mem_of_mem_filter _ hr)
      exact (Nat.mem_primeFactors_of_ne_zero hF).mpr ⟨hrPrime, hAll r hr⟩
    exact (Finset.prod_dvd_prod_of_subset N F.primeFactors id hSubset).trans
      (Nat.prod_primeFactors_dvd F)
  obtain ⟨r, hrN, hrMissing⟩ := hMissing
  have hOnly (q : ℕ) (hqG : q ∈ G) (hrDvd : r ∣ q + 1) : q ∈ B := by
    by_contra hqB
    exact hrMissing (hrDvd.trans (Finset.dvd_prod_of_mem (fun q => q + 1)
      (Finset.mem_sdiff.mpr ⟨hqG, hqB⟩)))
  obtain ⟨q, hqG, _, hrDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  exact ⟨r, hrN, ⟨q, hOnly q hqG hrDvd, hrDvd⟩, hOnly⟩

/-- The unique large nonseed prime divides the successor of a large prime
in the eleven seed, so its product divides the successors outside binary support. -/
theorem core45_off_binary_product_of_unique_nonseed {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 → N.card = 1 →
      (∏ r ∈ N, r) ∣ ∏ q ∈ G \ B, (q + 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  change T.card ≤ 18 → G.card ≤ 5 → N.card = 1 →
    (∏ r ∈ N, r) ∣ ∏ q ∈ G \ B, (q + 1)
  intro hCount hG hN
  have he838 := core45_eleven_ge_838_of_five_large h hS hm4 he4 hb hCore hCount hG
  obtain ⟨r, hrG, y, hyG, hrNoB, hrNoE, hyE, _, _, hrDvd⟩ :=
    core45_direct_eleven_supplier_of_unique_large_nonseed h hS hm4 he4 hb hCore
      he838 hCount hG hN.le
  have hrN : r ∈ N := Finset.mem_filter.mpr ⟨hrG, hrNoB, hrNoE⟩
  obtain ⟨q, hSingle⟩ := Finset.card_eq_one.mp hN
  have hrq : r = q := by simpa only [hSingle, Finset.mem_singleton] using hrN
  subst q
  have hyPrime := prime_of_mem_large_exterior (n := n) (b := b) hyG
  have hyBig : 122 < y := (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  have hyY : y ∣ Y := (eleven_normalized_dvd_iff he4 hyPrime hyBig).mpr hyE
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hyNoX : ¬ y ∣ X :=
    hyPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm
  have hyOff : y ∈ G \ B := Finset.mem_sdiff.mpr ⟨hyG,
    fun hyB => hyNoX (Finset.mem_filter.mp hyB).2⟩
  rw [hSingle, Finset.prod_singleton]
  exact hrDvd.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hyOff)

end OMA.Erdos1052Z11LargeNonseedBinarySupplier
