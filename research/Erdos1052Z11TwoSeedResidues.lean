import Erdos1052Z11SeedGcdCancellation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree

namespace OMA.Erdos1052Z11TwoSeedResidues

open scoped BigOperators
open OMA.Erdos1052Z11SeedGcdCancellation (div_gcd_dvd_of_dvd_mul)

private theorem cover_residue_dvd {seed prefixProduct cover : ℕ}
    (hCover : Nat.gcd seed prefixProduct ∣ cover) :
    seed / Nat.gcd seed cover ∣ seed / Nat.gcd seed prefixProduct := by
  have hGcd : Nat.gcd seed prefixProduct ∣ Nat.gcd seed cover :=
    Nat.dvd_gcd (Nat.gcd_dvd_left seed prefixProduct) hCover
  exact Nat.div_dvd_div_left (Nat.gcd_dvd_left seed cover) hGcd

/-- A covering product can cancel at least the gcd supplied by the prefix. -/
theorem seed_residue_dvd_tail {seed prefixProduct tail cover : ℕ}
    (hSeed : 0 < seed) (hDvd : seed ∣ prefixProduct * tail)
    (hCover : Nat.gcd seed prefixProduct ∣ cover) :
    seed / Nat.gcd seed cover ∣ tail :=
  (cover_residue_dvd hCover).trans (div_gcd_dvd_of_dvd_mul hSeed hDvd)

/-- A lower bound obtained with a covering product also bounds the actual residue. -/
theorem lt_seed_residue_of_cover {seed prefixProduct cover bound : ℕ}
    (hSeed : 0 < seed) (hCover : Nat.gcd seed prefixProduct ∣ cover)
    (hBound : bound < seed / Nat.gcd seed cover) :
    bound < seed / Nat.gcd seed prefixProduct := by
  have hPos : 0 < seed / Nat.gcd seed prefixProduct :=
    Nat.div_pos (Nat.gcd_le_left prefixProduct hSeed) (Nat.gcd_pos_of_pos_left _ hSeed)
  exact hBound.trans_le (Nat.le_of_dvd hPos (cover_residue_dvd hCover))

private theorem dvd_prime_divisor_product {S : Finset ℕ} {n : ℕ}
    (hPrime : ∀ p ∈ S, p.Prime) (hDvd : n ∣ ∏ p ∈ S, p) :
    n ∣ ∏ p ∈ S.filter (fun p => p ∣ n), p := by
  have hCoprime : Nat.Coprime n (∏ p ∈ S.filter (fun p => ¬ p ∣ n), p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hpS, hpNo⟩ := Finset.mem_filter.mp hp
    exact ((hPrime p hpS).coprime_iff_not_dvd.mpr hpNo).symm
  apply hCoprime.dvd_of_dvd_mul_right
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact hDvd

/-- Only prefix primes dividing the seed are needed in the covering catalog. -/
theorem prefix_gcd_dvd_of_cover {D F : Finset ℕ} {seed : ℕ}
    (hPrime : ∀ p ∈ D, p.Prime)
    (hCover : ∀ p ∈ D, p ∣ seed → p ∈ F) :
    Nat.gcd seed (∏ p ∈ D, p) ∣ ∏ p ∈ F, p := by
  apply (dvd_prime_divisor_product hPrime (Nat.gcd_dvd_right seed _)).trans
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hpD, hpGcd⟩ := Finset.mem_filter.mp hp
  exact hCover p hpD (hpGcd.trans (Nat.gcd_dvd_left seed _))

private theorem exists_large_prime_divisor {T : Finset ℕ} {n k X : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hDvd : n ∣ ∏ p ∈ T, p) (hX : 1 ≤ X)
    (hCard : (T.filter (fun p => p ∣ n)).card ≤ k) (hLarge : X ^ k < n) :
    ∃ p ∈ T, p ∣ n ∧ X ≤ p := by
  by_contra hNone
  let S := T.filter (fun p => p ∣ n)
  have hProdPos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (hPrime p (Finset.mem_filter.mp hp).1).pos
  have hLower : n ≤ ∏ p ∈ S, p :=
    Nat.le_of_dvd hProdPos (dvd_prime_divisor_product hPrime hDvd)
  have hUpper : (∏ p ∈ S, p) ≤ X ^ k := by
    calc
      _ ≤ ∏ _p ∈ S, X := by
        apply Finset.prod_le_prod
        · intro p hp
          exact Nat.zero_le p
        · intro p hp
          obtain ⟨hpT, hpN⟩ := Finset.mem_filter.mp hp
          exact (lt_of_not_ge fun hpX => hNone ⟨p, hpT, hpN, hpX⟩).le
      _ = X ^ S.card := by simp
      _ ≤ X ^ k := Nat.pow_le_pow_right (by omega) hCard
  exact (not_le_of_gt hLarge) (hLower.trans hUpper)

/-- Coprime residues dividing a product of three distinct primes force two distinct large primes. -/
theorem two_large_primes_of_disjoint_residues {T : Finset ℕ} {B F X Y : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hCard : T.card = 3)
    (hB : B ∣ ∏ p ∈ T, p) (hF : F ∣ ∏ p ∈ T, p) (hCoprime : B.Coprime F)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hBLarge : X ^ 3 < B) (hFLarge : Y ^ 2 < F) :
    ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ X ≤ p ∧ Y ≤ q ∧ p ∣ B ∧ q ∣ F := by
  have hBCard : (T.filter (fun p => p ∣ B)).card ≤ 3 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hCard
  obtain ⟨p, hp, hpB, hpX⟩ := exists_large_prime_divisor hPrime hB hX hBCard hBLarge
  have hpNoF : ¬ p ∣ F := by
    intro hpF
    have hGcd := Nat.dvd_gcd hpB hpF
    rw [hCoprime.gcd_eq_one] at hGcd
    exact (hPrime p hp).not_dvd_one hGcd
  have hSub : T.filter (fun q => q ∣ F) ⊆ T.erase p := by
    intro q hq
    obtain ⟨hqT, hqF⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_erase.mpr ⟨fun heq => hpNoF (heq ▸ hqF), hqT⟩
  have hFCard : (T.filter (fun q => q ∣ F)).card ≤ 2 := by
    have h := Finset.card_le_card hSub
    simpa only [Finset.card_erase_of_mem hp, hCard] using h
  obtain ⟨q, hq, hqF, hqY⟩ := exists_large_prime_divisor hPrime hF hY hFCard hFLarge
  exact ⟨p, hp, q, hq, fun heq => hpNoF (heq.symm ▸ hqF), hpX, hqY, hpB, hqF⟩

private theorem squarefree_prime_product {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hP p hp).squarefree
  intro p hp q hq hpq
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)

/-- The two seed residues after cancellation in the actual prefix force two
distinct large primes among the three remaining primes. -/
theorem two_large_primes_of_seed_residues {P D : Finset ℕ} {B F X Y : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hD : D ⊆ P) (hTail : (P \ D).card = 3)
    (hSeeds : B * F ∣ ∏ p ∈ P, p) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hBLarge : X ^ 3 < B / Nat.gcd B (∏ p ∈ D, p))
    (hFLarge : Y ^ 2 < F / Nat.gcd F (∏ p ∈ D, p)) :
    ∃ p ∈ P \ D, ∃ q ∈ P \ D, p ≠ q ∧ X ≤ p ∧ Y ≤ q ∧ p ∣ B ∧ q ∣ F := by
  let prefixProduct := ∏ p ∈ D, p
  let tail := ∏ p ∈ P \ D, p
  have hProd : prefixProduct * tail = ∏ p ∈ P, p := by
    rw [Nat.mul_comm]
    exact Finset.prod_sdiff (f := fun p : ℕ => p) hD
  have hTailPrime (p : ℕ) (hp : p ∈ P \ D) := hP p (Finset.mem_sdiff.mp hp).1
  have hSquarefree : Squarefree (B * F) :=
    fun q hq => squarefree_prime_product hP q (hq.trans hSeeds)
  have hCoprime := Nat.coprime_of_squarefree_mul hSquarefree
  have hB : B ∣ ∏ p ∈ P, p := (dvd_mul_right _ _).trans hSeeds
  have hF : F ∣ ∏ p ∈ P, p := (dvd_mul_left _ _).trans hSeeds
  have hPos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).pos
  have hBR := div_gcd_dvd_of_dvd_mul (Nat.pos_of_dvd_of_pos hB hPos) (hProd.symm ▸ hB)
  have hFR := div_gcd_dvd_of_dvd_mul (Nat.pos_of_dvd_of_pos hF hPos) (hProd.symm ▸ hF)
  have hDivB : B / Nat.gcd B prefixProduct ∣ B := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left B _)
  have hDivF : F / Nat.gcd F prefixProduct ∣ F := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left F _)
  have hRCoprime := (hCoprime.coprime_dvd_left hDivB).coprime_dvd_right hDivF
  obtain ⟨p, hp, q, hq, hne, hpX, hqY, hpB, hqF⟩ :=
    two_large_primes_of_disjoint_residues hTailPrime hTail hBR hFR hRCoprime
      hX hY hBLarge hFLarge
  exact ⟨p, hp, q, hq, hne, hpX, hqY, hpB.trans hDivB, hqF.trans hDivF⟩

/-- A covering catalog suffices to bound both seed residues. -/
theorem two_large_primes_of_covered_seed_residues {P D C : Finset ℕ} {B F X Y : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hD : D ⊆ P) (hTail : (P \ D).card = 3)
    (hSeeds : B * F ∣ ∏ p ∈ P, p)
    (hCover : ∀ p ∈ D, p ∣ B ∨ p ∣ F → p ∈ C)
    (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hBLarge : X ^ 3 < B / Nat.gcd B (∏ p ∈ C, p))
    (hFLarge : Y ^ 2 < F / Nat.gcd F (∏ p ∈ C, p)) :
    ∃ p ∈ P \ D, ∃ q ∈ P \ D, p ≠ q ∧ X ≤ p ∧ Y ≤ q ∧ p ∣ B ∧ q ∣ F := by
  have hDPrime (p : ℕ) (hp : p ∈ D) := hP p (hD hp)
  have hBPos : 0 < B := ((Nat.zero_le _).trans_lt hBLarge).trans_le (Nat.div_le_self _ _)
  have hFPos : 0 < F := ((Nat.zero_le _).trans_lt hFLarge).trans_le (Nat.div_le_self _ _)
  have hBCover : Nat.gcd B (∏ p ∈ D, p) ∣ ∏ p ∈ C, p :=
    prefix_gcd_dvd_of_cover hDPrime (fun p hp hDiv => hCover p hp (.inl hDiv))
  have hFCover : Nat.gcd F (∏ p ∈ D, p) ∣ ∏ p ∈ C, p :=
    prefix_gcd_dvd_of_cover hDPrime (fun p hp hDiv => hCover p hp (.inr hDiv))
  exact two_large_primes_of_seed_residues hP hD hTail hSeeds hX hY
    (lt_seed_residue_of_cover hBPos hBCover hBLarge) (lt_seed_residue_of_cover hFPos hFCover hFLarge)

end OMA.Erdos1052Z11TwoSeedResidues
