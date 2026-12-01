import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Data

namespace OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446 (pairCoreExteriorPrimes2446 pairCoreFreeMultipliers2446)

set_option maxRecDepth 33000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 5500

def nearSeedOddCap2446 : ℕ := 10 ^ 45 / 2

def nearSeedFloor2446 : ℕ := 25364273089539473407

def nearSeedPrefixCutoff2446 : ℕ := 5000001 * 10 ^ 31

def nearSeedPrefixExteriors2446 : List ℕ :=
  pairCoreExteriorPrimes2446.filter fun d => decide (d ≤ nearSeedPrefixCutoff2446)

def nearSeedFreeMultipliers2446 : List ℕ := 1 :: pairCoreFreeMultipliers2446

private def adjacentOrdered : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a ≤ b) && adjacentOrdered (b :: l)

private theorem pairwise_of_adjacent_ordered {l : List ℕ} (h : adjacentOrdered l = true) :
    l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b tail =>
      change (decide (a ≤ b) && adjacentOrdered (b :: tail)) = true at h
      obtain ⟨hab, htail⟩ := Bool.and_eq_true_iff.mp h
      have hab' : a ≤ b := of_decide_eq_true hab
      have hOrdered := ih htail
      refine List.pairwise_cons.mpr ⟨?_, hOrdered⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hab'
      · exact hab'.trans ((List.pairwise_cons.mp hOrdered).1 x hx)

private theorem prefix_ordered : nearSeedPrefixExteriors2446.Pairwise (· ≤ ·) :=
  pairwise_of_adjacent_ordered (by decide +kernel)

private theorem multipliers_ordered : nearSeedFreeMultipliers2446.Pairwise (· ≤ ·) :=
  pairwise_of_adjacent_ordered (by decide +kernel)

private theorem mem_lower_prefix {keep : ℕ → Bool} {x : ℕ} {l : List ℕ}
    (hDown : ∀ a b, a ≤ b → keep b = true → keep a = true)
    (hOrder : l.Pairwise (· ≤ ·)) (hx : x ∈ l) (hKeep : keep x = true) : x ∈ l.takeWhile keep := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [List.takeWhile, hKeep]
    · have hl := List.pairwise_cons.mp hOrder
      have ha := hDown a x (hl.1 x hx) hKeep
      exact (by simpa [List.takeWhile, ha] using List.mem_cons_of_mem a (ih hl.2 hx))

def nearSeedBounded2446 (bound : ℕ) (l : List ℕ) : List ℕ :=
  l.takeWhile fun x => decide (x ≤ bound)

private theorem mem_bounded {bound x : ℕ} {l : List ℕ}
    (hOrder : l.Pairwise (· ≤ ·)) (hx : x ∈ l) (hBound : x ≤ bound) :
    x ∈ nearSeedBounded2446 bound l :=
  mem_lower_prefix (fun _ _ hab hb => decide_eq_true (hab.trans (of_decide_eq_true hb)))
    hOrder hx (decide_eq_true hBound)

def nearSeedPairFirsts2446 : List ℕ :=
  nearSeedPrefixExteriors2446.takeWhile fun d => decide (d * d ≤ nearSeedOddCap2446)

def nearSeedMixedBases2446 (ds : List ℕ) : List ℕ :=
  ds.flatMap fun d =>
    (nearSeedBounded2446 (nearSeedOddCap2446 / d) nearSeedFreeMultipliers2446).map fun f => d * f

def nearSeedPairBases2446 (ds : List ℕ) : List ℕ :=
  ds.flatMap fun d =>
    ((nearSeedBounded2446 (nearSeedOddCap2446 / d) nearSeedPrefixExteriors2446).filter
      (fun f => decide (d < f))).map fun f => d * f

private theorem positive_first_factor {d f j : ℕ}
    (hFloor : nearSeedFloor2446 ≤ 2 * (11 ^ j * (d * f)) - 1) : 0 < d := by
  apply Nat.pos_of_ne_zero
  intro hZero
  simp [hZero, nearSeedFloor2446] at hFloor

private theorem base_le_cap {A j : ℕ} (hBound : 11 ^ j * A ≤ nearSeedOddCap2446) :
    A ≤ nearSeedOddCap2446 :=
  (Nat.le_mul_of_pos_left A (by positivity : 0 < 11 ^ j)).trans hBound

theorem near_seed_mixed_base_mem2446 {d f j : ℕ}
    (hd : d ∈ pairCoreExteriorPrimes2446) (hdLimit : d ≤ nearSeedPrefixCutoff2446)
    (hf : f ∈ 1 :: pairCoreFreeMultipliers2446)
    (hBound : 11 ^ j * (d * f) ≤ nearSeedOddCap2446)
    (hFloor : nearSeedFloor2446 ≤ 2 * (11 ^ j * (d * f)) - 1) :
    d * f ∈ nearSeedMixedBases2446 nearSeedPrefixExteriors2446 := by
  have hdPos := positive_first_factor hFloor
  have hfLimit : f ≤ nearSeedOddCap2446 / d := by
    apply (Nat.le_div_iff_mul_le hdPos).mpr
    rw [Nat.mul_comm]
    exact base_le_cap hBound
  refine List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hdLimit⟩, ?_⟩
  exact List.mem_map.mpr ⟨f, mem_bounded multipliers_ordered hf hfLimit, rfl⟩

theorem near_seed_pair_base_mem2446 {d f j : ℕ}
    (hd : d ∈ pairCoreExteriorPrimes2446) (hdLimit : d ≤ nearSeedPrefixCutoff2446)
    (hf : f ∈ pairCoreExteriorPrimes2446) (hfLimit : f ≤ nearSeedPrefixCutoff2446) (hdf : d < f)
    (hBound : 11 ^ j * (d * f) ≤ nearSeedOddCap2446)
    (hFloor : nearSeedFloor2446 ≤ 2 * (11 ^ j * (d * f)) - 1) :
    d * f ∈ nearSeedPairBases2446 nearSeedPairFirsts2446 := by
  have hdPos := positive_first_factor hFloor
  have hBase := base_le_cap hBound
  have hfBound : f ≤ nearSeedOddCap2446 / d := by
    apply (Nat.le_div_iff_mul_le hdPos).mpr
    rw [Nat.mul_comm]
    exact hBase
  have hdSquare : d * d ≤ nearSeedOddCap2446 := (Nat.mul_le_mul_left d hdf.le).trans hBase
  have hdPrefix : d ∈ nearSeedPrefixExteriors2446 := List.mem_filter.mpr ⟨hd, decide_eq_true hdLimit⟩
  have hfPrefix : f ∈ nearSeedPrefixExteriors2446 := List.mem_filter.mpr ⟨hf, decide_eq_true hfLimit⟩
  have hdFirst : d ∈ nearSeedPairFirsts2446 :=
    mem_lower_prefix (fun a b hab hb => decide_eq_true ((Nat.mul_le_mul hab hab).trans
      (of_decide_eq_true hb))) prefix_ordered hdPrefix (decide_eq_true hdSquare)
  exact List.mem_flatMap.mpr ⟨d, hdFirst, List.mem_map.mpr ⟨f, List.mem_filter.mpr
    ⟨mem_bounded prefix_ordered hfPrefix hfBound, decide_eq_true hdf⟩, rfl⟩⟩

private theorem mod_eq_one {t x : ℕ} (ht : 1 < t) (h : x % t = 1) : x ≡ 1 [MOD t] := by
  change x % t = 1 % t
  rw [Nat.mod_eq_of_lt ht]
  exact h

private theorem exponent_of_residue {t j A : ℕ} (ht : t = 2657 ∨ t = 2659)
    (hj : j ≤ 42) (hRes : (11 ^ j * A) % t = 1) : nearSeedExponent2446 t (A % t) = j + 1 := by
  have htOne : 1 < t := by omega
  have hEntry := near_seed_inverse_checked2446 ht hj
  let r := nearSeedInverseResidues2446 t |>.getD j 0
  obtain ⟨hr, hInv, hLookup⟩ : r < t ∧ (11 ^ j * r) % t = 1 ∧ nearSeedExponent2446 t r = j + 1 := hEntry
  have hLeft := (mod_eq_one htOne hInv).mul (Nat.ModEq.refl A)
  have hRight := (mod_eq_one htOne hRes).mul (Nat.ModEq.refl r)
  have heq : A ≡ r [MOD t] := calc
    A ≡ (11 ^ j * r) * A [MOD t] := by simpa only [Nat.one_mul] using hLeft.symm
    _ ≡ r [MOD t] := by
      rw [show (11 ^ j * r) * A = (11 ^ j * A) * r by ac_rfl]
      simpa only [Nat.one_mul] using hRight
  change A % t = r % t at heq
  rw [Nat.mod_eq_of_lt hr] at heq
  simpa only [heq] using hLookup

def nearSeedRowCandidate2446 (t A : ℕ) : Option ℕ :=
  let code := nearSeedExponent2446 t (A % t)
  if code = 0 then none else
    let Q := 11 ^ (code - 1) * A
    if Q ≤ nearSeedOddCap2446 then some Q else none

def nearSeedCandidateRows2446 (t : ℕ) (bases : List ℕ) : List ℕ :=
  bases.filterMap (nearSeedRowCandidate2446 t)

def nearSeedRowExcluded2446 (t Q : ℕ) : Bool :=
  decide (nearSeedFloor2446 ≤ 2 * Q - 1 → ¬ (2 * Q - 1) ∣ 1 + 2 ^ (2 * t))

def NearSeedBasesChecked2446 (bases : List ℕ) : Prop :=
  ∀ t, t = 2657 ∨ t = 2659 → (nearSeedCandidateRows2446 t bases).all (nearSeedRowExcluded2446 t) = true

theorem near_seed_base_rejects2446 {t j A : ℕ} {bases : List ℕ}
    (hChecked : NearSeedBasesChecked2446 bases) (hA : A ∈ bases) (ht : t = 2657 ∨ t = 2659)
    (hj : j ≤ 42) (hBound : 11 ^ j * A ≤ nearSeedOddCap2446) (hRes : (11 ^ j * A) % t = 1)
    (hFloor : nearSeedFloor2446 ≤ 2 * (11 ^ j * A) - 1) : ¬ (2 * (11 ^ j * A) - 1) ∣ 1 + 2 ^ (2 * t) := by
  have hExp := exponent_of_residue ht hj hRes
  have hRow : 11 ^ j * A ∈ nearSeedCandidateRows2446 t bases := by
    apply List.mem_filterMap.mpr
    refine ⟨A, hA, ?_⟩
    simp only [nearSeedRowCandidate2446, hExp, Nat.add_sub_cancel,
      if_neg (by omega : j + 1 ≠ 0), if_pos hBound]
  have h := List.all_eq_true.mp (hChecked t ht) (11 ^ j * A) hRow
  exact (of_decide_eq_true h : nearSeedFloor2446 ≤ 2 * (11 ^ j * A) - 1 →
    ¬ (2 * (11 ^ j * A) - 1) ∣ 1 + 2 ^ (2 * t)) hFloor

theorem near_seed_checks_append2446 {x y : List ℕ}
    (hx : NearSeedBasesChecked2446 x) (hy : NearSeedBasesChecked2446 y) :
    NearSeedBasesChecked2446 (x ++ y) := by
  intro t ht
  have hRows : nearSeedCandidateRows2446 t (x ++ y) =
      nearSeedCandidateRows2446 t x ++ nearSeedCandidateRows2446 t y := List.filterMap_append
  rw [hRows, List.all_append, hx t ht, hy t ht]
  rfl

theorem near_seed_mixed_checks_append2446 {x y : List ℕ}
    (hx : NearSeedBasesChecked2446 (nearSeedMixedBases2446 x))
    (hy : NearSeedBasesChecked2446 (nearSeedMixedBases2446 y)) :
    NearSeedBasesChecked2446 (nearSeedMixedBases2446 (x ++ y)) := by
  unfold nearSeedMixedBases2446 at hx hy ⊢
  rw [List.flatMap_append]
  exact near_seed_checks_append2446 hx hy

theorem near_seed_pair_checks_append2446 {x y : List ℕ}
    (hx : NearSeedBasesChecked2446 (nearSeedPairBases2446 x))
    (hy : NearSeedBasesChecked2446 (nearSeedPairBases2446 y)) :
    NearSeedBasesChecked2446 (nearSeedPairBases2446 (x ++ y)) := by
  unfold nearSeedPairBases2446 at hx hy ⊢
  rw [List.flatMap_append]
  exact near_seed_checks_append2446 hx hy

#print axioms near_seed_base_rejects2446
#print axioms near_seed_pair_base_mem2446

end OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446
