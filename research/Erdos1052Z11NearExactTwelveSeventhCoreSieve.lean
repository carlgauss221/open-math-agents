import Erdos1052Z11NearExactTwelveSeventhCoreData
import Erdos1052Z11NearExactTwelveSixthCoreCandidates
import Erdos1052Z11NearExactTenSeedRawSourceWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11NearExactTenSeedCore
  (coreFloor coreUpper nearSeedCoreTree near_seed_core_tree_valid near_seed_core_mem_of_shape)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow rawGcdSourceWindow)
open private mem_core_tree_window from Erdos1052Z11NearExactTenSeedCoreIndex
open private gcdWindowCandidate mem_raw_gcd_source_window from Erdos1052Z11NearExactTenSeedRawSourceWindow
open private smallPrimeProduct from Erdos1052Z11NearFifthSourceCandidates
open private squarePower from Erdos1052PrimeIndexCertificates
open private fermat_check_of_prime prime_coprime_small_prime_product
  from Erdos1052Z11NearExactTenSixthSourceCandidates
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private def passesCoreSieve (x : ℕ) : Prop :=
  x.gcd smallPrimeProduct = 1 ∧
    squarePower x 2 100 (x - 1) % x = 1 % x ∧
    squarePower x 3 100 (x - 1) % x = 1 % x

private instance (x : ℕ) : Decidable (passesCoreSieve x) := by
  unfold passesCoreSieve
  infer_instance

private theorem prime_passes_core_sieve {x : ℕ} (hxPrime : x.Prime)
    (hxLo : 41000000000000000000 < x) (hxHi : x < 851 * 10 ^ 27) :
    passesCoreSieve x := by
  have hBits : x - 1 < 2 ^ 100 := (Nat.sub_le x 1).trans_lt (hxHi.trans (by decide +kernel))
  exact ⟨prime_coprime_small_prime_product hxPrime hxLo,
    fermat_check_of_prime hxPrime (by decide) (by omega) hBits,
    fermat_check_of_prime hxPrime (by decide) (by omega) hBits⟩

private def middleSievedWindow (b c : ℕ) : List ℕ :=
  (coreTreeWindow (nearSeedCoreTree b c) (481 * 10 ^ 26 - 1) (coreUpper - 1)).filter
    fun x => decide (passesCoreSieve x)

theorem checked_middle_core_list {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    middleSievedWindow b c = middleCoreList b c := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

/-- The intermediate window is covered by the existing certified tree. -/
theorem middle_core_cases {b c x a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hxPrime : x.Prime)
    (hxLo : 481 * 10 ^ 26 ≤ x) (hxHi : x < coreUpper)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (ha : 1 ≤ a) (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    x ∈ middleCoreList b c := by
  have hProd : 1 ≤ ∏ d ∈ F, d := Finset.prod_pos fun d hd =>
    (by decide : 0 < (907039141 : ℕ)).trans_le ((available_factors_data hb hc).2.2.2.2 d (hF hd))
  have hxBound : x + 1 ≤ coreUpper := Nat.succ_le_of_lt hxHi
  obtain ⟨hA, hJ⟩ := bounded_successor_exponents (aMax := 97) (jMax := 27)
    ha hProd (hShape ▸ hxBound) (by decide +kernel) (by decide +kernel)
  have hFloor : coreFloor < x := (by decide +kernel : coreFloor < 481 * 10 ^ 26).trans_le hxLo
  have hRaw := near_seed_core_mem_of_shape hb hc hFloor hxHi hF hCard ha hA hJ hShape
  have hxWindow : x ∈ coreTreeWindow (nearSeedCoreTree b c)
      (481 * 10 ^ 26 - 1) (coreUpper - 1) :=
    mem_core_tree_window (near_seed_core_tree_valid b c) hRaw (by omega) (by omega)
  have hSourceLo : 41000000000000000000 < x := hFloor
  have hUpper : x < 851 * 10 ^ 27 := hxHi.trans (by decide +kernel)
  have hxList : x ∈ middleSievedWindow b c := List.mem_filter.mpr
    ⟨hxWindow, decide_eq_true (prime_passes_core_sieve hxPrime hSourceLo hUpper)⟩
  rw [checked_middle_core_list hb hc] at hxList
  exact hxList

private theorem checked_singletons : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    1 ∈ upperMultiplierList b c ∧ ∀ d ∈ availableFactors b c, 2 * d ≤ (851 * 10 ^ 27) →
      d ∈ upperMultiplierList b c := by
  decide +kernel

private theorem checked_pairs : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ u ∈ availableFactors b c, ∀ v ∈ availableFactors b c,
      2 * (u * v) ≤ (851 * 10 ^ 27) → u ≠ v → u * v ∈ upperMultiplierList b c := by
  decide +kernel

private def smallFactors (b c : ℕ) : Finset ℕ :=
  (availableFactors b c).filter fun u => u ≤ (851 * 10 ^ 27) / (2 * (907039141 : ℕ) ^ 2)

private theorem factor_is_small {b c u v w : ℕ} (hu : u ∈ availableFactors b c)
    (hv : 907039141 ≤ v) (hw : 907039141 ≤ w) (hBound : 2 * (u * (v * w)) ≤ (851 * 10 ^ 27)) :
    u ∈ smallFactors b c := by
  have hLower : (907039141 : ℕ) ^ 2 ≤ v * w := by
    rw [pow_two]
    exact Nat.mul_le_mul hv hw
  refine Finset.mem_filter.mpr ⟨hu, (Nat.le_div_iff_mul_le (by decide +kernel)).mpr ?_⟩
  calc
    u * (2 * (907039141 : ℕ) ^ 2) = 2 * (u * (907039141 : ℕ) ^ 2) := by ring
    _ ≤ 2 * (u * (v * w)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left u hLower)
    _ ≤ (851 * 10 ^ 27) := hBound

private theorem checked_triples : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ u ∈ smallFactors b c, ∀ v ∈ smallFactors b c, ∀ w ∈ smallFactors b c,
      2 * (u * (v * w)) ≤ (851 * 10 ^ 27) → u ≠ v → u ≠ w → v ≠ w →
        u * (v * w) ∈ upperMultiplierList b c := by
  decide +kernel

/-- Every admissible small product occurs in the raw multiplier list. -/
theorem upper_multiplier_mem {b c : ℕ} {F : Finset ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (hBound : 2 * (∏ d ∈ F, d) ≤ (851 * 10 ^ 27)) :
    (∏ d ∈ F, d) ∈ upperMultiplierList b c := by
  have hCases : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by omega
  rcases hCases with hZero | hOne | hTwo | hThree
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    exact (checked_singletons b hb c hc).1
  · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp hOne
    rw [Finset.prod_singleton] at hBound ⊢
    exact (checked_singletons b hb c hc).2 u (hF (by simp)) hBound
  · obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hTwo
    have hu := hF (show u ∈ ({u,v} : Finset ℕ) by simp)
    have hv := hF (show v ∈ ({u,v} : Finset ℕ) by simp)
    have huOut : u ∉ ({v} : Finset ℕ) := by simpa using huv
    rw [Finset.prod_insert huOut, Finset.prod_singleton] at hBound ⊢
    exact checked_pairs b hb c hc u hu v hv hBound huv
  · obtain ⟨u,v,w,huv,huw,hvw,rfl⟩ := Finset.card_eq_three.mp hThree
    have hu := hF (show u ∈ ({u,v,w} : Finset ℕ) by simp)
    have hv := hF (show v ∈ ({u,v,w} : Finset ℕ) by simp)
    have hw := hF (show w ∈ ({u,v,w} : Finset ℕ) by simp)
    have huOut : u ∉ ({v,w} : Finset ℕ) := by simp [huv,huw]
    have hvOut : v ∉ ({w} : Finset ℕ) := by simpa using hvw
    rw [Finset.prod_insert huOut, Finset.prod_insert hvOut, Finset.prod_singleton] at hBound ⊢
    have hFloor := (available_factors_data hb hc).2.2.2.2
    have hU := factor_is_small hu (hFloor v hv) (hFloor w hw) hBound
    have hVBound : 2 * (v * (u * w)) ≤ (851 * 10 ^ 27) := by
      calc
        _ = 2 * (u * (v * w)) := by ac_rfl
        _ ≤ (851 * 10 ^ 27) := hBound
    have hWBound : 2 * (w * (u * v)) ≤ (851 * 10 ^ 27) := by
      calc
        _ = 2 * (u * (v * w)) := by ac_rfl
        _ ≤ (851 * 10 ^ 27) := hBound
    have hV := factor_is_small hv (hFloor u hu) (hFloor w hw) hVBound
    have hW := factor_is_small hw (hFloor u hu) (hFloor v hv) hWBound
    exact checked_triples b hb c hc u hU v hV w hW hBound huv huw hvw

private def extraTrialBlocks : List ℕ :=
  [488853807407170213, 211253872385588561, 154731055562242963,
   121799945603083477, 85185166782792949, 62604398918499727,
   46666337502374797, 24007938377173901, 14001165553574581,
   9451887987742667, 6823108752245267, 4692113146824581,
   3077178718445243, 2293025021622799, 1752960767298599,
   1283758252476071, 575462022556073, 23455666736314667111,
   8976829560519647653, 4141894083532956809, 2870525332841294351,
   1749991728970654843, 979555084318357727, 600020821266570359,
   374201847699513077, 234114458510407873, 182482742111096069,
   118537738287963361, 63647484419158427, 36892269827385053,
   21053000370832517, 14340942394831979, 7663063955517629,
   39512852988011559203, 22419804878160067841, 14451272784729803047,
   6867640304893163069, 2447865943057035793, 1504940935518675859,
   768803750939567221, 337015933288453087, 122403346656900521,
   91852498308851437, 65623456118469971, 42706674068522809,
   39424369295671800943, 14474738694733835561, 4556336505894615577,
   1657913864207897993, 628630093323983879, 318972033351117689,
   176937748438554629, 84715519137245489, 24144381952785081301,
   7178426950386078557, 2183773783274889583, 707992818804600227,
   212824448156184019, 12684500090883680419, 2203073076360437783,
   316773187163046517, 228098450046409]

private def extraTrialProduct : ℕ := 47080967408627093739219451787165336507573484087568512542538028274592582968563278865090899095346422339274902816969011463776866840750145029304548336817539184297315174344558020343494117439906643210344803758723607262231232367520765096984603315165447735477815055813224341129788937038925753613409176430746448472590057947447032788001546928303153011527489042740990154641606900595328514827535079230640205978770762854740211020936751366219501129594377097720549191786508215347868129936792486684562278610486925644584181382516887312334131625995282114617914156240096954605252519192325340987632750827686880273772722638874215148109641436437398347310017499901882768829078435158619439322548543841381369986696269232636782983992255602569508004371846634125343464790904639650317475368439153886319709264780723075633312330977128926544507202004997074695391725603616013112747406079461376839564109832382425205168200085278939018756025458450839599240531227983128324896818852638674741025909307113311831430772488764448625819989042522610104306188821619389852315107039654670312605435791515146434278118123788756579

private theorem extra_trial_prod : extraTrialBlocks.prod = extraTrialProduct := by
  decide +kernel

private theorem coprime_of_small_blocks {x : ℕ} (hxPrime : x.Prime)
    (hxLo : 41000000000000000000 < x) : x.Coprime extraTrialProduct := by
  have hBlocks : ∀ d ∈ extraTrialBlocks, 0 < d ∧ d < 41000000000000000000 := by
    decide +kernel
  have hProd (xs : List ℕ) (hs : ∀ d ∈ xs, x.Coprime d) : x.Coprime xs.prod := by
    induction xs with
    | nil => simp
    | cons d ds ih =>
      rw [List.prod_cons]
      exact (hs d (by simp)).mul_right (ih fun r hr => hs r (List.mem_cons_of_mem _ hr))
  rw [← extra_trial_prod]
  apply hProd
  intro d hd
  obtain ⟨hdPos, hdLo⟩ := hBlocks d hd
  exact hxPrime.coprime_iff_not_dvd.mpr fun hDvd =>
    (not_le_of_gt (hdLo.trans hxLo)) (Nat.le_of_dvd hdPos hDvd)

private def passesUpperCoreSieve (x : ℕ) : Prop :=
  x.gcd extraTrialProduct = 1 ∧ squarePower x 2 100 (x - 1) % x = 1 % x

private instance (x : ℕ) : Decidable (passesUpperCoreSieve x) := by
  unfold passesUpperCoreSieve
  infer_instance

/-- The upper window tests only exponents in the stated numeric interval. -/
def upperCoreSievedRow (d : ℕ) : List ℕ :=
  (rawGcdSourceWindow 99 29 (851 * 10 ^ 27) d (coreUpper - 1) (851 * 10 ^ 27 - 1)).filter
    fun x => decide (passesUpperCoreSieve x)

theorem upper_core_mem_of_shape {d x a j : ℕ} (hxPrime : x.Prime)
    (hxLo : coreUpper ≤ x) (hxHi : x < 851 * 10 ^ 27)
    (ha : 1 ≤ a) (hA : a ≤ 99) (hJ : j ≤ 28) (hShape : x + 1 = 2 ^ a * 11 ^ j * d) :
    x ∈ upperCoreSievedRow d := by
  have hLo : 41000000000000000000 < x := (by decide +kernel :
    41000000000000000000 < coreUpper).trans_le hxLo
  have hBits : x - 1 < 2 ^ 100 := (Nat.sub_le x 1).trans_lt (hxHi.trans (by decide +kernel))
  have hSieve : passesUpperCoreSieve x := ⟨coprime_of_small_blocks hxPrime hLo,
    fermat_check_of_prime hxPrime (by decide) (by omega) hBits⟩
  have hForm : 2 ^ (a - 1 + 1) * 11 ^ j * d - 1 = x := by
    rw [Nat.sub_add_cancel ha, ← hShape, Nat.add_sub_cancel]
  have hAt : gcdWindowCandidate (851 * 10 ^ 27) d (a - 1 + 1) j = some x := by
    unfold gcdWindowCandidate
    dsimp only
    rw [hForm]
    exact if_pos ⟨hLo, hxHi, prime_coprime_small_prime_product hxPrime hLo⟩
  have hI : a - 1 ∈ List.range 99 := List.mem_range.mpr (by omega)
  have hK : j ∈ List.range 29 := List.mem_range.mpr (by omega)
  have hUp : x ≤ 851 * 10 ^ 27 - 1 := by omega
  have hLow : coreUpper - 1 < x := (by decide +kernel : coreUpper - 1 < coreUpper).trans_le hxLo
  exact List.mem_filter.mpr
    ⟨mem_raw_gcd_source_window hI hK hAt hForm hLow hUp, decide_eq_true hSieve⟩

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
