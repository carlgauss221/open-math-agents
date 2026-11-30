import Erdos1052Z11NearFourthThresholdArithmetic
import Erdos1052Z11NearThirdCandidates
import Erdos1052Z11NearThirdChecks

namespace OMA.Erdos1052Z11NearFourthThresholds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates nearMinimumCandidateList)
open OMA.Erdos1052Z11NearMinimumSupport (excludedFactor availableFactors)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearThirdChecks (near_third_checks)
open OMA.Erdos1052Z11NearThirdData (closeThirdLimit)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private def afterTwo (b c p q : ℕ) : ℕ × ℕ :=
  extendProducts (extendProducts (nearProducts b c) p) q

private def maximum : ℕ := 125 * 10 ^ 22

/-- The pairs needing a direct check, with their two integer cutoffs. -/
private def exceptionRows (b c : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if b = 57541523965341613 ∧ c = 25364273089539473407 then
    {(111400390403704158943, 2721148123422585257983, 11777584364312653815294, 11889609063354537348171),
     (111400390403704158943, 3011361496229313396223, 8310943240472824647635, 8366570514604256235951),
     (111400390403704158943, 4380161736887551497871, 4462354915131478947821, 4478342076553036191832),
     (117845041088275939327, 1197513616878056488663, 9238316424130914657968, 9307101986646351823411),
     (117845041088275939327, 1371287748987116736511, 4671437766901240272694, 4688961118948108828191),
     (117845041088275939327, 1534538522631621049663, 3428806239261191061354, 3438237479358219167349),
     (117845041088275939327, 1545350439897193424527, 3376028954292996139541, 3385171704444562712698),
     (117845041088275939327, 1684930904856882839551, 2858676273128557644624, 2865228882587546179172),
     (117845041088275939327, 1729323243444820508671, 2739369436067073168433, 2745385937128174993974),
     (117845041088275939327, 1994594657339799240703, 2262681959750784905553, 2266785170881011357252),
     (177917354031751407391, 314422407899058274303, 1592341143336245055204, 1594372170860606390429),
     (177917354031751407391, 342821937246779184127, 1121736645795567418857, 1122744184431992397317),
     (177917354031751407391, 383634630657928331263, 832089230632417290101, 832643497582252731446),
     (177917354031751407391, 421232720687428272127, 697128187904214368563, 697517195022772973536),
     (177917354031751407391, 487300670404803166207, 569372353987595030502, 569631820075837284636),
     (177917354031751407391, 498650091216252698623, 554622932509872788213, 554869127023784087599),
     (222800780807521697791, 314422407899058274303, 568091858404265603160, 568350158482470935795),
     (222800780807521697791, 342821937246779184127, 494132811341474574377, 494328222376873388832),
     (222800780807521697791, 383634630657928331263, 428436759987402015816, 428583656782038215168)}
  else if b = 57541523965341613 ∧ c = 40509232342592651263 then
    {(62331255119565671263, 177917354031751407391, 399213028273234533855, 399340565838515126348),
     (62331255119565671263, 222800780807521697791, 274936700877445389736, 274997186332774120161),
     (70243201813508792023, 104485412229994807747, 2763469429545391983353, 2769592376637503750480),
     (70243201813508792023, 111400390403704158943, 1046081170059397154327, 1046957331940035632031),
     (70243201813508792023, 117845041088275939327, 691152746374976152936, 691535111488191984306),
     (70243201813508792023, 177917354031751407391, 231911440929632363830, 231954475246900032093),
     (81018465710462545231, 104485412229994807747, 443409451631191730834, 443566796999367165663),
     (81018465710462545231, 111400390403704158943, 350958876426841535723, 351057441807111859950),
     (81018465710462545231, 117845041088275939327, 299379139340551930662, 299450858812860877398),
     (104485412229994807747, 111400390403704158943, 177888848542619114503, 177914167699764338116),
     (104485412229994807747, 117845041088275939327, 163601931947374227271, 163623347223948254444),
     (111400390403704158943, 117845041088275939327, 149109472250100926141, 149127261279882963148)}
  else if b = 57541523968855453 ∧ c = 25364273089539473407 then
    {(117845041088275939327, 1197513616878056488663, 9238225850730806686407, 9307010059470335096147),
     (117845041088275939327, 1371287748987116736511, 4671414607984324218971, 4688937785959733798976),
     (117845041088275939327, 1534538522631621049663, 3428793762450941738211, 3438224933816520448046),
     (117845041088275939327, 1545350439897193424527, 3376016858620146631566, 3385159543169634279060),
     (117845041088275939327, 1684930904856882839551, 2858667600556853847786, 2865220170212091688197),
     (117845041088275939327, 1729323243444820508671, 2739361472287847095372, 2745377938328748547297),
     (117845041088275939327, 1994594657339799240703, 2262676526431230493427, 2266779717837743990499),
     (177917354031751407391, 314422407899058274303, 1592338452478356652515, 1594369473133979767855),
     (177917354031751407391, 342821937246779184127, 1121735310428807204060, 1122742846665315876693),
     (177917354031751407391, 383634630657928331263, 832088495850125184383, 832642761820736312798),
     (177917354031751407391, 421232720687428272127, 697127672148286405912, 697516678691086823196),
     (177917354031751407391, 487300670404803166207, 569372009945366348117, 569631475719973409244),
     (222800780807521697791, 314422407899058274303, 568091515907770693089, 568349815674452614560),
     (222800780807521697791, 342821937246779184127, 494132552218201632730, 494327963048612861484),
     (222800780807521697791, 383634630657928331263, 428436565185802803727, 428583461846834082254)}
  else if b = 57541523968855453 ∧ c = 40509232342592651263 then
    {(62331255119565671263, 177917354031751407391, 399212859140180628856, 399340396597377278971),
     (62331255119565671263, 222800780807521697791, 274936620657092156860, 274997106077120415571),
     (70243201813508792023, 104485412229994807747, 2763461325025020399978, 2769584236163449724616),
     (70243201813508792023, 117845041088275939327, 691152239422766604687, 691534603974907079139),
     (70243201813508792023, 177917354031751407391, 231911383852321400833, 231954418148404165973),
     (81018465710462545231, 104485412229994807747, 443409242976117477815, 443566588196182732721),
     (81018465710462545231, 117845041088275939327, 299379044222664562561, 299450763649395044892),
     (104485412229994807747, 117845041088275939327, 163601903542292510856, 163623318811429676691)}
  else
    ∅

private def exceptionPairs (b c : ℕ) : Finset (ℕ × ℕ) :=
  (exceptionRows b c).image fun row => (row.1,row.2.1)

private def thirdGuard (b c p q floor r : ℕ) : Prop :=
  let used := (insert p (availableFactors b c)).filter fun d => d ∣ p + 1 ∨ d ∣ q + 1
  q < r ∧ floor < r ∧ r < 256 * floor + 1 ∧ ¬ excludedFactor c ∣ r + 1 ∧
    ∀ d ∈ used, ¬ d ∣ r + 1

private instance (b c p q floor r : ℕ) : Decidable (thirdGuard b c p q floor r) := by
  unfold thirdGuard
  infer_instance

private def rawThirdList (b c p q : ℕ) : List ℕ :=
  nearEightCoreList b c 4 ++
    ((nearEightSourceList b c 4).filter fun pair =>
      decide (pair.1 = p ∨ pair.1 = q)).map Prod.snd

private theorem third_mem_data {b c p q r : ℕ} (hr : r ∈ nearThirdCandidates b c p q) :
    (r ∈ nearEightCoreCandidates b c 4 ∨
      (p,r) ∈ nearEightSourcePairs b c 4 ∨ (q,r) ∈ nearEightSourcePairs b c 4) ∧
    thirdGuard b c p q (lowerThreshold (afterTwo b c p q)) r := by
  unfold nearThirdCandidates at hr
  obtain ⟨hRaw, hGuard⟩ := Finset.mem_filter.mp hr
  refine ⟨?_, hGuard⟩
  rcases Finset.mem_union.mp hRaw with hCore | hSource
  · exact Or.inl hCore
  · obtain ⟨⟨d, value⟩, hPair, hValue⟩ := Finset.mem_image.mp hSource
    change value = r at hValue
    subst value
    obtain ⟨hListed, hParent⟩ := Finset.mem_filter.mp hPair
    rcases hParent with hP | hQ
    · exact Or.inr (Or.inl (hP ▸ hListed))
    · exact Or.inr (Or.inr (hQ ▸ hListed))

private theorem raw_list_mem {b c p q r : ℕ}
    (h : r ∈ nearEightCoreCandidates b c 4 ∨
      (p,r) ∈ nearEightSourcePairs b c 4 ∨ (q,r) ∈ nearEightSourcePairs b c 4) :
    r ∈ rawThirdList b c p q := by
  unfold rawThirdList
  apply List.mem_append.mpr
  have supplied {d : ℕ} (hParent : d = p ∨ d = q)
      (hPair : (d,r) ∈ nearEightSourcePairs b c 4) :
      r ∈ ((nearEightSourceList b c 4).filter fun pair =>
        decide (pair.1 = p ∨ pair.1 = q)).map Prod.snd :=
    List.mem_map.mpr ⟨(d,r), List.mem_filter.mpr
      ⟨List.mem_toFinset.mp hPair, decide_eq_true hParent⟩, rfl⟩
  rcases h with hCore | hFirst | hSecond
  · exact Or.inl (List.mem_toFinset.mp hCore)
  · exact Or.inr (supplied (Or.inl rfl) hFirst)
  · exact Or.inr (supplied (Or.inr rfl) hSecond)

private theorem checked_exception_rows : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ row ∈ exceptionRows b c,
      lowerThreshold (afterTwo b c row.1 row.2.1) = row.2.2.1 ∧
      criticalLower (afterTwo b c row.1 row.2.1) maximum = row.2.2.2 ∧
      (rawThirdList b c row.1 row.2.1).all (fun r =>
        decide (thirdGuard b c row.1 row.2.1 row.2.2.1 r → row.2.2.2 < r)) = true := by
  decide +kernel

private theorem critical_lt_of_exception {b c p q r : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hPair : (p,q) ∈ exceptionPairs b c) (hr : r ∈ nearThirdCandidates b c p q) :
    criticalLower (afterTwo b c p q) maximum < r := by
  obtain ⟨⟨p',q',floor,crit⟩, hRow, hEq⟩ := Finset.mem_image.mp hPair
  have ⟨hp,hq⟩ : p' = p ∧ q' = q := Prod.mk.inj hEq
  subst p'
  subst q'
  have ⟨hFloor,hCrit,hRowCheck⟩ := checked_exception_rows b hb c hc (p,q,floor,crit) hRow
  obtain ⟨hRaw,hGuard⟩ := third_mem_data hr
  change lowerThreshold (afterTwo b c p q) = floor at hFloor
  change criticalLower (afterTwo b c p q) maximum = crit at hCrit
  have hCheck : thirdGuard b c p q floor r → crit < r :=
    of_decide_eq_true (List.all_eq_true.mp hRowCheck r (raw_list_mem hRaw))
  rw [hFloor] at hGuard
  rw [hCrit]
  exact hCheck hGuard

private def outsideParentSources : Finset (ℕ × ℕ) :=
  {(91093684069060194970621,728749472552481559764967),
    (404567556728610157576627,809135113457220315153253),
    (442706750321874050220031,885413500643748100440061),
    (1377791971544535448930687,2755583943089070897861373)}

private def pairChecked (b c p q : ℕ) : Prop :=
  let S := afterTwo b c p q
  let floor := lowerThreshold S
  0 < S.2 ∧ (maximum + 2) * S.1 < 2 * (maximum + 1) * S.2 ∧ 4 * 10 ^ 19 ≤ floor ∧
    (criticalLower S maximum ≤ max q floor ∨ (p,q) ∈ exceptionPairs b c) ∧
    ∀ edge ∈ outsideParentSources,
      (edge.1 = p ∨ edge.1 = q) → ¬ thirdGuard b c p q floor edge.2

private instance (b c p q : ℕ) : Decidable (pairChecked b c p q) := by
  unfold pairChecked
  infer_instance

private theorem checked_first_near (i : Fin (nearMinimumCandidateList 57541523965341613 25364273089539473407).length) :
    let p := (nearMinimumCandidateList 57541523965341613 25364273089539473407).get i
    ∀ q ∈ nearSecondCandidates 57541523965341613 25364273089539473407 p, pairChecked 57541523965341613 25364273089539473407 p q := by
  fin_cases i <;> decide +kernel

private theorem checked_first_farther (i : Fin (nearMinimumCandidateList 57541523965341613 40509232342592651263).length) :
    let p := (nearMinimumCandidateList 57541523965341613 40509232342592651263).get i
    ∀ q ∈ nearSecondCandidates 57541523965341613 40509232342592651263 p, pairChecked 57541523965341613 40509232342592651263 p q := by
  fin_cases i <;> decide +kernel

private theorem checked_second_near (i : Fin (nearMinimumCandidateList 57541523968855453 25364273089539473407).length) :
    let p := (nearMinimumCandidateList 57541523968855453 25364273089539473407).get i
    ∀ q ∈ nearSecondCandidates 57541523968855453 25364273089539473407 p, pairChecked 57541523968855453 25364273089539473407 p q := by
  fin_cases i <;> decide +kernel

private theorem checked_second_farther (i : Fin (nearMinimumCandidateList 57541523968855453 40509232342592651263).length) :
    let p := (nearMinimumCandidateList 57541523968855453 40509232342592651263).get i
    ∀ q ∈ nearSecondCandidates 57541523968855453 40509232342592651263 p, pairChecked 57541523968855453 40509232342592651263 p q := by
  fin_cases i <;> decide +kernel

private theorem checked_pair {b c p q : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p) :
    pairChecked b c p q := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hp)
  rw [← hi] at hq ⊢
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact checked_first_near i q hq
  · exact checked_first_farther i q hq
  · exact checked_second_near i q hq
  · exact checked_second_farther i q hq

/-- The three selected exterior primes leave a positive deficit and a bounded next threshold. -/
theorem near_fourth_threshold_bounds {b c p q r : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) :
    let R := extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r
    0 < R.2 ∧ R.1 < 2 * R.2 ∧ 4 * 10 ^ 19 ≤ lowerThreshold R ∧ lowerThreshold R ≤ 125 * 10 ^ 22 := by
  obtain ⟨hB,hScale,hLow,hRoute,-⟩ := checked_pair hb hc hp hq
  have hGuard := (third_mem_data hr).2
  have hR0 : 0 < r := (Nat.zero_le q).trans_lt hGuard.1
  have hCritical : criticalLower (afterTwo b c p q) maximum < r := by
    rcases hRoute with hDirect | hException
    · exact hDirect.trans_lt (max_lt_iff.mpr ⟨hGuard.1,hGuard.2.1⟩)
    · exact critical_lt_of_exception hb hc hException hr
  exact threshold_bounds_of_critical hB hScale hLow hR0 hCritical

private theorem core_parent_check : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ r ∈ nearEightCoreCandidates b c 4, r < 302 * 10 ^ 22 → r ∈ nearEightParents b c 4 := by
  decide +kernel

private theorem source_parent_check : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ edge ∈ nearEightSourcePairs b c 4, edge.2 < 302 * 10 ^ 22 →
      edge.2 ∉ nearEightParents b c 4 → edge ∈ outsideParentSources := by
  decide +kernel

/-- Every third minimum in the catalogue is in the fourth-minimum parent list. -/
theorem near_fourth_third_parent_mem {b c p q r : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) : r ∈ nearEightParents b c 4 := by
  obtain ⟨hCatalogue,hGuard⟩ := third_mem_data hr
  have hHi : r < closeThirdLimit b c p q := hGuard.2.2.1
  have hCap := hHi.trans_le (near_third_checks hb hc hp hq).2.1
  have supplyParent {d : ℕ} (hd : d = p ∨ d = q)
      (hSource : (d,r) ∈ nearEightSourcePairs b c 4) : r ∈ nearEightParents b c 4 := by
    by_contra hOut
    have hEdge := source_parent_check b hb c hc (d,r) hSource hCap hOut
    exact (checked_pair hb hc hp hq).2.2.2.2 (d,r) hEdge hd hGuard
  rcases hCatalogue with hCore | hSource | hSource
  · exact core_parent_check b hb c hc r hCore hCap
  · exact supplyParent (Or.inl rfl) hSource
  · exact supplyParent (Or.inr rfl) hSource

end OMA.Erdos1052Z11NearFourthThresholds
