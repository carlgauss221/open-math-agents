import Erdos1052Z11TwelveEighthCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveNinthSourceSieve

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11EighthSourceSieve
  (eighthEarlierCandidates eighthSourcePairs eighth_source_cases eighth_source_candidate_counts)
open OMA.Erdos1052Z11TwelveEighthCandidates
  (twelveEighthCandidates twelveEighthAdditions twelve_eighth_new_values)
open private earlierBlocks earlier_covered block_floor pairTable from Erdos1052Z11EighthSourceSieve
open private smallDivisors from Erdos1052Z11Core46SieveTable

set_option maxRecDepth 29000
set_option maxHeartbeats 15000000

/-- All possible earlier primes used to classify a ninth successor. -/
def ninthEarlierCandidates (b : ℕ) : Finset ℕ :=
  eighthEarlierCandidates b ∪ twelveEighthCandidates b

theorem ninth_earlier_eq {b : ℕ} (hb : b ∈ partners) :
    ninthEarlierCandidates b = eighthEarlierCandidates b ∪ twelveEighthAdditions b := by
  unfold ninthEarlierCandidates
  rw [← twelve_eighth_new_values hb]
  ext d
  simp only [Finset.mem_union, Finset.mem_sdiff]
  by_cases hd : d ∈ eighthEarlierCandidates b <;> simp [hd]

private def eighthLimit : ℕ := 11000000000000000000000000000
private def ninthLimit : ℕ := 13400000000000000000000000000

private def additionalPairTable : List (ℕ × ℕ) :=
  [(1545350439897193424527, 11584243604753822171391901183),
    (2450808588881491496767, 13361259445457982186278408191),
    (35041293895100411982967, 11939830316640933977428243711),
    (96363567882850084585471, 11286871978982464707327047287),
    (101141889185838745468927, 13256869699366256046103199743),
    (16032488606509182822907903, 11286871978982464707327163711),
    (17284992449924083934638093, 12168634684746555089985217471),
    (17406827355001986733872031, 12254406457921398660645909823),
    (50283614423194285887193087, 12168634690413017184700727053),
    (276560670702761272054464511, 12168669510921495970396438483),
    (303664987367161326782788351, 13361259444155098378442687443),
    (574116616797314831217249463, 4592932934378518649737995703)]

private def addedSourceList : List ℕ :=
  [809135113457220315153253,
    35882288079037889932866343,
    574116616797314831217249463,
    642464702228326085603390431,
    934494112332110669968572343]

private def additionalWitness (y : ℕ) : ℕ :=
  match y with
  | 6473080907657762521226023 => 27186059141
  | 142407779968470775466972527 => 107
  | 783242789826589265068348903 => 101
  | 4307835344046240957875918971 => 2251
  | 5139717617826608684827123447 => 269
  | 6315282701910668628184476367 => 1052939
  | 11198689146338958427633065067 => 167
  | 11241379325713836295449736447 => 193
  | 11286870698521377491073679411 => 124541
  | 11286871830892834397639948287 => 359
  | 11286871830892834397640187903 => 373
  | 11286871978982464707263725567 => 6416491
  | 11503162475424477858501168403 => 5039
  | 11503195381455319352816648191 => 97787
  | 11503195381455319352830066687 => 652621
  | 11503195381455319352838439807 => 172781993
  | 11503195381455319352838455053 => 1097
  | 11503195391687075596838339647 => 140222473
  | 11503195397037814573648707583 => 18097
  | 11503195397042976659521516543 => 3947
  | 11584243604753822171234481151 => 2083
  | 11584243604753822171399397247 => 1049
  | 11846547041126060345600302591 => 2799217
  | 11846547196127162634160109503 => 187122736459
  | 11846547196127162634190345951 => 449
  | 11921329569932120797257278083 => 149
  | 11939830160419308420309346573 => 409
  | 11939830160419308420310028287 => 349793190121
  | 11939830160419308420315450781 => 181
  | 11939831514521499105459666943 => 101
  | 11939831514950580883126818343 => 1567
  | 11939831514956656880411213311 => 673091
  | 12168634684746555089985218131 => 1567
  | 12168634690413017184700698013 => 101
  | 12168669510921495970402926463 => 1231
  | 12254406457921398660479435647 => 251
  | 12343088992756984035562548031 => 69677579289223
  | 12531884637225428241093628927 => 6103454486419
  | 12630564136641913039666085887 => 631
  | 12630565403821337256368953087 => 223
  | 12630565552424841787522503427 => 103
  | 12630565568763198408104885527 => 2477
  | 12630565568763198408104929087 => 1184303
  | 12630565568763198408105013303 => 137
  | 12630565569540926286779488207 => 157351
  | 12872642109812441245605164287 => 349
  | 12872642127255797390171439103 => 743
  | 12963339062925115938358427647 => 6307969693
  | 12963339062925115938501747967 => 233
  | 12963339062925115938535480831 => 107
  | 12963339062925115938542974207 => 379
  | 13057153302315427966686314167 => 353
  | 13057153302315427966700018143 => 311
  | 13256868369351963298902309943 => 197
  | 13256869525429231111421023231 => 5801
  | 13256869699366256046103330111 => 17047
  | 13340554857849044952002769727 => 227
  | 13340554857849044952002843647 => 101
  | 13361221037066885257078669183 => 1109
  | 13361221037066885257305311863 => 36929
  | 13361221037066885257305428947 => 29235076999
  | 13361257649133486250522572031 => 107
  | 13361259270151309493069975551 => 139
  | 13361259270151309493070020431 => 109
  | 13361259439242960253088067151 => 373783
  | 13361259439242960253090638643 => 119753749
  | 13361259444642061125929136127 => 2287
  | 13361259445457982186283838671 => 3710543
  | 13361259445464781062113014783 => 1049
  | 13361259445464781526458247167 => 239
  | _ => 1

private def additionalPairs (b : ℕ) : Finset (ℕ × ℕ) :=
  additionalPairTable.toFinset.filter fun p => p.1 ∈ eighthEarlierCandidates b ∪ twelveEighthAdditions b

/-- A possible earlier source and ninth prime in the twelve-exterior case. -/
def ninthSourcePairs (b : ℕ) : Finset (ℕ × ℕ) :=
  eighthSourcePairs b ∪ additionalPairs b

private def witness (y : ℕ) : ℕ :=
  match smallDivisors.find? (fun d => y % d == 0) with
  | some d => d
  | none => additionalWitness y

private def cell (d y : ℕ) : Bool :=
  if y < ninthLimit then
    let q := witness y
    decide ((2 ≤ q ∧ q < y ∧ q ∣ y) ∨ (d, y) ∈ additionalPairTable)
  else true

private def newSourceRow (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 8).all fun j =>
      let base := 2 ^ a * 11 ^ j
      addedSourceList.all fun d => cell d (base * d - 1)
  else true

-- Old sources need checking only in the part of the ninth range above the eighth cutoff.
private def outerRow (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 8).all fun j =>
      let base := 2 ^ a * 11 ^ j
      earlierBlocks.all fun block =>
        if base * block.1 ≤ ninthLimit ∧ eighthLimit < base * block.2.foldl max 0 then
          block.2.all fun d =>
            if eighthLimit < base * d then cell d (base * d - 1) else true
        else true
  else true

private theorem source_list_covers :
    ∀ b ∈ partners, twelveEighthAdditions b ⊆ addedSourceList.toFinset := by
  decide +kernel

private theorem block_ceiling :
    ∀ block ∈ earlierBlocks.toFinset, ∀ d ∈ block.2.toFinset, d ≤ block.2.foldl max 0 := by
  decide +kernel

private theorem new_source_checked (a : Fin 28) : newSourceRow a = true := by
  fin_cases a <;> decide +kernel

private theorem outer_checked (a : Fin 28) : outerRow a = true := by
  fin_cases a <;> decide +kernel

private theorem new_source_cell {b d y a j : ℕ} (hb : b ∈ partners)
    (hd : d ∈ twelveEighthAdditions b) (haLo : 1 ≤ a) (haHi : a ≤ 27) (hj : j ≤ 7)
    (hEq : y + 1 = 2 ^ a * 11 ^ j * d) : cell d y = true := by
  have hdList := List.mem_toFinset.mp (source_list_covers b hb hd)
  have hRow := new_source_checked ⟨a, by omega⟩
  change newSourceRow a = true at hRow
  rw [newSourceRow, if_pos (show 0 < a from haLo)] at hRow
  have hCol := List.all_eq_true.mp hRow j (List.mem_range.mpr (by omega : j < 8))
  have hCell := List.all_eq_true.mp hCol d hdList
  change cell d (2 ^ a * 11 ^ j * d - 1) = true at hCell
  rwa [← hEq, Nat.add_sub_cancel] at hCell

private theorem outer_cell {b d y a j : ℕ} (hb : b ∈ partners)
    (hd : d ∈ eighthEarlierCandidates b) (haLo : 1 ≤ a) (haHi : a ≤ 27) (hj : j ≤ 7)
    (hEq : y + 1 = 2 ^ a * 11 ^ j * d) (hyLo : eighthLimit ≤ y)
    (hyHi : y < ninthLimit) : cell d y = true := by
  have hdList := (List.mem_filter.mp (List.mem_toFinset.mp (earlier_covered b hb hd))).1
  obtain ⟨block, hBlock, hdBlock⟩ := List.mem_flatMap.mp hdList
  have hdLo := block_floor block (List.mem_toFinset.mpr hBlock) d (List.mem_toFinset.mpr hdBlock)
  have hdHi := block_ceiling block (List.mem_toFinset.mpr hBlock) d (List.mem_toFinset.mpr hdBlock)
  have hCap : 2 ^ a * 11 ^ j * d ≤ ninthLimit := hEq ▸ Nat.succ_le_of_lt hyHi
  have hFloor : eighthLimit < 2 ^ a * 11 ^ j * d := hEq ▸ Nat.lt_succ_of_le hyLo
  have hBox : 2 ^ a * 11 ^ j * block.1 ≤ ninthLimit ∧
      eighthLimit < 2 ^ a * 11 ^ j * block.2.foldl max 0 :=
    ⟨(Nat.mul_le_mul_left _ hdLo).trans hCap, hFloor.trans_le (Nat.mul_le_mul_left _ hdHi)⟩
  have hRow := outer_checked ⟨a, by omega⟩
  change outerRow a = true at hRow
  rw [outerRow, if_pos (show 0 < a from haLo)] at hRow
  have hCol := List.all_eq_true.mp hRow j (List.mem_range.mpr (by omega : j < 8))
  have hBlockRow := List.all_eq_true.mp hCol block hBlock
  rw [if_pos hBox] at hBlockRow
  have hCell := List.all_eq_true.mp hBlockRow d hdBlock
  rw [if_pos hFloor] at hCell
  change cell d (2 ^ a * 11 ^ j * d - 1) = true at hCell
  rwa [← hEq, Nat.add_sub_cancel] at hCell

/-- Classify a ninth prime with a bounded successor of the stated form. -/
theorem ninth_source_cases {b d y a j : ℕ} (hb : b ∈ partners)
    (hd : d ∈ ninthEarlierCandidates b) (haLo : 1 ≤ a) (haHi : a ≤ 27) (hj : j ≤ 7)
    (hEq : y + 1 = 2 ^ a * 11 ^ j * d) (hyHi : y < 13400000000000000000000000000)
    (hPrime : y.Prime) : (d, y) ∈ ninthSourcePairs b := by
  by_cases hPrevious : d ∈ eighthEarlierCandidates b ∧ y < eighthLimit
  · exact Finset.mem_union_left _
      (eighth_source_cases hb hPrevious.1 haLo haHi hj hEq hPrevious.2 hPrime)
  · have hd' := ninth_earlier_eq hb ▸ hd
    have hCell : cell d y = true := by
      rcases Finset.mem_union.mp hd' with hdOld | hdAdd
      · have hyLo : eighthLimit ≤ y := le_of_not_gt (fun hy => hPrevious ⟨hdOld, hy⟩)
        exact outer_cell hb hdOld haLo haHi hj hEq hyLo hyHi
      · exact new_source_cell hb hdAdd haLo haHi hj hEq
    have hChecked : (2 ≤ witness y ∧ witness y < y ∧ witness y ∣ y) ∨
        (d, y) ∈ additionalPairTable :=
      of_decide_eq_true (by simpa only [cell, if_pos (show y < ninthLimit from hyHi)] using hCell)
    rcases hChecked with ⟨hLo, hHi, hDiv⟩ | hPair
    · exact (Nat.not_prime_of_dvd_of_lt hDiv hLo hHi hPrime).elim
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hPair, hd'⟩)

private theorem earlier_card {b : ℕ} (hb : b ∈ partners) :
    (ninthEarlierCandidates b).card = (eighthEarlierCandidates b).card + (twelveEighthAdditions b).card := by
  rw [ninth_earlier_eq hb]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro d hdOld hdNew
  have hDiff : d ∈ twelveEighthCandidates b \ eighthEarlierCandidates b :=
    (twelve_eighth_new_values hb).symm ▸ hdNew
  exact (Finset.mem_sdiff.mp hDiff).2 hdOld

private theorem pairs_disjoint (b : ℕ) : Disjoint (eighthSourcePairs b) (additionalPairs b) := by
  apply Finset.disjoint_left.mpr
  intro p hpOld hpNew
  have hCheck : ∀ p ∈ additionalPairTable.toFinset, p ∉ pairTable.toFinset := by
    decide +kernel
  exact hCheck p (Finset.mem_filter.mp hpNew).1 (Finset.mem_filter.mp hpOld).1

private theorem additional_pair_counts :
    (additionalPairs 57541523965341613).card = 11 ∧
      (additionalPairs 57541523968855453).card = 11 := by
  constructor <;> decide +kernel

/-- Sizes of the earlier-source and possible ninth-pair lists for both profiles. -/
theorem ninth_source_candidate_counts :
    (ninthEarlierCandidates 57541523965341613).card = 337 ∧
      (ninthEarlierCandidates 57541523968855453).card = 326 ∧
      (ninthSourcePairs 57541523965341613).card = 244 ∧
      (ninthSourcePairs 57541523968855453).card = 235 := by
  have hb₁ : 57541523965341613 ∈ partners := by decide +kernel
  have hb₂ : 57541523968855453 ∈ partners := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [earlier_card hb₁, eighth_source_candidate_counts.1]
    decide +kernel
  · rw [earlier_card hb₂, eighth_source_candidate_counts.2.1]
    decide +kernel
  · rw [ninthSourcePairs, Finset.card_union_of_disjoint (pairs_disjoint _),
      eighth_source_candidate_counts.2.2.1, additional_pair_counts.1]
  · rw [ninthSourcePairs, Finset.card_union_of_disjoint (pairs_disjoint _),
      eighth_source_candidate_counts.2.2.2, additional_pair_counts.2]

end OMA.Erdos1052Z11TwelveNinthSourceSieve
