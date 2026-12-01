import Erdos1052Z11EarlyNearSeedPrefixExclusion
import Erdos1052Z11SeedIndexDataThrough1294
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11NearPrefixSeedsThrough1294

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open private earlyBinaryCell from Erdos1052Z11EarlyNearSeedPrefixExclusion
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

private def elevenQuotientsThrough1294 : List ℕ :=
  [10435562882433241300872563803074225599067856337761269520746513674376982613985978182161727822298671889921505275902847765173486222689788967931297971423564868320105750002855286729704803559266938444858775298862766026281143763154335874977106055798833257018715312670322948097504210591909982411966126363674569642458507403741210560668797328324578210859658800671614369082702863599445064560662956721635918297391706060526923841859150079068740100294061520710288391331106609983387745670962907215975727410107857794873397083175014406336561067488997966345337695749451108930380708519375706987233390741730978113181415110441381567715284875110914282045351937486439068727514277107488373920407364431587472224764694247536356476193802464853081595394169802460579948161250840195289511728733526020200968736148511983419425627835105596805973178847941639270455396717556326662543293675661418171977756474927036746300290540943412075540832871241872499610576596025737916545523813459315779327311383816482696205538950228802763958058621303444988393780559615346746074133550754238301922178593471413559643087286820441044594533970636328831771519954511514874787746847742501380380496659972983112471828324122588434992418568072481,
   146002385408758790498073035371249673813520217080178606310617709949478759657404607146194394449532644305571038380828244766866828324630848745435886755363182772503363613500794982453932233017156790867655436652712560858005568771322100348783768365399831622311180410831332962258562975778985534005816342806369781389909485719249751081601143914759162444620688858506562509940615211260985434193832557688609214688102509769775447127533711712849201514978244482953370983333014973964818879752815882324350357358769497007629629982884666846463782538565725422895979378320104321476552328044458417270247475344550770973077743555205333970999960616033661618954768815544868865205667754802733110703562932282637131646017492982881397915053402083162004549939030127814637187188309621259902869667526546175158651410932942707681448633154815103323420936605905110308292481145154651972358459074611749193544072883959835581541308178458247995971744380397391907329516032788283725163754408984954668898357461833655359493841413875048048384157722497962283900512355415561649765102065462507717126653016468173670973213300063052074992918528491138950450584909192260420488547370591101756816193322852839626949069207262307745366396755725914009688371974389189481607861805651101944900355557299997142015084280159987109961,
   29907131760129140163233992012268043311338017922426893475481638605789993272920710355199792915706576280868028807809893214847888091803335283655642681369929224027403297705898832995082920609160220760964010194744729963669828057848007768714018481543265257702990035909234223380410433099983098702245181430347184780691574942220941589888669234615408836681500403912267235811734710796643747644454704886031564683671423240103107644323658332611106158790205265416483301070955069264931958693684163029950574004258513122751617291534680693451213792102422921186253004985378945811882932559174078111219321231558054363182001998887536122142094947650439873874493915556826165649689710341567060956069745451034434603761510508487299081607469350034380593989106528434162552118781845185452774400136945186637358133192006680078386705174729033101597980656927976115906490774918683455697844277043692935029021541560018113906208365829042029982746479831256158291045812592010201894954451471339763059690346777136231659933072944359742588991061519080513374356723704904320926646304914229064587737919837610077149843127599723227821019563702652505926154120907085036749012234515651568564385745765863049576432892230578285316537769990189002813385003391989572544100429888492658470794832499858488290912795936228534484611200208729634071560707177589082094448169547542257877856206863463211489555278440361]

private theorem eleven_quotient_mem {e : ℕ} (he : e = 1138 ∨ e = 1214 ∨ e = 1294) :
    (1 + 11 ^ e) / 122 ∈ elevenQuotientsThrough1294 := by
  rcases he with rfl | rfl | rfl <;> decide +kernel

private theorem binary_index_prime_odd : ∀ s ∈ binaryHalvesThrough1294, s.Prime ∧ Odd s := by
  intro s hs
  simp only [binaryHalvesThrough1294, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide +kernel

private def earlySeedCell (p : ℕ) : Bool :=
  (decide (5 < p) && elevenQuotientsThrough1294.all (fun y => decide (y % p ≠ 0))) &&
    binaryHalvesThrough1294.all (earlyBinaryCell p)

private def earlySeedTreeCheck : CoreTree → Bool
  | .leaf values => values.all earlySeedCell
  | .branch _ _ left right => earlySeedTreeCheck left && earlySeedTreeCheck right

private theorem early_cell_of_tree {tree : CoreTree} (hCheck : earlySeedTreeCheck tree = true)
    {p : ℕ} (hp : p ∈ tree.toList) : earlySeedCell p = true := by
  induction tree with
  | leaf values => exact List.all_eq_true.mp hCheck p hp
  | branch size pivot left right ihLeft ihRight =>
    obtain ⟨hLeft, hRight⟩ := Bool.and_eq_true_iff.mp hCheck
    rcases List.mem_append.mp hp with hMem | hMem
    · exact ihLeft hLeft hMem
    · exact ihRight hRight hMem

private theorem early_checked_branch {size pivot : ℕ} {left right : CoreTree}
    (hLeft : earlySeedTreeCheck left = true) (hRight : earlySeedTreeCheck right = true) :
    earlySeedTreeCheck (.branch size pivot left right) = true :=
  Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

private theorem early_near_part_1_checked : earlySeedTreeCheck nearNinePrimeTreePart1 = true := by
  decide +kernel

private theorem early_near_part_2_checked : earlySeedTreeCheck nearNinePrimeTreePart2 = true := by
  decide +kernel

private theorem early_near_part_3_checked : earlySeedTreeCheck nearNinePrimeTreePart3 = true := by
  decide +kernel

private theorem early_near_part_4_checked : earlySeedTreeCheck nearNinePrimeTreePart4 = true := by
  decide +kernel

private theorem early_near_part_5_checked : earlySeedTreeCheck nearNinePrimeTreePart5 = true := by
  decide +kernel

private theorem early_near_part_6_checked : earlySeedTreeCheck nearNinePrimeTreePart6 = true := by
  decide +kernel

private theorem early_near_part_7_checked : earlySeedTreeCheck nearNinePrimeTreePart7 = true := by
  decide +kernel

private theorem early_near_part_8_checked : earlySeedTreeCheck nearNinePrimeTreePart8 = true := by
  decide +kernel

private theorem early_near_tree_checked : earlySeedTreeCheck nearNinePrimeTree = true :=
  @early_checked_branch 7150 52976280099104918601852716301048997 _ _
    (@early_checked_branch 3575 155584290694644343131942246416383 _ _
      (@early_checked_branch 1787 555744822012244173745307767807 _ _
        early_near_part_1_checked
        early_near_part_2_checked)
      (@early_checked_branch 1788 3919552781254213051187031355534927 _ _
        early_near_part_3_checked
        early_near_part_4_checked))
    (@early_checked_branch 3575 2759365161742270170970266233944408063 _ _
      (@early_checked_branch 1787 439898402831351004766838391299663251 _ _
        early_near_part_5_checked
        early_near_part_6_checked)
      (@early_checked_branch 1788 12820296468332833691689467445196020543 _ _
        early_near_part_7_checked
        early_near_part_8_checked))

private theorem early_close_checked : ∀ p ∈ closePrimes, earlySeedCell p = true := by
  decide +kernel

private theorem early_cell_of_catalog {p : ℕ} (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) :
    earlySeedCell p = true :=
  hCat.elim (early_close_checked p) (early_cell_of_tree early_near_tree_checked)

/-- The three normalized eleven seeds avoid both close primes and the near prefix catalog. -/
theorem near_prefix_prime_not_dvd_eleven_through_1294 {e p : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (he : e = 1138 ∨ e = 1214 ∨ e = 1294) : ¬ p ∣ (1 + 11 ^ e) / 122 := by
  have hCell := early_cell_of_catalog hCat
  have hQuotients := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCell).1).2
  have hNonzero := List.all_eq_true.mp hQuotients ((1 + 11 ^ e) / 122) (eleven_quotient_mem he)
  exact fun hDvd => (of_decide_eq_true hNonzero) (Nat.dvd_iff_mod_eq_zero.mp hDvd)

/-- A prime in the near prefix cannot divide the normalized binary seed at any
of the twenty-one listed half-indices. -/
theorem near_prefix_prime_not_dvd_binary_through_1294 {p s : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (hs : s ∈ binaryHalvesThrough1294) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨hsPrime, hsOdd⟩ := binary_index_prime_odd s hs
  have hCell := early_cell_of_catalog hCat
  have hpLo : 5 < p := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCell).1).1
  have hBinary := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hCell).2 s hs
  have hm4 : (2 * s) % 4 = 2 := by
    have hOdd := Nat.odd_iff.mp hsOdd
    omega
  intro hDvd
  have hRaw := hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hOrder := Nat.dvd_iff_mod_eq_zero.mp
    (four_mul_index_dvd_prime_sub_one_of_binary_seed hpPrime hpLo hsPrime hsOdd hRaw)
  rw [earlyBinaryCell, if_pos hOrder] at hBinary
  exact (of_decide_eq_true hBinary) (Nat.dvd_iff_mod_eq_zero.mp hRaw)

#print axioms near_prefix_prime_not_dvd_eleven_through_1294
#print axioms near_prefix_prime_not_dvd_binary_through_1294

end OMA.Erdos1052Z11NearPrefixSeedsThrough1294
