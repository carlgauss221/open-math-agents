import Erdos1052Z11EighthSourcePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveNinthSourcePrimes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private prime_2 prime_3 prime_5 prime_7 from Erdos1052Z11Core46CandidatePrimes
open private prime_11 prime_13 prime_17 prime_19 from Erdos1052Z11Core46CandidatePrimes
open private prime_23 prime_29 prime_31 prime_37 from Erdos1052Z11Core46CandidatePrimes
open private prime_41 prime_43 prime_53 prime_59 from Erdos1052Z11Core46CandidatePrimes
open private prime_61 prime_73 prime_97 prime_103 from Erdos1052Z11Core46CandidatePrimes
open private prime_113 prime_127 prime_137 prime_139 from Erdos1052Z11Core46CandidatePrimes
open private prime_151 prime_179 prime_229 prime_239 from Erdos1052Z11Core46CandidatePrimes
open private prime_251 prime_281 prime_311 prime_313 from Erdos1052Z11Core46CandidatePrimes
open private prime_367 prime_421 prime_643 prime_683 from Erdos1052Z11Core46CandidatePrimes
open private prime_3089 prime_10499 from Erdos1052Z11Core46CandidatePrimes
open private prime_907 prime_3793 prime_809135113457220315153253 prime_35882288079037889932866343 from Erdos1052Z11EighthSourcePrimes
open private prime_574116616797314831217249463 prime_642464702228326085603390431 prime_934494112332110669968572343 prime_1037574768486281873576599543 from Erdos1052Z11EighthSourcePrimes
open private prime_1284929515990867631932305631 prime_1328327049848408093126950207 prime_1359264299762283559165841407 prime_1410858855826374117932972851 from Erdos1052Z11EighthSourcePrimes
open private prime_1426665307332980379737391103 prime_1437899279701581252825972727 prime_1492478919787482234398703607 prime_1492478939369582110051401727 from Erdos1052Z11EighthSourcePrimes
open private prime_1531800807240174832559929453 prime_1578820675476863719395963907 prime_1670157430682247773284801021 prime_1670157430683097690807311871 from Erdos1052Z11EighthSourcePrimes
open private prime_1766778107668490611957121023 prime_1826449693541561128049556991 prime_1977111708865874379845894143 prime_2212485364591954434853940431 from Erdos1052Z11EighthSourcePrimes
open private prime_2296466467189259245050674407 prime_2410339703518538781618601807 prime_2410339945339319281109694463 prime_2429319867151888850113232851 from Erdos1052Z11EighthSourcePrimes
open private prime_2511368328619646551068120271 prime_2565876817137006391970262013 prime_2569859066644406600211365887 prime_2569859066894998827709819453 from Erdos1052Z11EighthSourcePrimes
open private prime_2569859066896306589611829203 prime_2697289096676416030439112703 prime_2697289096676416030441995583 prime_2718520784984928352534003711 from Erdos1052Z11EighthSourcePrimes
open private prime_2718528599690577272288073343 prime_3042167377543235328242872543 prime_3063601614480349665119858911 prime_3218151321585865808921575423 from Erdos1052Z11EighthSourcePrimes
open private prime_3218151321585865808921710591 prime_3264288325578856991671578541 prime_3314217381357307777855255807 prime_3314217424841564011525832527 from Erdos1052Z11EighthSourcePrimes
open private prime_3340314817537827373267505107 prime_3533546105751552082657070803 prime_3533556216764842611815888503 prime_3737976819374759778113880031 from Erdos1052Z11EighthSourcePrimes
open private prime_3737976819510993666646257151 prime_3954223415748317048403918847 prime_3954223415892432236413179253 prime_4010901635153202036790995187 from Erdos1052Z11EighthSourcePrimes
open private prime_4424970725248026678168387583 prime_4424970731244180352873791487 prime_4424970731244446436718277887 prime_4456147802880508603859975863 from Erdos1052Z11EighthSourcePrimes
open private prime_4456147802880508603874143027 prime_4592932934376181376493847807 prime_4680947376852168449317658623 prime_4858639310601716022375648127 from Erdos1052Z11EighthSourcePrimes
open private prime_4858639310898414475573528567 prime_4858639734602948666612252671 prime_4858639798171279711483768831 prime_4858639798348357074211561471 from Erdos1052Z11EighthSourcePrimes
open private prime_5022736657239293102141554687 prime_5139717611178090846084979711 prime_5139717617826608684827123711 prime_5751581240390527653706202623 from Erdos1052Z11EighthSourcePrimes
open private prime_5751597698518907286824419327 prime_5751597698521488329760757567 prime_5969915158320466988714292223 prime_6315282150950576649218244607 from Erdos1052Z11EighthSourcePrimes
open private prime_6315282701910668628184480063 prime_6315282784381599204052443247 prime_6315282784770462923889354643 prime_6315282784770462923889996031 from Erdos1052Z11EighthSourcePrimes
open private prime_6481669531462557969179205631 prime_6680629722732390531056507383 prime_7056161247126767577918820351 prime_7067112430673962447915712467 from Erdos1052Z11EighthSourcePrimes
open private prime_7253307397273584438781935571 prime_7728448286428262453121521503 prime_7759724383738823648377626367 prime_7846659190331392088558534611 from Erdos1052Z11EighthSourcePrimes
open private prime_8208634058831152289192869843 prime_8365936349658949314477522943 prime_8365960288759031544398692351 prime_8485874533877848937342931967 from Erdos1052Z11EighthSourcePrimes
open private prime_8849941462488892873413492691 prime_9185864946837202398863163391 prime_9717279583533462051379390627 prime_9717279596696714317297323421 from Erdos1052Z11EighthSourcePrimes
open private prime_9966989365190865825701024767 prime_10045473314478586204262854327 prime_10279436266952269594834875151 prime_10279436267579995310767726591 from Erdos1052Z11EighthSourcePrimes
open private prime_10626616398787264745015472127 prime_10874114251030152521476734847 from Erdos1052Z11EighthSourcePrimes
open private prime_373 from Erdos1052Z11FifthCorePrimes
open private prime_199 prime_379 prime_1093 prime_3019 from Erdos1052Z11FifthSourcePrimes
open private prime_1149339649797187947661 prime_17520646718308761651703 prime_35041293895100411982967 prime_53917788955420250865421 from Erdos1052Z11FifthSourcePrimes
open private prime_57036999860165631842623 prime_60336660955433136406351 prime_87762416054060474957647 prime_114073999773451109268991 from Erdos1052Z11FifthSourcePrimes
open private prime_117926762237962366222207 prime_239461034749679768948911 prime_255308116139494302809983 prime_271981677421906042716751 from Erdos1052Z11FifthSourcePrimes
open private prime_371358321973635051420991 prime_571404709088399468910847 prime_791219425227363033347071 prime_855944496988117465063423 from Erdos1052Z11FifthSourcePrimes
open private prime_1186191341455798014309631 from Erdos1052Z11FifthSourcePrimes
open private prime_307 prime_467 prime_491 prime_1223 from Erdos1052Z11FourthHighCorePrimes
open private prime_1297 from Erdos1052Z11FourthHighCorePrimes
open private prime_6883 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_2339 from Erdos1052Z11SeventhCorePrimes
open private prime_523 prime_4783 prime_404567556728610157576627 prime_728749472552481559764967 from Erdos1052Z11SeventhSourcePrimes
open private prime_2755583943089070897861373 prime_4485286009879736241608293 prime_6167267644844684101399447 prime_11883466318528263000948733 from Erdos1052Z11SeventhSourcePrimes
open private prime_13048104926408262818290171 prime_17406827355001986733872031 prime_20077021944635190175105951 prime_39840329675030070762101143 from Erdos1052Z11SeventhSourcePrimes
open private prime_42477009348858874543401343 prime_71764577099664353902156183 prime_84953774530779011018129053 prime_101276086429102468268425087 from Erdos1052Z11SeventhSourcePrimes
open private prime_102008999940140363930354167 prime_109560895614479035528118143 prime_113332928082399756856262623 prime_116811764041513833746071543 from Erdos1052Z11SeventhSourcePrimes
open private prime_116811775709361904994354047 prime_122604049848928001383596031 prime_129696846060785234197074943 prime_131639131872202524673119103 from Erdos1052Z11SeventhSourcePrimes
open private prime_146279605526630264041177087 prime_147310671169603590210715471 prime_151832478456303625699238761 prime_151832491706264880603067903 from Erdos1052Z11SeventhSourcePrimes
open private prime_151832493698463421160375167 prime_160616191606226419268826367 prime_164847895392581464517771263 prime_166040881231051011640868863 from Erdos1052Z11SeventhSourcePrimes
open private prime_168580568542276001902444543 prime_169907551290833458520044351 prime_179737409962697656603246591 prime_186559864973435279299831807 from Erdos1052Z11SeventhSourcePrimes
open private prime_197352587024076973231044607 prime_201135033238383928941215743 prime_226665856164799513712525311 prime_271359779923657590396104191 from Erdos1052Z11SeventhSourcePrimes
open private prime_271359779933547538836093943 prime_276559879198785342954209503 prime_276560670702761272054464511 prime_287058308398657405631334301 from Erdos1052Z11SeventhSourcePrimes
open private prime_303664987367161326782788351 prime_321232383361874853464244223 prime_352714744715401074926244511 prime_417539357104953447521405071 from Erdos1052Z11SeventhSourcePrimes
open private prime_456612423385390282012385503 prime_490416199395712005534728191 prime_569631119873883101867954167 prime_585118422106521056164708351 from Erdos1052Z11SeventhSourcePrimes
open private prime_607329913825214502796955047 prime_607329974756457323905869823 prime_642464702228326085603393491 prime_642464766424905677075316607 from Erdos1052Z11SeventhSourcePrimes
open private prime_679630196246232088133500927 prime_679632140689384532592293887 prime_705429489430802149852496767 prime_746239459893741117199327231 from Erdos1052Z11SeventhSourcePrimes
open private prime_765900403620087416279964727 prime_789410348096307892924178431 prime_835078715341123886642400511 prime_835078715341548816382063423 from Erdos1052Z11SeventhSourcePrimes
open private prime_851083776612382171784536063 prime_863282862963003501929673421 prime_883389054245605390182514687 prime_988555853093816506881671167 from Erdos1052Z11SeventhSourcePrimes
open private prime_1139262224841574548637744183 prime_1178485369356828721685043583 from Erdos1052Z11SeventhSourcePrimes
open private prime_757 prime_2803 from Erdos1052Z11SixthCorePrimes
open private prime_211 prime_647 prime_743 prime_1987 from Erdos1052Z11SixthSourcePrimes
open private prime_15073 prime_9194717198377503581287 prime_91093684069060194970621 prime_140165173746470093213623 from Erdos1052Z11SixthSourcePrimes
open private prime_202283778371677490937853 prime_235853524475924732444413 prime_296547839236551427688413 prime_331851635537959957370323 from Erdos1052Z11SixthSourcePrimes
open private prime_543963354843812085433501 prime_593095670727597189855691 prime_627406935769849692972061 prime_663703262391977082609661 from Erdos1052Z11SixthSourcePrimes
open private prime_770908455605585512674931 prime_885413500643748100440061 prime_1254813997507323646333951 prime_1327406542818340180588543 from Erdos1052Z11SixthSourcePrimes
open private prime_1571367446443149456572173 prime_1825183993901852376292147 prime_1886828195807397859555327 prime_1915688278889500021618687 from Erdos1052Z11SixthSourcePrimes
open private prime_1995983545048621501322707 prime_1995983545048621501322743 prime_2242643004939868120804147 prime_2650699191257238008233741 from Erdos1052Z11SixthSourcePrimes
open private prime_3059542147760114316681391 prime_3541654002574992401758207 prime_3567284557698361578221791 prime_3650367991050600437972287 from Erdos1052Z11SixthSourcePrimes
open private prime_4980041209378758845262643 prime_5019255987694575602150911 prime_5019255987694575602212687 prime_5309626168607359317925183 from Erdos1052Z11SixthSourcePrimes
open private prime_5616794627116874309042047 prime_6375562496258772745646167 prime_8169883094490750468410167 prime_8970572019759472483216591 from Erdos1052Z11SixthSourcePrimes
open private prime_8970572137458044237769523 prime_9206916948100224388164403 prime_9273546379485389180895223 prime_10377555076940688227544271 from Erdos1052Z11SixthSourcePrimes
open private prime_10602796765028952032934967 prime_11022335772356283591445261 prime_11233589239702460305485007 prime_11233589239702460305498111 from Erdos1052Z11SixthSourcePrimes
open private prime_13048104756007138176826147 prime_13695111951809879441014783 prime_16339766181373686927327187 prime_17284992449924083934638093 from Erdos1052Z11SixthSourcePrimes
open private prime_21238504685082634939750573 prime_23319983427649720469553151 prime_24476337182972976403480333 prime_27605907945161120219346943 from Erdos1052Z11SixthSourcePrimes
open private prime_29202943942003483972947967 prime_32679532362730743741292051 prime_33919972491693442354511743 prime_37958123424615855290093791 from Erdos1052Z11SixthSourcePrimes
open private prime_39840329656477971558875233 prime_42476887265389505509064527 prime_42477008793086533287018367 prime_44934352490674414150811647 from Erdos1052Z11SixthSourcePrimes
open private prime_49338141158757472811195647 prime_52111542413472831843761107 prime_53192736038273885736525823 prime_58405887880410622697925427 from Erdos1052Z11SixthSourcePrimes
open private prime_58405887884006967945723391 prime_61302024895918020850961203 prime_71203889984235387733494271 prime_78480260269363954720879423 from Erdos1052Z11SixthSourcePrimes
open private prime_80307866039808001878569791 prime_87823276023035245826490367 prime_95067730554074187268772863 prime_98523384875472072704605603 from Erdos1052Z11SixthSourcePrimes

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem prime_2467 : Nat.Prime 2467 := by norm_num
private theorem prime_3217 : Nat.Prime 3217 := by norm_num
private theorem prime_3457 : Nat.Prime 3457 := by norm_num
private theorem prime_4507 : Nat.Prime 4507 := by norm_num
private theorem prime_6581 : Nat.Prime 6581 := by norm_num
private theorem prime_7451 : Nat.Prime 7451 := by norm_num
private theorem prime_7561 : Nat.Prime 7561 := by norm_num

private theorem prime_68501 : Nat.Prime 68501 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 5, 5, 5, 137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_137

private theorem prime_29261797 : Nat.Prime 29261797 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 3, 23, 97, 1093] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_97
  · exact prime_1093

private theorem prime_654703446079 : Nat.Prime 654703446079 := by
  apply prime_of_lucas_list (a := 6) (fuel := 40) (by decide +kernel)
    [2, 3, 3, 11, 113, 29261797] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_113
  · exact prime_29261797

private theorem prime_85111447990271 : Nat.Prime 85111447990271 := by
  apply prime_of_lucas_list (a := 17) (fuel := 47) (by decide +kernel)
    [2, 5, 13, 654703446079] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_654703446079

private theorem prime_221816523441442994771467 : Nat.Prime 221816523441442994771467 := by
  apply prime_of_lucas_list (a := 5) (fuel := 78) (by decide +kernel)
    [2, 3, 17, 373, 68501, 85111447990271] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_373
  · exact prime_68501
  · exact prime_85111447990271

private theorem prime_4592932934378518649737995703 : Nat.Prime 4592932934378518649737995703 := by
  apply prime_of_lucas_list (a := 7) (fuel := 92) (by decide +kernel)
    [2, 3, 7, 17, 29, 221816523441442994771467] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_29
  · exact prime_221816523441442994771467

private theorem prime_31793 : Nat.Prime 31793 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 1987] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1987

private theorem prime_1682930663 : Nat.Prime 1682930663 := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide +kernel)
    [2, 7, 19, 199, 31793] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_199
  · exact prime_31793

private theorem prime_3365861327 : Nat.Prime 3365861327 := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide +kernel)
    [2, 1682930663] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1682930663

private theorem prime_87512394503 : Nat.Prime 87512394503 := by
  apply prime_of_lucas_list (a := 5) (fuel := 37) (by decide +kernel)
    [2, 13, 3365861327] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_3365861327

private theorem prime_33637 : Nat.Prime 33637 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 2803] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_2803

private theorem prime_47452006321859 : Nat.Prime 47452006321859 := by
  apply prime_of_lucas_list (a := 2) (fuel := 46) (by decide +kernel)
    [2, 23, 23, 127, 10499, 33637] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_23
  · exact prime_127
  · exact prime_10499
  · exact prime_33637

private theorem prime_11286871978982464707327047287 : Nat.Prime 11286871978982464707327047287 := by
  apply prime_of_lucas_list (a := 5) (fuel := 94) (by decide +kernel)
    [2, 3, 3, 151, 87512394503, 47452006321859] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_151
  · exact prime_87512394503
  · exact prime_47452006321859

private theorem prime_13063 : Nat.Prime 13063 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 3, 7, 311] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_311

private theorem prime_52253 : Nat.Prime 52253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 13063] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13063

private theorem prime_4696604147 : Nat.Prime 4696604147 := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide +kernel)
    [2, 13, 3457, 52253] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_3457
  · exact prime_52253

private theorem prime_35353 : Nat.Prime 35353 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 3, 491] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_491

private theorem prime_22099081 : Nat.Prime 22099081 := by
  apply prime_of_lucas_list (a := 23) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 3, 5, 61, 3019] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61
  · exact prime_3019

private theorem prime_1160965452541199 : Nat.Prime 1160965452541199 := by
  apply prime_of_lucas_list (a := 7) (fuel := 51) (by decide +kernel)
    [2, 743, 35353, 22099081] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_743
  · exact prime_35353
  · exact prime_22099081

private theorem prime_11286871978982464707327163711 : Nat.Prime 11286871978982464707327163711 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 3, 5, 23, 4696604147, 1160965452541199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_4696604147
  · exact prime_1160965452541199

private theorem prime_98411 : Nat.Prime 98411 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 5, 13, 757] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_757

private theorem prime_1500914539 : Nat.Prime 1500914539 := by
  apply prime_of_lucas_list (a := 10) (fuel := 31) (by decide +kernel)
    [2, 3, 3, 19, 19, 31, 7451] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_19
  · exact prime_31
  · exact prime_7451

private theorem prime_260303515442068583 : Nat.Prime 260303515442068583 := by
  apply prime_of_lucas_list (a := 5) (fuel := 58) (by decide +kernel)
    [2, 11, 523, 15073, 1500914539] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_523
  · exact prime_15073
  · exact prime_1500914539

private theorem prime_11584243604753822171391901183 : Nat.Prime 11584243604753822171391901183 := by
  apply prime_of_lucas_list (a := 5) (fuel := 94) (by decide +kernel)
    [2, 3, 3, 7, 37, 97, 98411, 260303515442068583] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_37
  · exact prime_97
  · exact prime_98411
  · exact prime_260303515442068583

private theorem prime_99397 : Nat.Prime 99397 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 3, 11, 251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_251

private theorem prime_12908737 : Nat.Prime 12908737 := by
  apply prime_of_lucas_list (a := 10) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 3, 73, 307] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_73
  · exact prime_307

private theorem prime_4084812761 : Nat.Prime 4084812761 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 5, 7, 127, 313, 367] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_127
  · exact prime_313
  · exact prime_367

private theorem prime_3522073839717089668857889 : Nat.Prime 3522073839717089668857889 := by
  apply prime_of_lucas_list (a := 11) (fuel := 82) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 7, 99397, 12908737, 4084812761] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_99397
  · exact prime_12908737
  · exact prime_4084812761

private theorem prime_11939830316640933977428243711 : Nat.Prime 11939830316640933977428243711 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 5, 113, 3522073839717089668857889] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_113
  · exact prime_3522073839717089668857889

private theorem prime_793901 : Nat.Prime 793901 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 5, 5, 17, 467] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_17
  · exact prime_467

private theorem prime_76214497 : Nat.Prime 76214497 := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 793901] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_793901

private theorem prime_2286434911 : Nat.Prime 2286434911 := by
  apply prime_of_lucas_list (a := 12) (fuel := 32) (by decide +kernel)
    [2, 3, 5, 76214497] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_76214497

private theorem prime_32831581 : Nat.Prime 32831581 := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide +kernel)
    [2, 2, 3, 5, 23, 37, 643] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_37
  · exact prime_643

private theorem prime_432129269123 : Nat.Prime 432129269123 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 6581, 32831581] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_6581
  · exact prime_32831581

private theorem prime_12168634684746555089985217471 : Nat.Prime 12168634684746555089985217471 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 5, 17, 19, 31, 41, 2286434911, 432129269123] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_19
  · exact prime_31
  · exact prime_41
  · exact prime_2286434911
  · exact prime_432129269123

private theorem prime_28697 : Nat.Prime 28697 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 17, 211] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_211

private theorem prime_860911 : Nat.Prime 860911 := by
  apply prime_of_lucas_list (a := 7) (fuel := 20) (by decide +kernel)
    [2, 3, 5, 28697] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_28697

private theorem prime_2918393 : Nat.Prime 2918393 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 53, 6883] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_53
  · exact prime_6883

private theorem prime_3382117 : Nat.Prime 3382117 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 17, 59, 281] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_59
  · exact prime_281

private theorem prime_1265181024365604581 : Nat.Prime 1265181024365604581 := by
  apply prime_of_lucas_list (a := 2) (fuel := 61) (by decide +kernel)
    [2, 2, 5, 13, 17, 29, 2918393, 3382117] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_17
  · exact prime_29
  · exact prime_2918393
  · exact prime_3382117

private theorem prime_12168634690413017184700727053 : Nat.Prime 12168634690413017184700727053 := by
  apply prime_of_lucas_list (a := 5) (fuel := 94) (by decide +kernel)
    [2, 2, 3, 7, 7, 19, 860911, 1265181024365604581] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_19
  · exact prime_860911
  · exact prime_1265181024365604581

private theorem prime_27043 : Nat.Prime 27043 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 4507] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_4507

private theorem prime_324517 : Nat.Prime 324517 := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide +kernel)
    [2, 2, 3, 27043] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_27043

private theorem prime_15173 : Nat.Prime 15173 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3793] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3793

private theorem prime_30347 : Nat.Prime 30347 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 15173] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_15173

private theorem prime_15664592483 : Nat.Prime 15664592483 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 7, 11, 11, 1223, 7561] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_11
  · exact prime_1223
  · exact prime_7561

private theorem prime_892804464636711817313 : Nat.Prime 892804464636711817313 := by
  apply prime_of_lucas_list (a := 3) (fuel := 70) (by decide +kernel)
    [2, 2, 2, 2, 2, 19, 3089, 30347, 15664592483] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_3089
  · exact prime_30347
  · exact prime_15664592483

private theorem prime_12168669510921495970396438483 : Nat.Prime 12168669510921495970396438483 := by
  apply prime_of_lucas_list (a := 5) (fuel := 94) (by decide +kernel)
    [2, 3, 7, 324517, 892804464636711817313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_324517
  · exact prime_892804464636711817313

private theorem prime_20753 : Nat.Prime 20753 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 1297] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1297

private theorem prime_3237469 : Nat.Prime 3237469 := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 13, 20753] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_20753

private theorem prime_11353 : Nat.Prime 11353 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 3, 11, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_43

private theorem prime_14341 : Nat.Prime 14341 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 5, 239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_239

private theorem prime_14799913 : Nat.Prime 14799913 := by
  apply prime_of_lucas_list (a := 11) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 3, 43, 14341] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_14341

private theorem prime_3285580687 : Nat.Prime 3285580687 := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide +kernel)
    [2, 3, 37, 14799913] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_14799913

private theorem prime_6065995346270357843 : Nat.Prime 6065995346270357843 := by
  apply prime_of_lucas_list (a := 2) (fuel := 63) (by decide +kernel)
    [2, 17, 4783, 11353, 3285580687] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_4783
  · exact prime_11353
  · exact prime_3285580687

private theorem prime_630863516012117215673 : Nat.Prime 630863516012117215673 := by
  apply prime_of_lucas_list (a := 3) (fuel := 70) (by decide +kernel)
    [2, 2, 2, 13, 6065995346270357843] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_6065995346270357843

private theorem prime_12254406457921398660645909823 : Nat.Prime 12254406457921398660645909823 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 3237469, 630863516012117215673] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3237469
  · exact prime_630863516012117215673

private theorem prime_24169 : Nat.Prime 24169 := by
  apply prime_of_lucas_list (a := 11) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 19, 53] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_53

private theorem prime_676733 : Nat.Prime 676733 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 7, 24169] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_24169

private theorem prime_291107 : Nat.Prime 291107 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 59, 2467] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_59
  · exact prime_2467

private theorem prime_11062067 : Nat.Prime 11062067 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 19, 291107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_291107

private theorem prime_9879773 : Nat.Prime 9879773 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 2, 7, 7, 7, 19, 379] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_19
  · exact prime_379

private theorem prime_2865489841829 : Nat.Prime 2865489841829 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 2, 31, 2339, 9879773] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_31
  · exact prime_2339
  · exact prime_9879773

private theorem prime_13256869699366256046103199743 : Nat.Prime 13256869699366256046103199743 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 103, 676733, 11062067, 2865489841829] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103
  · exact prime_676733
  · exact prime_11062067
  · exact prime_2865489841829

private theorem prime_2925973 : Nat.Prime 2925973 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 3, 7, 17, 683] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_683

private theorem prime_239929787 : Nat.Prime 239929787 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 41, 2925973] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_2925973

private theorem prime_4552427778539 : Nat.Prime 4552427778539 := by
  apply prime_of_lucas_list (a := 2) (fuel := 43) (by decide +kernel)
    [2, 53, 179, 239929787] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_179
  · exact prime_239929787

private theorem prime_4816468589694263 : Nat.Prime 4816468589694263 := by
  apply prime_of_lucas_list (a := 5) (fuel := 53) (by decide +kernel)
    [2, 23, 23, 4552427778539] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_23
  · exact prime_4552427778539

private theorem prime_13361259444155098378442687443 : Nat.Prime 13361259444155098378442687443 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 17, 43, 421, 467, 3217, 4816468589694263] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_43
  · exact prime_421
  · exact prime_467
  · exact prime_3217
  · exact prime_4816468589694263

private theorem prime_155801 : Nat.Prime 155801 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 5, 5, 19, 41] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_19
  · exact prime_41

private theorem prime_43997 : Nat.Prime 43997 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 17, 647] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_647

private theorem prime_8975389 : Nat.Prime 8975389 := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide +kernel)
    [2, 2, 3, 17, 43997] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_43997

private theorem prime_103399 : Nat.Prime 103399 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 19, 907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_907

private theorem prime_102593 : Nat.Prime 102593 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 7, 229] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_229

private theorem prime_256687687 : Nat.Prime 256687687 := by
  apply prime_of_lucas_list (a := 3) (fuel := 28) (by decide +kernel)
    [2, 3, 3, 139, 102593] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_139
  · exact prime_102593

private theorem prime_318495001777357 : Nat.Prime 318495001777357 := by
  apply prime_of_lucas_list (a := 2) (fuel := 49) (by decide +kernel)
    [2, 2, 3, 103399, 256687687] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_103399
  · exact prime_256687687

private theorem prime_13361259445457982186278408191 : Nat.Prime 13361259445457982186278408191 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 5, 155801, 8975389, 318495001777357] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_155801
  · exact prime_8975389
  · exact prime_318495001777357

private def group1 : Finset ℕ :=
  {1149339649797187947661, 9194717198377503581287, 17520646718308761651703,
    35041293895100411982967, 53917788955420250865421, 57036999860165631842623,
    60336660955433136406351, 87762416054060474957647, 91093684069060194970621,
    114073999773451109268991, 117926762237962366222207, 140165173746470093213623,
    202283778371677490937853, 235853524475924732444413, 239461034749679768948911,
    255308116139494302809983, 271981677421906042716751, 296547839236551427688413,
    331851635537959957370323, 371358321973635051420991, 404567556728610157576627,
    543963354843812085433501, 571404709088399468910847, 593095670727597189855691,
    627406935769849692972061, 663703262391977082609661, 728749472552481559764967,
    770908455605585512674931}

private theorem prime_of_mem_group1 {p : ℕ} (hp : p ∈ group1) : p.Prime := by
  simp only [group1, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_1149339649797187947661
  · exact prime_9194717198377503581287
  · exact prime_17520646718308761651703
  · exact prime_35041293895100411982967
  · exact prime_53917788955420250865421
  · exact prime_57036999860165631842623
  · exact prime_60336660955433136406351
  · exact prime_87762416054060474957647
  · exact prime_91093684069060194970621
  · exact prime_114073999773451109268991
  · exact prime_117926762237962366222207
  · exact prime_140165173746470093213623
  · exact prime_202283778371677490937853
  · exact prime_235853524475924732444413
  · exact prime_239461034749679768948911
  · exact prime_255308116139494302809983
  · exact prime_271981677421906042716751
  · exact prime_296547839236551427688413
  · exact prime_331851635537959957370323
  · exact prime_371358321973635051420991
  · exact prime_404567556728610157576627
  · exact prime_543963354843812085433501
  · exact prime_571404709088399468910847
  · exact prime_593095670727597189855691
  · exact prime_627406935769849692972061
  · exact prime_663703262391977082609661
  · exact prime_728749472552481559764967
  · exact prime_770908455605585512674931

private def group2 : Finset ℕ :=
  {791219425227363033347071, 809135113457220315153253, 855944496988117465063423,
    885413500643748100440061, 1186191341455798014309631, 1254813997507323646333951,
    1327406542818340180588543, 1571367446443149456572173, 1825183993901852376292147,
    1886828195807397859555327, 1915688278889500021618687, 1995983545048621501322707,
    1995983545048621501322743, 2242643004939868120804147, 2650699191257238008233741,
    2755583943089070897861373, 3059542147760114316681391, 3541654002574992401758207,
    3567284557698361578221791, 3650367991050600437972287, 4485286009879736241608293,
    4980041209378758845262643, 5019255987694575602150911, 5019255987694575602212687,
    5309626168607359317925183, 5616794627116874309042047, 6167267644844684101399447,
    6375562496258772745646167}

private theorem prime_of_mem_group2 {p : ℕ} (hp : p ∈ group2) : p.Prime := by
  simp only [group2, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_791219425227363033347071
  · exact prime_809135113457220315153253
  · exact prime_855944496988117465063423
  · exact prime_885413500643748100440061
  · exact prime_1186191341455798014309631
  · exact prime_1254813997507323646333951
  · exact prime_1327406542818340180588543
  · exact prime_1571367446443149456572173
  · exact prime_1825183993901852376292147
  · exact prime_1886828195807397859555327
  · exact prime_1915688278889500021618687
  · exact prime_1995983545048621501322707
  · exact prime_1995983545048621501322743
  · exact prime_2242643004939868120804147
  · exact prime_2650699191257238008233741
  · exact prime_2755583943089070897861373
  · exact prime_3059542147760114316681391
  · exact prime_3541654002574992401758207
  · exact prime_3567284557698361578221791
  · exact prime_3650367991050600437972287
  · exact prime_4485286009879736241608293
  · exact prime_4980041209378758845262643
  · exact prime_5019255987694575602150911
  · exact prime_5019255987694575602212687
  · exact prime_5309626168607359317925183
  · exact prime_5616794627116874309042047
  · exact prime_6167267644844684101399447
  · exact prime_6375562496258772745646167

private def group3 : Finset ℕ :=
  {8169883094490750468410167, 8970572019759472483216591, 8970572137458044237769523,
    9206916948100224388164403, 9273546379485389180895223, 10377555076940688227544271,
    10602796765028952032934967, 11022335772356283591445261, 11233589239702460305485007,
    11233589239702460305498111, 11883466318528263000948733, 13048104756007138176826147,
    13048104926408262818290171, 13695111951809879441014783, 16339766181373686927327187,
    17284992449924083934638093, 17406827355001986733872031, 20077021944635190175105951,
    21238504685082634939750573, 23319983427649720469553151, 24476337182972976403480333,
    27605907945161120219346943, 29202943942003483972947967, 32679532362730743741292051,
    33919972491693442354511743, 35882288079037889932866343, 37958123424615855290093791,
    39840329656477971558875233}

private theorem prime_of_mem_group3 {p : ℕ} (hp : p ∈ group3) : p.Prime := by
  simp only [group3, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_8169883094490750468410167
  · exact prime_8970572019759472483216591
  · exact prime_8970572137458044237769523
  · exact prime_9206916948100224388164403
  · exact prime_9273546379485389180895223
  · exact prime_10377555076940688227544271
  · exact prime_10602796765028952032934967
  · exact prime_11022335772356283591445261
  · exact prime_11233589239702460305485007
  · exact prime_11233589239702460305498111
  · exact prime_11883466318528263000948733
  · exact prime_13048104756007138176826147
  · exact prime_13048104926408262818290171
  · exact prime_13695111951809879441014783
  · exact prime_16339766181373686927327187
  · exact prime_17284992449924083934638093
  · exact prime_17406827355001986733872031
  · exact prime_20077021944635190175105951
  · exact prime_21238504685082634939750573
  · exact prime_23319983427649720469553151
  · exact prime_24476337182972976403480333
  · exact prime_27605907945161120219346943
  · exact prime_29202943942003483972947967
  · exact prime_32679532362730743741292051
  · exact prime_33919972491693442354511743
  · exact prime_35882288079037889932866343
  · exact prime_37958123424615855290093791
  · exact prime_39840329656477971558875233

private def group4 : Finset ℕ :=
  {39840329675030070762101143, 42476887265389505509064527, 42477008793086533287018367,
    42477009348858874543401343, 44934352490674414150811647, 49338141158757472811195647,
    52111542413472831843761107, 53192736038273885736525823, 58405887880410622697925427,
    58405887884006967945723391, 61302024895918020850961203, 71203889984235387733494271,
    71764577099664353902156183, 78480260269363954720879423, 80307866039808001878569791,
    84953774530779011018129053, 87823276023035245826490367, 95067730554074187268772863,
    98523384875472072704605603, 101276086429102468268425087, 102008999940140363930354167,
    109560895614479035528118143, 113332928082399756856262623, 116811764041513833746071543,
    116811775709361904994354047, 122604049848928001383596031, 129696846060785234197074943,
    131639131872202524673119103}

private theorem prime_of_mem_group4 {p : ℕ} (hp : p ∈ group4) : p.Prime := by
  simp only [group4, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_39840329675030070762101143
  · exact prime_42476887265389505509064527
  · exact prime_42477008793086533287018367
  · exact prime_42477009348858874543401343
  · exact prime_44934352490674414150811647
  · exact prime_49338141158757472811195647
  · exact prime_52111542413472831843761107
  · exact prime_53192736038273885736525823
  · exact prime_58405887880410622697925427
  · exact prime_58405887884006967945723391
  · exact prime_61302024895918020850961203
  · exact prime_71203889984235387733494271
  · exact prime_71764577099664353902156183
  · exact prime_78480260269363954720879423
  · exact prime_80307866039808001878569791
  · exact prime_84953774530779011018129053
  · exact prime_87823276023035245826490367
  · exact prime_95067730554074187268772863
  · exact prime_98523384875472072704605603
  · exact prime_101276086429102468268425087
  · exact prime_102008999940140363930354167
  · exact prime_109560895614479035528118143
  · exact prime_113332928082399756856262623
  · exact prime_116811764041513833746071543
  · exact prime_116811775709361904994354047
  · exact prime_122604049848928001383596031
  · exact prime_129696846060785234197074943
  · exact prime_131639131872202524673119103

private def group5 : Finset ℕ :=
  {146279605526630264041177087, 147310671169603590210715471, 151832478456303625699238761,
    151832491706264880603067903, 151832493698463421160375167, 160616191606226419268826367,
    164847895392581464517771263, 166040881231051011640868863, 168580568542276001902444543,
    169907551290833458520044351, 179737409962697656603246591, 186559864973435279299831807,
    197352587024076973231044607, 201135033238383928941215743, 226665856164799513712525311,
    271359779923657590396104191, 271359779933547538836093943, 276559879198785342954209503,
    276560670702761272054464511, 287058308398657405631334301, 303664987367161326782788351,
    321232383361874853464244223, 352714744715401074926244511, 417539357104953447521405071,
    456612423385390282012385503, 490416199395712005534728191, 569631119873883101867954167,
    574116616797314831217249463}

private theorem prime_of_mem_group5 {p : ℕ} (hp : p ∈ group5) : p.Prime := by
  simp only [group5, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_146279605526630264041177087
  · exact prime_147310671169603590210715471
  · exact prime_151832478456303625699238761
  · exact prime_151832491706264880603067903
  · exact prime_151832493698463421160375167
  · exact prime_160616191606226419268826367
  · exact prime_164847895392581464517771263
  · exact prime_166040881231051011640868863
  · exact prime_168580568542276001902444543
  · exact prime_169907551290833458520044351
  · exact prime_179737409962697656603246591
  · exact prime_186559864973435279299831807
  · exact prime_197352587024076973231044607
  · exact prime_201135033238383928941215743
  · exact prime_226665856164799513712525311
  · exact prime_271359779923657590396104191
  · exact prime_271359779933547538836093943
  · exact prime_276559879198785342954209503
  · exact prime_276560670702761272054464511
  · exact prime_287058308398657405631334301
  · exact prime_303664987367161326782788351
  · exact prime_321232383361874853464244223
  · exact prime_352714744715401074926244511
  · exact prime_417539357104953447521405071
  · exact prime_456612423385390282012385503
  · exact prime_490416199395712005534728191
  · exact prime_569631119873883101867954167
  · exact prime_574116616797314831217249463

private def group6 : Finset ℕ :=
  {585118422106521056164708351, 607329913825214502796955047, 607329974756457323905869823,
    642464702228326085603390431, 642464702228326085603393491, 642464766424905677075316607,
    679630196246232088133500927, 679632140689384532592293887, 705429489430802149852496767,
    746239459893741117199327231, 765900403620087416279964727, 789410348096307892924178431,
    835078715341123886642400511, 835078715341548816382063423, 851083776612382171784536063,
    863282862963003501929673421, 883389054245605390182514687, 934494112332110669968572343,
    988555853093816506881671167, 1037574768486281873576599543, 1139262224841574548637744183,
    1178485369356828721685043583, 1284929515990867631932305631, 1328327049848408093126950207,
    1359264299762283559165841407, 1410858855826374117932972851, 1426665307332980379737391103,
    1437899279701581252825972727}

private theorem prime_of_mem_group6 {p : ℕ} (hp : p ∈ group6) : p.Prime := by
  simp only [group6, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_585118422106521056164708351
  · exact prime_607329913825214502796955047
  · exact prime_607329974756457323905869823
  · exact prime_642464702228326085603390431
  · exact prime_642464702228326085603393491
  · exact prime_642464766424905677075316607
  · exact prime_679630196246232088133500927
  · exact prime_679632140689384532592293887
  · exact prime_705429489430802149852496767
  · exact prime_746239459893741117199327231
  · exact prime_765900403620087416279964727
  · exact prime_789410348096307892924178431
  · exact prime_835078715341123886642400511
  · exact prime_835078715341548816382063423
  · exact prime_851083776612382171784536063
  · exact prime_863282862963003501929673421
  · exact prime_883389054245605390182514687
  · exact prime_934494112332110669968572343
  · exact prime_988555853093816506881671167
  · exact prime_1037574768486281873576599543
  · exact prime_1139262224841574548637744183
  · exact prime_1178485369356828721685043583
  · exact prime_1284929515990867631932305631
  · exact prime_1328327049848408093126950207
  · exact prime_1359264299762283559165841407
  · exact prime_1410858855826374117932972851
  · exact prime_1426665307332980379737391103
  · exact prime_1437899279701581252825972727

private def group7 : Finset ℕ :=
  {1492478919787482234398703607, 1492478939369582110051401727, 1531800807240174832559929453,
    1578820675476863719395963907, 1670157430682247773284801021, 1670157430683097690807311871,
    1766778107668490611957121023, 1826449693541561128049556991, 1977111708865874379845894143,
    2212485364591954434853940431, 2296466467189259245050674407, 2410339703518538781618601807,
    2410339945339319281109694463, 2429319867151888850113232851, 2511368328619646551068120271,
    2565876817137006391970262013, 2569859066644406600211365887, 2569859066894998827709819453,
    2569859066896306589611829203, 2697289096676416030439112703, 2697289096676416030441995583,
    2718520784984928352534003711, 2718528599690577272288073343, 3042167377543235328242872543,
    3063601614480349665119858911, 3218151321585865808921575423, 3218151321585865808921710591,
    3264288325578856991671578541}

private theorem prime_of_mem_group7 {p : ℕ} (hp : p ∈ group7) : p.Prime := by
  simp only [group7, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_1492478919787482234398703607
  · exact prime_1492478939369582110051401727
  · exact prime_1531800807240174832559929453
  · exact prime_1578820675476863719395963907
  · exact prime_1670157430682247773284801021
  · exact prime_1670157430683097690807311871
  · exact prime_1766778107668490611957121023
  · exact prime_1826449693541561128049556991
  · exact prime_1977111708865874379845894143
  · exact prime_2212485364591954434853940431
  · exact prime_2296466467189259245050674407
  · exact prime_2410339703518538781618601807
  · exact prime_2410339945339319281109694463
  · exact prime_2429319867151888850113232851
  · exact prime_2511368328619646551068120271
  · exact prime_2565876817137006391970262013
  · exact prime_2569859066644406600211365887
  · exact prime_2569859066894998827709819453
  · exact prime_2569859066896306589611829203
  · exact prime_2697289096676416030439112703
  · exact prime_2697289096676416030441995583
  · exact prime_2718520784984928352534003711
  · exact prime_2718528599690577272288073343
  · exact prime_3042167377543235328242872543
  · exact prime_3063601614480349665119858911
  · exact prime_3218151321585865808921575423
  · exact prime_3218151321585865808921710591
  · exact prime_3264288325578856991671578541

private def group8 : Finset ℕ :=
  {3314217381357307777855255807, 3314217424841564011525832527, 3340314817537827373267505107,
    3533546105751552082657070803, 3533556216764842611815888503, 3737976819374759778113880031,
    3737976819510993666646257151, 3954223415748317048403918847, 3954223415892432236413179253,
    4010901635153202036790995187, 4424970725248026678168387583, 4424970731244180352873791487,
    4424970731244446436718277887, 4456147802880508603859975863, 4456147802880508603874143027,
    4592932934376181376493847807, 4592932934378518649737995703, 4680947376852168449317658623,
    4858639310601716022375648127, 4858639310898414475573528567, 4858639734602948666612252671,
    4858639798171279711483768831, 4858639798348357074211561471, 5022736657239293102141554687,
    5139717611178090846084979711, 5139717617826608684827123711, 5751581240390527653706202623,
    5751597698518907286824419327}

private theorem prime_of_mem_group8 {p : ℕ} (hp : p ∈ group8) : p.Prime := by
  simp only [group8, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_3314217381357307777855255807
  · exact prime_3314217424841564011525832527
  · exact prime_3340314817537827373267505107
  · exact prime_3533546105751552082657070803
  · exact prime_3533556216764842611815888503
  · exact prime_3737976819374759778113880031
  · exact prime_3737976819510993666646257151
  · exact prime_3954223415748317048403918847
  · exact prime_3954223415892432236413179253
  · exact prime_4010901635153202036790995187
  · exact prime_4424970725248026678168387583
  · exact prime_4424970731244180352873791487
  · exact prime_4424970731244446436718277887
  · exact prime_4456147802880508603859975863
  · exact prime_4456147802880508603874143027
  · exact prime_4592932934376181376493847807
  · exact prime_4592932934378518649737995703
  · exact prime_4680947376852168449317658623
  · exact prime_4858639310601716022375648127
  · exact prime_4858639310898414475573528567
  · exact prime_4858639734602948666612252671
  · exact prime_4858639798171279711483768831
  · exact prime_4858639798348357074211561471
  · exact prime_5022736657239293102141554687
  · exact prime_5139717611178090846084979711
  · exact prime_5139717617826608684827123711
  · exact prime_5751581240390527653706202623
  · exact prime_5751597698518907286824419327

private def group9 : Finset ℕ :=
  {5751597698521488329760757567, 5969915158320466988714292223, 6315282150950576649218244607,
    6315282701910668628184480063, 6315282784381599204052443247, 6315282784770462923889354643,
    6315282784770462923889996031, 6481669531462557969179205631, 6680629722732390531056507383,
    7056161247126767577918820351, 7067112430673962447915712467, 7253307397273584438781935571,
    7728448286428262453121521503, 7759724383738823648377626367, 7846659190331392088558534611,
    8208634058831152289192869843, 8365936349658949314477522943, 8365960288759031544398692351,
    8485874533877848937342931967, 8849941462488892873413492691, 9185864946837202398863163391,
    9717279583533462051379390627, 9717279596696714317297323421, 9966989365190865825701024767,
    10045473314478586204262854327, 10279436266952269594834875151, 10279436267579995310767726591,
    10626616398787264745015472127}

private theorem prime_of_mem_group9 {p : ℕ} (hp : p ∈ group9) : p.Prime := by
  simp only [group9, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_5751597698521488329760757567
  · exact prime_5969915158320466988714292223
  · exact prime_6315282150950576649218244607
  · exact prime_6315282701910668628184480063
  · exact prime_6315282784381599204052443247
  · exact prime_6315282784770462923889354643
  · exact prime_6315282784770462923889996031
  · exact prime_6481669531462557969179205631
  · exact prime_6680629722732390531056507383
  · exact prime_7056161247126767577918820351
  · exact prime_7067112430673962447915712467
  · exact prime_7253307397273584438781935571
  · exact prime_7728448286428262453121521503
  · exact prime_7759724383738823648377626367
  · exact prime_7846659190331392088558534611
  · exact prime_8208634058831152289192869843
  · exact prime_8365936349658949314477522943
  · exact prime_8365960288759031544398692351
  · exact prime_8485874533877848937342931967
  · exact prime_8849941462488892873413492691
  · exact prime_9185864946837202398863163391
  · exact prime_9717279583533462051379390627
  · exact prime_9717279596696714317297323421
  · exact prime_9966989365190865825701024767
  · exact prime_10045473314478586204262854327
  · exact prime_10279436266952269594834875151
  · exact prime_10279436267579995310767726591
  · exact prime_10626616398787264745015472127

private def group10 : Finset ℕ :=
  {10874114251030152521476734847, 11286871978982464707327047287, 11286871978982464707327163711,
    11584243604753822171391901183, 11939830316640933977428243711, 12168634684746555089985217471,
    12168634690413017184700727053, 12168669510921495970396438483, 12254406457921398660645909823,
    13256869699366256046103199743, 13361259444155098378442687443, 13361259445457982186278408191}

private theorem prime_of_mem_group10 {p : ℕ} (hp : p ∈ group10) : p.Prime := by
  simp only [group10, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_10874114251030152521476734847
  · exact prime_11286871978982464707327047287
  · exact prime_11286871978982464707327163711
  · exact prime_11584243604753822171391901183
  · exact prime_11939830316640933977428243711
  · exact prime_12168634684746555089985217471
  · exact prime_12168634690413017184700727053
  · exact prime_12168669510921495970396438483
  · exact prime_12254406457921398660645909823
  · exact prime_13256869699366256046103199743
  · exact prime_13361259444155098378442687443
  · exact prime_13361259445457982186278408191

/-- Ninth-prime candidates supplied by one of the preceding exterior primes. -/
def ninthSourcePrimes : Finset ℕ :=
  group1 ∪ group2 ∪ group3 ∪ group4 ∪ group5 ∪ group6 ∪ group7 ∪ group8 ∪ group9 ∪ group10

theorem prime_of_mem_ninthSourcePrimes {p : ℕ} (hp : p ∈ ninthSourcePrimes) : p.Prime := by
  simp only [ninthSourcePrimes, Finset.mem_union] at hp
  rcases hp with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10
  · exact prime_of_mem_group1 h1
  · exact prime_of_mem_group2 h2
  · exact prime_of_mem_group3 h3
  · exact prime_of_mem_group4 h4
  · exact prime_of_mem_group5 h5
  · exact prime_of_mem_group6 h6
  · exact prime_of_mem_group7 h7
  · exact prime_of_mem_group8 h8
  · exact prime_of_mem_group9 h9
  · exact prime_of_mem_group10 h10

end OMA.Erdos1052Z11TwelveNinthSourcePrimes
