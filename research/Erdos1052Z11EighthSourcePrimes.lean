import Erdos1052Z11SeventhCorePrimes
import Erdos1052Z11PureSuccessorsTo30Primes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EighthSourcePrimes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private prime_1123 from Erdos1052Z11Core45FarCandidatePrimes
open private prime_2 prime_3 prime_5 prime_7 from Erdos1052Z11Core46CandidatePrimes
open private prime_11 prime_13 prime_17 prime_19 from Erdos1052Z11Core46CandidatePrimes
open private prime_23 prime_29 prime_31 prime_37 from Erdos1052Z11Core46CandidatePrimes
open private prime_41 prime_43 prime_47 prime_53 from Erdos1052Z11Core46CandidatePrimes
open private prime_59 prime_61 prime_67 prime_71 from Erdos1052Z11Core46CandidatePrimes
open private prime_73 prime_79 prime_83 prime_89 from Erdos1052Z11Core46CandidatePrimes
open private prime_97 prime_101 prime_103 prime_107 from Erdos1052Z11Core46CandidatePrimes
open private prime_109 prime_113 prime_127 prime_131 from Erdos1052Z11Core46CandidatePrimes
open private prime_137 prime_139 prime_149 prime_151 from Erdos1052Z11Core46CandidatePrimes
open private prime_157 prime_163 prime_167 prime_179 from Erdos1052Z11Core46CandidatePrimes
open private prime_181 prime_191 prime_193 prime_197 from Erdos1052Z11Core46CandidatePrimes
open private prime_227 prime_229 prime_233 prime_239 from Erdos1052Z11Core46CandidatePrimes
open private prime_241 prime_251 prime_269 prime_283 from Erdos1052Z11Core46CandidatePrimes
open private prime_311 prime_313 prime_317 prime_337 from Erdos1052Z11Core46CandidatePrimes
open private prime_349 prime_359 prime_367 prime_383 from Erdos1052Z11Core46CandidatePrimes
open private prime_409 prime_419 prime_421 prime_431 from Erdos1052Z11Core46CandidatePrimes
open private prime_443 prime_461 prime_499 prime_521 from Erdos1052Z11Core46CandidatePrimes
open private prime_563 prime_617 prime_643 prime_661 from Erdos1052Z11Core46CandidatePrimes
open private prime_709 prime_863 prime_881 prime_919 from Erdos1052Z11Core46CandidatePrimes
open private prime_947 prime_1063 prime_1117 prime_1171 from Erdos1052Z11Core46CandidatePrimes
open private prime_1181 prime_1559 prime_3089 prime_3547 from Erdos1052Z11Core46CandidatePrimes
open private prime_6317 prime_10169 prime_19471 from Erdos1052Z11Core46CandidatePrimes
open private prime_373 prime_449 prime_613 prime_719 from Erdos1052Z11FifthCorePrimes
open private prime_997 prime_1483 prime_1663 prime_1901 from Erdos1052Z11FifthCorePrimes
open private prime_1973 prime_2687 prime_2767 prime_3109 from Erdos1052Z11FifthCorePrimes
open private prime_3851 prime_3911 from Erdos1052Z11FifthCorePrimes
open private prime_199 prime_347 prime_353 prime_389 from Erdos1052Z11FifthSourcePrimes
open private prime_479 prime_701 prime_941 prime_977 from Erdos1052Z11FifthSourcePrimes
open private prime_1093 prime_1187 prime_1193 prime_1303 from Erdos1052Z11FifthSourcePrimes
open private prime_7103 prime_1149339649797187947661 prime_17520646718308761651703 prime_35041293895100411982967 from Erdos1052Z11FifthSourcePrimes
open private prime_53917788955420250865421 prime_57036999860165631842623 prime_60336660955433136406351 prime_87762416054060474957647 from Erdos1052Z11FifthSourcePrimes
open private prime_114073999773451109268991 prime_117926762237962366222207 prime_239461034749679768948911 prime_255308116139494302809983 from Erdos1052Z11FifthSourcePrimes
open private prime_271981677421906042716751 prime_371358321973635051420991 prime_571404709088399468910847 prime_791219425227363033347071 from Erdos1052Z11FifthSourcePrimes
open private prime_855944496988117465063423 prime_1186191341455798014309631 from Erdos1052Z11FifthSourcePrimes
open private prime_257 prime_293 prime_331 prime_491 from Erdos1052Z11FourthHighCorePrimes
open private prime_503 prime_547 prime_887 prime_1237 from Erdos1052Z11FourthHighCorePrimes
open private prime_1523 prime_1721 prime_1823 prime_1867 from Erdos1052Z11FourthHighCorePrimes
open private prime_1951 prime_2557 prime_2617 prime_3491 from Erdos1052Z11FourthHighCorePrimes
open private prime_11777 prime_22571 prime_41719 from Erdos1052Z11FourthHighCorePrimes
open private prime_809 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_1993 prime_5011 from Erdos1052Z11PureSuccessorsTo30Primes
open private prime_673 prime_1693 prime_2339 prime_2539 from Erdos1052Z11SeventhCorePrimes
open private prime_8429 prime_13171 prime_17977 prime_21937 from Erdos1052Z11SeventhCorePrimes
open private prime_797 prime_811 prime_1787 prime_2063 from Erdos1052Z11SeventhSourcePrimes
open private prime_2239 prime_2251 prime_2521 prime_2857 from Erdos1052Z11SeventhSourcePrimes
open private prime_3329 prime_3767 prime_4789 prime_5231 from Erdos1052Z11SeventhSourcePrimes
open private prime_11821 prime_16139 prime_27763 prime_992911981 from Erdos1052Z11SeventhSourcePrimes
open private prime_18048759271967 prime_37732471248704547433 prime_172894143962965608000497 prime_404567556728610157576627 from Erdos1052Z11SeventhSourcePrimes
open private prime_728749472552481559764967 prime_2755583943089070897861373 prime_4485286009879736241608293 prime_6167267644844684101399447 from Erdos1052Z11SeventhSourcePrimes
open private prime_11883466318528263000948733 prime_13048104926408262818290171 prime_17406827355001986733872031 prime_20077021944635190175105951 from Erdos1052Z11SeventhSourcePrimes
open private prime_39840329675030070762101143 prime_42477009348858874543401343 prime_71764577099664353902156183 prime_84953774530779011018129053 from Erdos1052Z11SeventhSourcePrimes
open private prime_101276086429102468268425087 prime_102008999940140363930354167 prime_109560895614479035528118143 prime_113332928082399756856262623 from Erdos1052Z11SeventhSourcePrimes
open private prime_116811764041513833746071543 prime_116811775709361904994354047 prime_122604049848928001383596031 prime_129696846060785234197074943 from Erdos1052Z11SeventhSourcePrimes
open private prime_131639131872202524673119103 prime_146279605526630264041177087 prime_147310671169603590210715471 prime_151832478456303625699238761 from Erdos1052Z11SeventhSourcePrimes
open private prime_151832491706264880603067903 prime_151832493698463421160375167 prime_160616191606226419268826367 prime_164847895392581464517771263 from Erdos1052Z11SeventhSourcePrimes
open private prime_166040881231051011640868863 prime_168580568542276001902444543 prime_169907551290833458520044351 prime_179737409962697656603246591 from Erdos1052Z11SeventhSourcePrimes
open private prime_186559864973435279299831807 prime_197352587024076973231044607 prime_201135033238383928941215743 prime_226665856164799513712525311 from Erdos1052Z11SeventhSourcePrimes
open private prime_271359779923657590396104191 prime_271359779933547538836093943 prime_276559879198785342954209503 prime_276560670702761272054464511 from Erdos1052Z11SeventhSourcePrimes
open private prime_287058308398657405631334301 prime_303664987367161326782788351 prime_321232383361874853464244223 prime_352714744715401074926244511 from Erdos1052Z11SeventhSourcePrimes
open private prime_417539357104953447521405071 prime_456612423385390282012385503 prime_490416199395712005534728191 prime_569631119873883101867954167 from Erdos1052Z11SeventhSourcePrimes
open private prime_585118422106521056164708351 prime_607329913825214502796955047 prime_607329974756457323905869823 prime_642464702228326085603393491 from Erdos1052Z11SeventhSourcePrimes
open private prime_642464766424905677075316607 prime_679630196246232088133500927 prime_679632140689384532592293887 prime_705429489430802149852496767 from Erdos1052Z11SeventhSourcePrimes
open private prime_746239459893741117199327231 prime_765900403620087416279964727 prime_789410348096307892924178431 prime_835078715341123886642400511 from Erdos1052Z11SeventhSourcePrimes
open private prime_835078715341548816382063423 prime_851083776612382171784536063 prime_863282862963003501929673421 prime_883389054245605390182514687 from Erdos1052Z11SeventhSourcePrimes
open private prime_988555853093816506881671167 prime_1139262224841574548637744183 prime_1178485369356828721685043583 from Erdos1052Z11SeventhSourcePrimes
open private prime_653 prime_1033 prime_1627 prime_1709 from Erdos1052Z11SixthCorePrimes
open private prime_2017 prime_2417 prime_3637 prime_4481 from Erdos1052Z11SixthCorePrimes
open private prime_4679 prime_5821 prime_6599 prime_16231 from Erdos1052Z11SixthCorePrimes
open private prime_73859 from Erdos1052Z11SixthCorePrimes
open private prime_263 prime_509 prime_557 prime_569 from Erdos1052Z11SixthSourcePrimes
open private prime_577 prime_593 prime_641 prime_647 from Erdos1052Z11SixthSourcePrimes
open private prime_691 prime_761 prime_769 prime_773 from Erdos1052Z11SixthSourcePrimes
open private prime_821 prime_967 prime_971 prime_1009 from Erdos1052Z11SixthSourcePrimes
open private prime_1021 prime_1049 prime_1151 prime_1277 from Erdos1052Z11SixthSourcePrimes
open private prime_1453 prime_1553 prime_2179 prime_3037 from Erdos1052Z11SixthSourcePrimes
open private prime_3529 prime_4957 prime_6857 prime_9907 from Erdos1052Z11SixthSourcePrimes
open private prime_16253 prime_9194717198377503581287 prime_91093684069060194970621 prime_140165173746470093213623 from Erdos1052Z11SixthSourcePrimes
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

private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_907 : Nat.Prime 907 := by norm_num
private theorem prime_937 : Nat.Prime 937 := by norm_num
private theorem prime_1091 : Nat.Prime 1091 := by norm_num
private theorem prime_1129 : Nat.Prime 1129 := by norm_num
private theorem prime_1229 : Nat.Prime 1229 := by norm_num
private theorem prime_1279 : Nat.Prime 1279 := by norm_num
private theorem prime_1321 : Nat.Prime 1321 := by norm_num
private theorem prime_1327 : Nat.Prime 1327 := by norm_num
private theorem prime_1381 : Nat.Prime 1381 := by norm_num
private theorem prime_1439 : Nat.Prime 1439 := by norm_num
private theorem prime_1447 : Nat.Prime 1447 := by norm_num
private theorem prime_1481 : Nat.Prime 1481 := by norm_num
private theorem prime_1571 : Nat.Prime 1571 := by norm_num
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
private theorem prime_1637 : Nat.Prime 1637 := by norm_num
private theorem prime_1777 : Nat.Prime 1777 := by norm_num
private theorem prime_1801 : Nat.Prime 1801 := by norm_num
private theorem prime_1873 : Nat.Prime 1873 := by norm_num
private theorem prime_1907 : Nat.Prime 1907 := by norm_num
private theorem prime_2053 : Nat.Prime 2053 := by norm_num
private theorem prime_2143 : Nat.Prime 2143 := by norm_num
private theorem prime_2309 : Nat.Prime 2309 := by norm_num
private theorem prime_2399 : Nat.Prime 2399 := by norm_num
private theorem prime_2459 : Nat.Prime 2459 := by norm_num
private theorem prime_2593 : Nat.Prime 2593 := by norm_num
private theorem prime_2647 : Nat.Prime 2647 := by norm_num
private theorem prime_2657 : Nat.Prime 2657 := by norm_num
private theorem prime_2711 : Nat.Prime 2711 := by norm_num
private theorem prime_2713 : Nat.Prime 2713 := by norm_num
private theorem prime_2791 : Nat.Prime 2791 := by norm_num
private theorem prime_2861 : Nat.Prime 2861 := by norm_num
private theorem prime_2887 : Nat.Prime 2887 := by norm_num
private theorem prime_2897 : Nat.Prime 2897 := by norm_num
private theorem prime_2909 : Nat.Prime 2909 := by norm_num
private theorem prime_3083 : Nat.Prime 3083 := by norm_num
private theorem prime_3221 : Nat.Prime 3221 := by norm_num
private theorem prime_3301 : Nat.Prime 3301 := by norm_num
private theorem prime_3331 : Nat.Prime 3331 := by norm_num
private theorem prime_3511 : Nat.Prime 3511 := by norm_num
private theorem prime_3541 : Nat.Prime 3541 := by norm_num
private theorem prime_3607 : Nat.Prime 3607 := by norm_num
private theorem prime_3659 : Nat.Prime 3659 := by norm_num
private theorem prime_3671 : Nat.Prime 3671 := by norm_num
private theorem prime_3701 : Nat.Prime 3701 := by norm_num
private theorem prime_3779 : Nat.Prime 3779 := by norm_num
private theorem prime_3793 : Nat.Prime 3793 := by norm_num
private theorem prime_3947 : Nat.Prime 3947 := by norm_num
private theorem prime_4021 : Nat.Prime 4021 := by norm_num
private theorem prime_4027 : Nat.Prime 4027 := by norm_num
private theorem prime_4111 : Nat.Prime 4111 := by norm_num
private theorem prime_4157 : Nat.Prime 4157 := by norm_num
private theorem prime_4273 : Nat.Prime 4273 := by norm_num
private theorem prime_4339 : Nat.Prime 4339 := by norm_num
private theorem prime_4547 : Nat.Prime 4547 := by norm_num
private theorem prime_4691 : Nat.Prime 4691 := by norm_num
private theorem prime_4759 : Nat.Prime 4759 := by norm_num
private theorem prime_4919 : Nat.Prime 4919 := by norm_num
private theorem prime_5101 : Nat.Prime 5101 := by norm_num
private theorem prime_5167 : Nat.Prime 5167 := by norm_num
private theorem prime_5279 : Nat.Prime 5279 := by norm_num
private theorem prime_5333 : Nat.Prime 5333 := by norm_num
private theorem prime_5413 : Nat.Prime 5413 := by norm_num
private theorem prime_5483 : Nat.Prime 5483 := by norm_num
private theorem prime_5669 : Nat.Prime 5669 := by norm_num
private theorem prime_5827 : Nat.Prime 5827 := by norm_num
private theorem prime_5867 : Nat.Prime 5867 := by norm_num
private theorem prime_6073 : Nat.Prime 6073 := by norm_num
private theorem prime_6113 : Nat.Prime 6113 := by norm_num
private theorem prime_6121 : Nat.Prime 6121 := by norm_num
private theorem prime_6287 : Nat.Prime 6287 := by norm_num
private theorem prime_6323 : Nat.Prime 6323 := by norm_num
private theorem prime_6421 : Nat.Prime 6421 := by norm_num
private theorem prime_6689 : Nat.Prime 6689 := by norm_num
private theorem prime_6823 : Nat.Prime 6823 := by norm_num
private theorem prime_6967 : Nat.Prime 6967 := by norm_num
private theorem prime_7177 : Nat.Prime 7177 := by norm_num
private theorem prime_7243 : Nat.Prime 7243 := by norm_num
private theorem prime_7411 : Nat.Prime 7411 := by norm_num
private theorem prime_7583 : Nat.Prime 7583 := by norm_num
private theorem prime_7639 : Nat.Prime 7639 := by norm_num
private theorem prime_7723 : Nat.Prime 7723 := by norm_num
private theorem prime_7867 : Nat.Prime 7867 := by norm_num
private theorem prime_8123 : Nat.Prime 8123 := by norm_num
private theorem prime_8191 : Nat.Prime 8191 := by norm_num
private theorem prime_8297 : Nat.Prime 8297 := by norm_num
private theorem prime_8539 : Nat.Prime 8539 := by norm_num
private theorem prime_8779 : Nat.Prime 8779 := by norm_num
private theorem prime_9013 : Nat.Prime 9013 := by norm_num
private theorem prime_9059 : Nat.Prime 9059 := by norm_num
private theorem prime_9103 : Nat.Prime 9103 := by norm_num
private theorem prime_9203 : Nat.Prime 9203 := by norm_num
private theorem prime_9293 : Nat.Prime 9293 := by norm_num
private theorem prime_9613 : Nat.Prime 9613 := by norm_num
private theorem prime_9929 : Nat.Prime 9929 := by norm_num

private theorem prime_809135113457220315153253 : Nat.Prime 809135113457220315153253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 80) (by decide +kernel)
    [2, 2, 3, 1787, 37732471248704547433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1787
  · exact prime_37732471248704547433

private theorem prime_42677 : Nat.Prime 42677 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 47, 227] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_47
  · exact prime_227

private theorem prime_97387 : Nat.Prime 97387 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 16231] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_16231

private theorem prime_106321 : Nat.Prime 106321 := by
  apply prime_of_lucas_list (a := 13) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_443

private theorem prime_948133 : Nat.Prime 948133 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 3, 3, 8779] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_8779

private theorem prime_23588708994163 : Nat.Prime 23588708994163 := by
  apply prime_of_lucas_list (a := 3) (fuel := 45) (by decide +kernel)
    [2, 3, 3, 13, 106321, 948133] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_106321
  · exact prime_948133

private theorem prime_35882288079037889932866343 : Nat.Prime 35882288079037889932866343 := by
  apply prime_of_lucas_list (a := 5) (fuel := 85) (by decide +kernel)
    [2, 3, 61, 42677, 97387, 23588708994163] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_42677
  · exact prime_97387
  · exact prime_23588708994163

private theorem prime_101149 : Nat.Prime 101149 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 8429] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_8429

private theorem prime_72211 : Nat.Prime 72211 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 5, 29, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_83

private theorem prime_176194841 : Nat.Prime 176194841 := by
  apply prime_of_lucas_list (a := 6) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 5, 61, 72211] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_61
  · exact prime_72211

private theorem prime_57593 : Nat.Prime 57593 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 23, 313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_313

private theorem prime_1151861 : Nat.Prime 1151861 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 5, 57593] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_57593

private theorem prime_57731273321 : Nat.Prime 57731273321 := by
  apply prime_of_lucas_list (a := 6) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 5, 7, 179, 1151861] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_179
  · exact prime_1151861

private theorem prime_574116616797314831217249463 : Nat.Prime 574116616797314831217249463 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 3, 31, 101149, 176194841, 57731273321] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_31
  · exact prime_101149
  · exact prime_176194841
  · exact prime_57731273321

private theorem prime_111031 : Nat.Prime 111031 := by
  apply prime_of_lucas_list (a := 15) (fuel := 17) (by decide +kernel)
    [2, 3, 5, 3701] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_3701

private theorem prime_3108869 : Nat.Prime 3108869 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 7, 111031] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_111031

private theorem prime_102043 : Nat.Prime 102043 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 3, 3, 5669] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5669

private theorem prime_429601031 : Nat.Prime 429601031 := by
  apply prime_of_lucas_list (a := 13) (fuel := 29) (by decide +kernel)
    [2, 5, 421, 102043] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_421
  · exact prime_102043

private theorem prime_8592020621 : Nat.Prime 8592020621 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 2, 5, 429601031] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_429601031

private theorem prime_17184041243 : Nat.Prime 17184041243 := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide +kernel)
    [2, 8592020621] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_8592020621

private theorem prime_1007534706159577 : Nat.Prime 1007534706159577 := by
  apply prime_of_lucas_list (a := 10) (fuel := 50) (by decide +kernel)
    [2, 2, 2, 3, 7, 349, 17184041243] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_349
  · exact prime_17184041243

private theorem prime_642464702228326085603390431 : Nat.Prime 642464702228326085603390431 := by
  apply prime_of_lucas_list (a := 6) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 5, 43, 53, 3108869, 1007534706159577] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_43
  · exact prime_53
  · exact prime_3108869
  · exact prime_1007534706159577

private theorem prime_1337969 : Nat.Prime 1337969 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 17, 4919] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_4919

private theorem prime_259565987 : Nat.Prime 259565987 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 97, 1337969] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_97
  · exact prime_1337969

private theorem prime_98347 : Nat.Prime 98347 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 37, 443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_443

private theorem prime_15342133 : Nat.Prime 15342133 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 2, 3, 13, 98347] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_98347

private theorem prime_59239442835059 : Nat.Prime 59239442835059 := by
  apply prime_of_lucas_list (a := 2) (fuel := 46) (by decide +kernel)
    [2, 269, 7177, 15342133] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_269
  · exact prime_7177
  · exact prime_15342133

private theorem prime_934494112332110669968572343 : Nat.Prime 934494112332110669968572343 := by
  apply prime_of_lucas_list (a := 5) (fuel := 90) (by decide +kernel)
    [2, 3, 7, 1447, 259565987, 59239442835059] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1447
  · exact prime_259565987
  · exact prime_59239442835059

private theorem prime_448551211 : Nat.Prime 448551211 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 3, 5, 3637, 4111] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_3637
  · exact prime_4111

private theorem prime_16747 : Nat.Prime 16747 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 2791] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2791

private theorem prime_90053 : Nat.Prime 90053 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 47, 479] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_47
  · exact prime_479

private theorem prime_12288142131469 : Nat.Prime 12288142131469 := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide +kernel)
    [2, 2, 3, 7, 97, 16747, 90053] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_97
  · exact prime_16747
  · exact prime_90053

private theorem prime_663559675099327 : Nat.Prime 663559675099327 := by
  apply prime_of_lucas_list (a := 3) (fuel := 50) (by decide +kernel)
    [2, 3, 3, 3, 12288142131469] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_12288142131469

private theorem prime_1037574768486281873576599543 : Nat.Prime 1037574768486281873576599543 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 7, 83, 448551211, 663559675099327] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_83
  · exact prime_448551211
  · exact prime_663559675099327

private theorem prime_37159 : Nat.Prime 37159 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 11, 563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_563

private theorem prime_49939 : Nat.Prime 49939 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 3, 7, 29, 41] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29
  · exact prime_41

private theorem prime_21515261 : Nat.Prime 21515261 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 5, 13, 83, 997] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_83
  · exact prime_997

private theorem prime_10499447369 : Nat.Prime 10499447369 := by
  apply prime_of_lucas_list (a := 3) (fuel := 34) (by decide +kernel)
    [2, 2, 2, 61, 21515261] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_61
  · exact prime_21515261

private theorem prime_503973473713 : Nat.Prime 503973473713 := by
  apply prime_of_lucas_list (a := 5) (fuel := 39) (by decide +kernel)
    [2, 2, 2, 2, 3, 10499447369] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_10499447369

private theorem prime_31797315416750003264843 : Nat.Prime 31797315416750003264843 := by
  apply prime_of_lucas_list (a := 2) (fuel := 75) (by decide +kernel)
    [2, 17, 37159, 49939, 503973473713] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_37159
  · exact prime_49939
  · exact prime_503973473713

private theorem prime_1284929515990867631932305631 : Nat.Prime 1284929515990867631932305631 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 5, 449, 31797315416750003264843] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_449
  · exact prime_31797315416750003264843

private theorem prime_95231 : Nat.Prime 95231 := by
  apply prime_of_lucas_list (a := 11) (fuel := 17) (by decide +kernel)
    [2, 5, 89, 107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_89
  · exact prime_107

private theorem prime_29033 : Nat.Prime 29033 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 19, 191] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_191

private theorem prime_58067 : Nat.Prime 58067 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 29033] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_29033

private theorem prime_91745861 : Nat.Prime 91745861 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 5, 79, 58067] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_79
  · exact prime_58067

private theorem prime_68007281 : Nat.Prime 68007281 := by
  apply prime_of_lucas_list (a := 6) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 2, 5, 11, 109, 709] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_109
  · exact prime_709

private theorem prime_136014563 : Nat.Prime 136014563 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 68007281] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_68007281

private theorem prime_5984640773 : Nat.Prime 5984640773 := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide +kernel)
    [2, 2, 11, 136014563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_136014563

private theorem prime_873757552859 : Nat.Prime 873757552859 := by
  apply prime_of_lucas_list (a := 2) (fuel := 40) (by decide +kernel)
    [2, 73, 5984640773] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_73
  · exact prime_5984640773

private theorem prime_1328327049848408093126950207 : Nat.Prime 1328327049848408093126950207 := by
  apply prime_of_lucas_list (a := 5) (fuel := 91) (by decide +kernel)
    [2, 3, 29, 95231, 91745861, 873757552859] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_95231
  · exact prime_91745861
  · exact prime_873757552859

private theorem prime_2799557 : Nat.Prime 2799557 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 109, 6421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_109
  · exact prime_6421

private theorem prime_4037951 : Nat.Prime 4037951 := by
  apply prime_of_lucas_list (a := 13) (fuel := 22) (by decide +kernel)
    [2, 5, 5, 7, 83, 139] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_83
  · exact prime_139

private theorem prime_10211323 : Nat.Prime 10211323 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 3, 11, 17, 19, 479] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_17
  · exact prime_19
  · exact prime_479

private theorem prime_137387762634684437 : Nat.Prime 137387762634684437 := by
  apply prime_of_lucas_list (a := 3) (fuel := 57) (by decide +kernel)
    [2, 2, 7, 7, 17, 4037951, 10211323] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_17
  · exact prime_4037951
  · exact prime_10211323

private theorem prime_1359264299762283559165841407 : Nat.Prime 1359264299762283559165841407 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 19, 31, 2799557, 137387762634684437] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_31
  · exact prime_2799557
  · exact prime_137387762634684437

private theorem prime_22051 : Nat.Prime 22051 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 5, 5, 7, 7] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_7

private theorem prime_18119 : Nat.Prime 18119 := by
  apply prime_of_lucas_list (a := 17) (fuel := 15) (by decide +kernel)
    [2, 9059] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_9059

private theorem prime_17289584657 : Nat.Prime 17289584657 := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide +kernel)
    [2, 2, 2, 2, 23, 2593, 18119] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_2593
  · exact prime_18119

private theorem prime_159419079754392555698641 : Nat.Prime 159419079754392555698641 := by
  apply prime_of_lucas_list (a := 14) (fuel := 78) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 13, 23, 5827, 22051, 17289584657] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_23
  · exact prime_5827
  · exact prime_22051
  · exact prime_17289584657

private theorem prime_1410858855826374117932972851 : Nat.Prime 1410858855826374117932972851 := by
  apply prime_of_lucas_list (a := 2) (fuel := 91) (by decide +kernel)
    [2, 3, 5, 5, 59, 159419079754392555698641] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_59
  · exact prime_159419079754392555698641

private theorem prime_35527 : Nat.Prime 35527 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 31, 191] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_191

private theorem prime_314413951 : Nat.Prime 314413951 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 3, 5, 5, 59, 35527] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_59
  · exact prime_35527

private theorem prime_24299243461 : Nat.Prime 24299243461 := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 5, 47, 337, 947] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_47
  · exact prime_337
  · exact prime_947

private theorem prime_24056251026391 : Nat.Prime 24056251026391 := by
  apply prime_of_lucas_list (a := 3) (fuel := 45) (by decide +kernel)
    [2, 3, 3, 5, 11, 24299243461] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_24299243461

private theorem prime_1426665307332980379737391103 : Nat.Prime 1426665307332980379737391103 := by
  apply prime_of_lucas_list (a := 6) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 3, 7, 499, 314413951, 24056251026391] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_499
  · exact prime_314413951
  · exact prime_24056251026391

private theorem prime_54667 : Nat.Prime 54667 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 3037] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3037

private theorem prime_874673 : Nat.Prime 874673 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 2, 54667] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_54667

private theorem prime_27989537 : Nat.Prime 27989537 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 2, 2, 874673] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_874673

private theorem prime_164946781 : Nat.Prime 164946781 := by
  apply prime_of_lucas_list (a := 7) (fuel := 28) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 5, 29, 3511] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_3511

private theorem prime_16561 : Nat.Prime 16561 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 5, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_23

private theorem prime_68661907 : Nat.Prime 68661907 := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide +kernel)
    [2, 3, 691, 16561] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_691
  · exact prime_16561

private theorem prime_51908401693 : Nat.Prime 51908401693 := by
  apply prime_of_lucas_list (a := 5) (fuel := 36) (by decide +kernel)
    [2, 2, 3, 3, 3, 7, 68661907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_68661907

private theorem prime_1437899279701581252825972727 : Nat.Prime 1437899279701581252825972727 := by
  apply prime_of_lucas_list (a := 5) (fuel := 91) (by decide +kernel)
    [2, 3, 27989537, 164946781, 51908401693] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_27989537
  · exact prime_164946781
  · exact prime_51908401693

private theorem prime_2291898691 : Nat.Prime 2291898691 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 3, 3, 5, 17, 227, 6599] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_227
  · exact prime_6599

private theorem prime_105727 : Nat.Prime 105727 := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide +kernel)
    [2, 3, 67, 263] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67
  · exact prime_263

private theorem prime_1057271 : Nat.Prime 1057271 := by
  apply prime_of_lucas_list (a := 13) (fuel := 21) (by decide +kernel)
    [2, 5, 105727] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_105727

private theorem prime_119005408779841 : Nat.Prime 119005408779841 := by
  apply prime_of_lucas_list (a := 7) (fuel := 47) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 11, 17, 19, 1057271] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_11
  · exact prime_17
  · exact prime_19
  · exact prime_1057271

private theorem prime_5712259621432369 : Nat.Prime 5712259621432369 := by
  apply prime_of_lucas_list (a := 7) (fuel := 53) (by decide +kernel)
    [2, 2, 2, 2, 3, 119005408779841] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_119005408779841

private theorem prime_1492478919787482234398703607 : Nat.Prime 1492478919787482234398703607 := by
  apply prime_of_lucas_list (a := 5) (fuel := 91) (by decide +kernel)
    [2, 3, 19, 2291898691, 5712259621432369] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_2291898691
  · exact prime_5712259621432369

private theorem prime_2605259 : Nat.Prime 2605259 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 157, 8297] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_157
  · exact prime_8297

private theorem prime_1375021 : Nat.Prime 1375021 := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide +kernel)
    [2, 2, 3, 3, 5, 7639] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7639

private theorem prime_2431037129 : Nat.Prime 2431037129 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 13, 17, 1375021] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_17
  · exact prime_1375021

private theorem prime_5499005985799 : Nat.Prime 5499005985799 := by
  apply prime_of_lucas_list (a := 6) (fuel := 43) (by decide +kernel)
    [2, 3, 13, 29, 2431037129] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_29
  · exact prime_2431037129

private theorem prime_31826201015577894773 : Nat.Prime 31826201015577894773 := by
  apply prime_of_lucas_list (a := 3) (fuel := 65) (by decide +kernel)
    [2, 2, 7, 11, 19, 23, 43, 5499005985799] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_19
  · exact prime_23
  · exact prime_43
  · exact prime_5499005985799

private theorem prime_1492478939369582110051401727 : Nat.Prime 1492478939369582110051401727 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 2605259, 31826201015577894773] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_2605259
  · exact prime_31826201015577894773

private theorem prime_1531800807240174832559929453 : Nat.Prime 1531800807240174832559929453 := by
  apply prime_of_lucas_list (a := 5) (fuel := 91) (by decide +kernel)
    [2, 2, 3, 17, 419, 992911981, 18048759271967] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_419
  · exact prime_992911981
  · exact prime_18048759271967

private theorem prime_4876882943927 : Nat.Prime 4876882943927 := by
  apply prime_of_lucas_list (a := 5) (fuel := 43) (by decide +kernel)
    [2, 7, 41, 283, 3331, 9013] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_41
  · exact prime_283
  · exact prime_3331
  · exact prime_9013

private theorem prime_154819789 : Nat.Prime 154819789 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 3, 2711, 4759] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_2711
  · exact prime_4759

private theorem prime_53955935024813 : Nat.Prime 53955935024813 := by
  apply prime_of_lucas_list (a := 2) (fuel := 46) (by decide +kernel)
    [2, 2, 151, 577, 154819789] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_151
  · exact prime_577
  · exact prime_154819789

private theorem prime_1578820675476863719395963907 : Nat.Prime 1578820675476863719395963907 := by
  apply prime_of_lucas_list (a := 2) (fuel := 91) (by decide +kernel)
    [2, 3, 4876882943927, 53955935024813] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_4876882943927
  · exact prime_53955935024813

private theorem prime_1670157430682247773284801021 : Nat.Prime 1670157430682247773284801021 := by
  apply prime_of_lucas_list (a := 14) (fuel := 91) (by decide +kernel)
    [2, 2, 3, 5, 7, 23, 172894143962965608000497] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_23
  · exact prime_172894143962965608000497

private theorem prime_19121 : Nat.Prime 19121 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 5, 239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_239

private theorem prime_88883 : Nat.Prime 88883 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 19, 2339] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_2339

private theorem prime_94327 : Nat.Prime 94327 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 79, 199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
  · exact prime_199

private theorem prime_759332351 : Nat.Prime 759332351 := by
  apply prime_of_lucas_list (a := 7) (fuel := 30) (by decide +kernel)
    [2, 5, 5, 7, 23, 94327] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_23
  · exact prime_94327

private theorem prime_23431477687159 : Nat.Prime 23431477687159 := by
  apply prime_of_lucas_list (a := 3) (fuel := 45) (by decide +kernel)
    [2, 3, 37, 139, 759332351] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_139
  · exact prime_759332351

private theorem prime_18557304785367752120081243 : Nat.Prime 18557304785367752120081243 := by
  apply prime_of_lucas_list (a := 2) (fuel := 84) (by decide +kernel)
    [2, 233, 19121, 88883, 23431477687159] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_233
  · exact prime_19121
  · exact prime_88883
  · exact prime_23431477687159

private theorem prime_1670157430683097690807311871 : Nat.Prime 1670157430683097690807311871 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 5, 18557304785367752120081243] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_18557304785367752120081243

private theorem prime_14401 : Nat.Prime 14401 := by
  apply prime_of_lucas_list (a := 11) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 3, 5, 5] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_5
  · exact prime_5

private theorem prime_14633 : Nat.Prime 14633 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 31, 59] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_31
  · exact prime_59

private theorem prime_47176793 : Nat.Prime 47176793 := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 13, 31, 14633] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_31
  · exact prime_14633

private theorem prime_14945542904321 : Nat.Prime 14945542904321 := by
  apply prime_of_lucas_list (a := 3) (fuel := 44) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 7, 19, 47, 101, 1321] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_19
  · exact prime_47
  · exact prime_101
  · exact prime_1321

private theorem prime_1766778107668490611957121023 : Nat.Prime 1766778107668490611957121023 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 29, 14401, 47176793, 14945542904321] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_14401
  · exact prime_47176793
  · exact prime_14945542904321

private theorem prime_14073001 : Nat.Prime 14073001 := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 3, 5, 5, 5, 4691] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_4691

private theorem prime_506628037 : Nat.Prime 506628037 := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide +kernel)
    [2, 2, 3, 3, 14073001] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_14073001

private theorem prime_163838539877 : Nat.Prime 163838539877 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 2, 11, 269, 1171, 11821] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_269
  · exact prime_1171
  · exact prime_11821

private theorem prime_166010395685661462899 : Nat.Prime 166010395685661462899 := by
  apply prime_of_lucas_list (a := 2) (fuel := 68) (by decide +kernel)
    [2, 506628037, 163838539877] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_506628037
  · exact prime_163838539877

private theorem prime_332020791371322925799 : Nat.Prime 332020791371322925799 := by
  apply prime_of_lucas_list (a := 7) (fuel := 69) (by decide +kernel)
    [2, 166010395685661462899] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_166010395685661462899

private theorem prime_1826449693541561128049556991 : Nat.Prime 1826449693541561128049556991 := by
  apply prime_of_lucas_list (a := 11) (fuel := 91) (by decide +kernel)
    [2, 3, 5, 29, 6323, 332020791371322925799] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_6323
  · exact prime_332020791371322925799

private theorem prime_974387 : Nat.Prime 974387 := by
  apply prime_of_lucas_list (a := 6) (fuel := 20) (by decide +kernel)
    [2, 7, 79, 881] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_79
  · exact prime_881

private theorem prime_80177 : Nat.Prime 80177 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 5011] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5011

private theorem prime_104871517 : Nat.Prime 104871517 := by
  apply prime_of_lucas_list (a := 19) (fuel := 27) (by decide +kernel)
    [2, 2, 3, 109, 80177] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_109
  · exact prime_80177

private theorem prime_1074903981761 : Nat.Prime 1074903981761 := by
  apply prime_of_lucas_list (a := 12) (fuel := 40) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 5, 7, 127, 601, 6287] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_127
  · exact prime_601
  · exact prime_6287

private theorem prime_1977111708865874379845894143 : Nat.Prime 1977111708865874379845894143 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 974387, 104871517, 1074903981761] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_974387
  · exact prime_104871517
  · exact prime_1074903981761

private theorem prime_14149 : Nat.Prime 14149 := by
  apply prime_of_lucas_list (a := 6) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 3, 3, 131] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_131

private theorem prime_38281 : Nat.Prime 38281 := by
  apply prime_of_lucas_list (a := 14) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 5, 11, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_29

private theorem prime_51973 : Nat.Prime 51973 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 61, 71] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_71

private theorem prime_658111 : Nat.Prime 658111 := by
  apply prime_of_lucas_list (a := 6) (fuel := 20) (by decide +kernel)
    [2, 3, 5, 21937] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_21937

private theorem prime_205224018019 : Nat.Prime 205224018019 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 3, 51973, 658111] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_51973
  · exact prime_658111

private theorem prime_2212485364591954434853940431 : Nat.Prime 2212485364591954434853940431 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 3, 3, 3, 3, 5, 8191, 14149, 38281, 205224018019] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_8191
  · exact prime_14149
  · exact prime_38281
  · exact prime_205224018019

private theorem prime_18257 : Nat.Prime 18257 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 7, 163] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_163

private theorem prime_188317 : Nat.Prime 188317 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 3, 5231] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5231

private theorem prime_18078433 : Nat.Prime 18078433 := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 188317] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_188317

private theorem prime_7109004401 : Nat.Prime 7109004401 := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 2, 5, 5, 59, 227, 1327] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_59
  · exact prime_227
  · exact prime_1327

private theorem prime_2296466467189259245050674407 : Nat.Prime 2296466467189259245050674407 := by
  apply prime_of_lucas_list (a := 6) (fuel := 91) (by decide +kernel)
    [2, 3, 7, 7, 3329, 18257, 18078433, 7109004401] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_3329
  · exact prime_18257
  · exact prime_18078433
  · exact prime_7109004401

private theorem prime_179461 : Nat.Prime 179461 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 3, 5, 997] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_997

private theorem prime_257263 : Nat.Prime 257263 := by
  apply prime_of_lucas_list (a := 21) (fuel := 18) (by decide +kernel)
    [2, 3, 53, 809] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_809

private theorem prime_6044668427359 : Nat.Prime 6044668427359 := by
  apply prime_of_lucas_list (a := 3) (fuel := 43) (by decide +kernel)
    [2, 3, 3, 11, 53, 2239, 257263] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_53
  · exact prime_2239
  · exact prime_257263

private theorem prime_2410339703518538781618601807 : Nat.Prime 2410339703518538781618601807 := by
  apply prime_of_lucas_list (a := 17) (fuel := 91) (by decide +kernel)
    [2, 3, 113, 563, 5821, 179461, 6044668427359] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_113
  · exact prime_563
  · exact prime_5821
  · exact prime_179461
  · exact prime_6044668427359

private theorem prime_71389 : Nat.Prime 71389 := by
  apply prime_of_lucas_list (a := 11) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 3, 3, 661] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_661

private theorem prime_12109 : Nat.Prime 12109 := by
  apply prime_of_lucas_list (a := 6) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 1009] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1009

private theorem prime_48437 : Nat.Prime 48437 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 12109] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_12109

private theorem prime_290623 : Nat.Prime 290623 := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide +kernel)
    [2, 3, 48437] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_48437

private theorem prime_1163952089953 : Nat.Prime 1163952089953 := by
  apply prime_of_lucas_list (a := 5) (fuel := 41) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 41719, 290623] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_41719
  · exact prime_290623

private theorem prime_2410339945339319281109694463 : Nat.Prime 2410339945339319281109694463 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 23, 373, 653, 863, 71389, 1163952089953] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_373
  · exact prime_653
  · exact prime_863
  · exact prime_71389
  · exact prime_1163952089953

private theorem prime_32507 : Nat.Prime 32507 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 16253] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_16253

private theorem prime_1874623 : Nat.Prime 1874623 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 97, 3221] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_97
  · exact prime_3221

private theorem prime_29981677971613 : Nat.Prime 29981677971613 := by
  apply prime_of_lucas_list (a := 5) (fuel := 45) (by decide +kernel)
    [2, 2, 3, 41, 32507, 1874623] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_32507
  · exact prime_1874623

private theorem prime_5756482170549697 : Nat.Prime 5756482170549697 := by
  apply prime_of_lucas_list (a := 5) (fuel := 53) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 29981677971613] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_29981677971613

private theorem prime_103616679069894547 : Nat.Prime 103616679069894547 := by
  apply prime_of_lucas_list (a := 2) (fuel := 57) (by decide +kernel)
    [2, 3, 3, 5756482170549697] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5756482170549697

private theorem prime_166963564752707137464827 : Nat.Prime 166963564752707137464827 := by
  apply prime_of_lucas_list (a := 2) (fuel := 78) (by decide +kernel)
    [2, 7, 179, 643, 103616679069894547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_179
  · exact prime_643
  · exact prime_103616679069894547

private theorem prime_2429319867151888850113232851 : Nat.Prime 2429319867151888850113232851 := by
  apply prime_of_lucas_list (a := 12) (fuel := 91) (by decide +kernel)
    [2, 3, 5, 5, 97, 166963564752707137464827] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_97
  · exact prime_166963564752707137464827

private theorem prime_515369 : Nat.Prime 515369 := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 7, 9203] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_9203

private theorem prime_12368857 : Nat.Prime 12368857 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 3, 515369] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_515369

private theorem prime_675562231627 : Nat.Prime 675562231627 := by
  apply prime_of_lucas_list (a := 2) (fuel := 40) (by decide +kernel)
    [2, 3, 9103, 12368857] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_9103
  · exact prime_12368857

private theorem prime_15277 : Nat.Prime 15277 := by
  apply prime_of_lucas_list (a := 6) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 19, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_67

private theorem prime_13921 : Nat.Prime 13921 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 5, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29

private theorem prime_5429191 : Nat.Prime 5429191 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 3, 5, 13, 13921] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_13921

private theorem prime_13768330650563 : Nat.Prime 13768330650563 := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide +kernel)
    [2, 83, 15277, 5429191] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_83
  · exact prime_15277
  · exact prime_5429191

private theorem prime_2511368328619646551068120271 : Nat.Prime 2511368328619646551068120271 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 3, 5, 675562231627, 13768330650563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_675562231627
  · exact prime_13768330650563

private theorem prime_127844887 : Nat.Prime 127844887 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 3, 13, 641, 2557] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_641
  · exact prime_2557

private theorem prime_13216921 : Nat.Prime 13216921 := by
  apply prime_of_lucas_list (a := 19) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 3, 5, 83, 1327] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_83
  · exact prime_1327

private theorem prime_21570015073 : Nat.Prime 21570015073 := by
  apply prime_of_lucas_list (a := 7) (fuel := 35) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 17, 13216921] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_13216921

private theorem prime_905940633067 : Nat.Prime 905940633067 := by
  apply prime_of_lucas_list (a := 2) (fuel := 40) (by decide +kernel)
    [2, 3, 7, 21570015073] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_21570015073

private theorem prime_2565876817137006391970262013 : Nat.Prime 2565876817137006391970262013 := by
  apply prime_of_lucas_list (a := 6) (fuel := 92) (by decide +kernel)
    [2, 2, 3, 13, 29, 59, 83, 127844887, 905940633067] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_29
  · exact prime_59
  · exact prime_83
  · exact prime_127844887
  · exact prime_905940633067

private theorem prime_1168327 : Nat.Prime 1168327 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 3, 47, 1381] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_47
  · exact prime_1381

private theorem prime_60397 : Nat.Prime 60397 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 7, 719] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_719

private theorem prime_1489476629299 : Nat.Prime 1489476629299 := by
  apply prime_of_lucas_list (a := 3) (fuel := 41) (by decide +kernel)
    [2, 3, 7, 601, 977, 60397] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_601
  · exact prime_977
  · exact prime_60397

private theorem prime_27843132190064204369 : Nat.Prime 27843132190064204369 := by
  apply prime_of_lucas_list (a := 3) (fuel := 65) (by decide +kernel)
    [2, 2, 2, 2, 1168327, 1489476629299] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1168327
  · exact prime_1489476629299

private theorem prime_142769948146911477789520327 : Nat.Prime 142769948146911477789520327 := by
  apply prime_of_lucas_list (a := 5) (fuel := 87) (by decide +kernel)
    [2, 3, 7, 7, 107, 163, 27843132190064204369] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_107
  · exact prime_163
  · exact prime_27843132190064204369

private theorem prime_2569859066644406600211365887 : Nat.Prime 2569859066644406600211365887 := by
  apply prime_of_lucas_list (a := 5) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 142769948146911477789520327] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_142769948146911477789520327

private theorem prime_99181 : Nat.Prime 99181 := by
  apply prime_of_lucas_list (a := 7) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 3, 5, 19, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_29

private theorem prime_16662409 : Nat.Prime 16662409 := by
  apply prime_of_lucas_list (a := 17) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 3, 7, 99181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_99181

private theorem prime_37619 : Nat.Prime 37619 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 7, 2687] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2687

private theorem prime_75239 : Nat.Prime 75239 := by
  apply prime_of_lucas_list (a := 13) (fuel := 17) (by decide +kernel)
    [2, 37619] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_37619

private theorem prime_204650081 : Nat.Prime 204650081 := by
  apply prime_of_lucas_list (a := 3) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 2, 2, 5, 17, 75239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_75239

private theorem prime_30427667 : Nat.Prime 30427667 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 23, 269, 2459] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_269
  · exact prime_2459

private theorem prime_243421337 : Nat.Prime 243421337 := by
  apply prime_of_lucas_list (a := 3) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 30427667] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_30427667

private theorem prime_298897178005069783 : Nat.Prime 298897178005069783 := by
  apply prime_of_lucas_list (a := 3) (fuel := 59) (by decide +kernel)
    [2, 3, 204650081, 243421337] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_204650081
  · exact prime_243421337

private theorem prime_2569859066894998827709819453 : Nat.Prime 2569859066894998827709819453 := by
  apply prime_of_lucas_list (a := 2) (fuel := 92) (by decide +kernel)
    [2, 2, 3, 43, 16662409, 298897178005069783] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_16662409
  · exact prime_298897178005069783

private theorem prime_91823 : Nat.Prime 91823 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 31, 1481] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_1481

private theorem prime_550939 : Nat.Prime 550939 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 3, 91823] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_91823

private theorem prime_57713 : Nat.Prime 57713 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 3607] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3607

private theorem prime_31857577 : Nat.Prime 31857577 := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 3, 23, 57713] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_57713

private theorem prime_892012157 : Nat.Prime 892012157 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 2, 7, 31857577] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_31857577

private theorem prime_111059701056538477279 : Nat.Prime 111059701056538477279 := by
  apply prime_of_lucas_list (a := 12) (fuel := 67) (by decide +kernel)
    [2, 3, 7, 29, 37, 967, 2857, 892012157] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29
  · exact prime_37
  · exact prime_967
  · exact prime_2857
  · exact prime_892012157

private theorem prime_2569859066896306589611829203 : Nat.Prime 2569859066896306589611829203 := by
  apply prime_of_lucas_list (a := 2) (fuel := 92) (by decide +kernel)
    [2, 3, 7, 550939, 111059701056538477279] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_550939
  · exact prime_111059701056538477279

private theorem prime_707212843 : Nat.Prime 707212843 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 3, 7, 3301, 5101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_3301
  · exact prime_5101

private theorem prime_80622264103 : Nat.Prime 80622264103 := by
  apply prime_of_lucas_list (a := 3) (fuel := 37) (by decide +kernel)
    [2, 3, 19, 707212843] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_707212843

private theorem prime_39509 : Nat.Prime 39509 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 7, 17, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_83

private theorem prime_30156391 : Nat.Prime 30156391 := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide +kernel)
    [2, 3, 3, 5, 11, 83, 367] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_83
  · exact prime_367

private theorem prime_107230396681711 : Nat.Prime 107230396681711 := by
  apply prime_of_lucas_list (a := 6) (fuel := 47) (by decide +kernel)
    [2, 3, 3, 5, 39509, 30156391] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_39509
  · exact prime_30156391

private theorem prime_449548182779402671739852117 : Nat.Prime 449548182779402671739852117 := by
  apply prime_of_lucas_list (a := 2) (fuel := 89) (by decide +kernel)
    [2, 2, 13, 80622264103, 107230396681711] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_80622264103
  · exact prime_107230396681711

private theorem prime_2697289096676416030439112703 : Nat.Prime 2697289096676416030439112703 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 449548182779402671739852117] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_449548182779402671739852117

private theorem prime_10657 : Nat.Prime 10657 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 37] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_37

private theorem prime_28439 : Nat.Prime 28439 := by
  apply prime_of_lucas_list (a := 11) (fuel := 15) (by decide +kernel)
    [2, 59, 241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_59
  · exact prime_241

private theorem prime_341269 : Nat.Prime 341269 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 2, 3, 28439] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_28439

private theorem prime_145476149321 : Nat.Prime 145476149321 := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 5, 10657, 341269] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_10657
  · exact prime_341269

private theorem prime_31771 : Nat.Prime 31771 := by
  apply prime_of_lucas_list (a := 10) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 5, 353] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_353

private theorem prime_381253 : Nat.Prime 381253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 3, 31771] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_31771

private theorem prime_1120883821 : Nat.Prime 1120883821 := by
  apply prime_of_lucas_list (a := 6) (fuel := 31) (by decide +kernel)
    [2, 2, 3, 5, 7, 7, 381253] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_381253

private theorem prime_1840491234083 : Nat.Prime 1840491234083 := by
  apply prime_of_lucas_list (a := 2) (fuel := 41) (by decide +kernel)
    [2, 821, 1120883821] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_821
  · exact prime_1120883821

private theorem prime_2697289096676416030441995583 : Nat.Prime 2697289096676416030441995583 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 23, 73, 145476149321, 1840491234083] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_73
  · exact prime_145476149321
  · exact prime_1840491234083

private theorem prime_88843 : Nat.Prime 88843 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 13, 17, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_17
  · exact prime_67

private theorem prime_12793393 : Nat.Prime 12793393 := by
  apply prime_of_lucas_list (a := 11) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 88843] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_88843

private theorem prime_18773 : Nat.Prime 18773 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 13, 19, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_19
  · exact prime_19

private theorem prime_1044779 : Nat.Prime 1044779 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 7, 7, 7, 1523] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_1523

private theorem prime_2089559 : Nat.Prime 2089559 := by
  apply prime_of_lucas_list (a := 23) (fuel := 21) (by decide +kernel)
    [2, 1044779] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1044779

private theorem prime_156909164429 : Nat.Prime 156909164429 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 2, 18773, 2089559] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_18773
  · exact prime_2089559

private theorem prime_28557467926079 : Nat.Prime 28557467926079 := by
  apply prime_of_lucas_list (a := 7) (fuel := 45) (by decide +kernel)
    [2, 7, 13, 156909164429] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_156909164429

private theorem prime_2718520784984928352534003711 : Nat.Prime 2718520784984928352534003711 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 3, 5, 7, 31, 127, 12793393, 28557467926079] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_31
  · exact prime_127
  · exact prime_12793393
  · exact prime_28557467926079

private theorem prime_47939 : Nat.Prime 47939 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 11, 2179] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_2179

private theorem prime_121687 : Nat.Prime 121687 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 3, 17, 1193] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_1193

private theorem prime_3745087 : Nat.Prime 3745087 := by
  apply prime_of_lucas_list (a := 11) (fuel := 22) (by decide +kernel)
    [2, 3, 53, 11777] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_11777

private theorem prime_4157218844003 : Nat.Prime 4157218844003 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 7, 7, 47, 241, 3745087] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_47
  · exact prime_241
  · exact prime_3745087

private theorem prime_2718528599690577272288073343 : Nat.Prime 2718528599690577272288073343 := by
  apply prime_of_lucas_list (a := 6) (fuel := 92) (by decide +kernel)
    [2, 3, 7, 17, 157, 47939, 121687, 4157218844003] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_157
  · exact prime_47939
  · exact prime_121687
  · exact prime_4157218844003

private theorem prime_60937 : Nat.Prime 60937 := by
  apply prime_of_lucas_list (a := 10) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 2539] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_2539

private theorem prime_3033253 : Nat.Prime 3033253 := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 3, 109, 773] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_109
  · exact prime_773

private theorem prime_1848373380611 : Nat.Prime 1848373380611 := by
  apply prime_of_lucas_list (a := 2) (fuel := 41) (by decide +kernel)
    [2, 5, 60937, 3033253] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_60937
  · exact prime_3033253

private theorem prime_4577108518673213191 : Nat.Prime 4577108518673213191 := by
  apply prime_of_lucas_list (a := 11) (fuel := 62) (by decide +kernel)
    [2, 3, 5, 197, 419, 1848373380611] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_197
  · exact prime_419
  · exact prime_1848373380611

private theorem prime_507027896257205888040478757 : Nat.Prime 507027896257205888040478757 := by
  apply prime_of_lucas_list (a := 2) (fuel := 89) (by decide +kernel)
    [2, 2, 13, 23, 23, 4027, 4577108518673213191] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_23
  · exact prime_23
  · exact prime_4027
  · exact prime_4577108518673213191

private theorem prime_3042167377543235328242872543 : Nat.Prime 3042167377543235328242872543 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 507027896257205888040478757] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_507027896257205888040478757

private theorem prime_832189 : Nat.Prime 832189 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 7, 9907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_9907

private theorem prime_394457587 : Nat.Prime 394457587 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 3, 79, 832189] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
  · exact prime_832189

private theorem prime_1657459 : Nat.Prime 1657459 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 3, 11, 11, 761] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_11
  · exact prime_761

private theorem prime_1299447857 : Nat.Prime 1299447857 := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 2, 7, 7, 1657459] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_1657459

private theorem prime_3063601614480349665119858911 : Nat.Prime 3063601614480349665119858911 := by
  apply prime_of_lucas_list (a := 6) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 5, 37, 617, 2909, 394457587, 1299447857] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_617
  · exact prime_2909
  · exact prime_394457587
  · exact prime_1299447857

private theorem prime_90523 : Nat.Prime 90523 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 3, 47, 107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_47
  · exact prime_107

private theorem prime_12854267 : Nat.Prime 12854267 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 71, 90523] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_90523

private theorem prime_223326260057 : Nat.Prime 223326260057 := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 83, 251, 431, 3109] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_83
  · exact prime_251
  · exact prime_431
  · exact prime_3109

private theorem prime_13908703198132425637 : Nat.Prime 13908703198132425637 := by
  apply prime_of_lucas_list (a := 2) (fuel := 64) (by decide +kernel)
    [2, 2, 3, 3, 349, 4957, 223326260057] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_349
  · exact prime_4957
  · exact prime_223326260057

private theorem prime_3218151321585865808921575423 : Nat.Prime 3218151321585865808921575423 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 12854267, 13908703198132425637] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_12854267
  · exact prime_13908703198132425637

private theorem prime_38149 : Nat.Prime 38149 := by
  apply prime_of_lucas_list (a := 6) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 11, 17, 17] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_17
  · exact prime_17

private theorem prime_251191 : Nat.Prime 251191 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 3, 5, 2791] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_2791

private theorem prime_12057169 : Nat.Prime 12057169 := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 3, 251191] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_251191

private theorem prime_454652021 : Nat.Prime 454652021 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 2, 5, 53, 229, 1873] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_53
  · exact prime_229
  · exact prime_1873

private theorem prime_3218151321585865808921710591 : Nat.Prime 3218151321585865808921710591 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 5, 7, 127, 577, 38149, 12057169, 454652021] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_127
  · exact prime_577
  · exact prime_38149
  · exact prime_12057169
  · exact prime_454652021

private theorem prime_34511 : Nat.Prime 34511 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 5, 7, 17, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_17
  · exact prime_29

private theorem prime_37337 : Nat.Prime 37337 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 13, 359] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_359

private theorem prime_1792177 : Nat.Prime 1792177 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 3, 37337] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_37337

private theorem prime_138540139401479561 : Nat.Prime 138540139401479561 := by
  apply prime_of_lucas_list (a := 3) (fuel := 57) (by decide +kernel)
    [2, 2, 2, 5, 37, 79, 557, 1187, 1792177] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_37
  · exact prime_79
  · exact prime_557
  · exact prime_1187
  · exact prime_1792177

private theorem prime_3264288325578856991671578541 : Nat.Prime 3264288325578856991671578541 := by
  apply prime_of_lucas_list (a := 6) (fuel := 92) (by decide +kernel)
    [2, 2, 3, 3, 5, 3793, 34511, 138540139401479561] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_3793
  · exact prime_34511
  · exact prime_138540139401479561

private theorem prime_698923 : Nat.Prime 698923 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 3, 3, 3, 7, 43, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_43
  · exact prime_43

private theorem prime_2795693 : Nat.Prime 2795693 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 698923] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_698923

private theorem prime_66169 : Nat.Prime 66169 := by
  apply prime_of_lucas_list (a := 14) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 3, 3, 919] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_919

private theorem prime_2949417007 : Nat.Prime 2949417007 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 3, 17, 19, 23, 66169] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_19
  · exact prime_23
  · exact prime_66169

private theorem prime_16491328961101703 : Nat.Prime 16491328961101703 := by
  apply prime_of_lucas_list (a := 5) (fuel := 54) (by decide +kernel)
    [2, 2795693, 2949417007] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2795693
  · exact prime_2949417007

private theorem prime_499225510310470753217 : Nat.Prime 499225510310470753217 := by
  apply prime_of_lucas_list (a := 3) (fuel := 69) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 11, 43, 16491328961101703] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_43
  · exact prime_16491328961101703

private theorem prime_3314217381357307777855255807 : Nat.Prime 3314217381357307777855255807 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 181, 6113, 499225510310470753217] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_181
  · exact prime_6113
  · exact prime_499225510310470753217

private theorem prime_3717583 : Nat.Prime 3717583 := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide +kernel)
    [2, 3, 11, 23, 31, 79] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_23
  · exact prime_31
  · exact prime_79

private theorem prime_131711 : Nat.Prime 131711 := by
  apply prime_of_lucas_list (a := 13) (fuel := 18) (by decide +kernel)
    [2, 5, 13171] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13171

private theorem prime_379231273 : Nat.Prime 379231273 := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 3, 3, 7, 263, 2861] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_263
  · exact prime_2861

private theorem prime_1597666481316522559 : Nat.Prime 1597666481316522559 := by
  apply prime_of_lucas_list (a := 3) (fuel := 61) (by decide +kernel)
    [2, 3, 3, 1777, 131711, 379231273] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1777
  · exact prime_131711
  · exact prime_379231273

private theorem prime_3314217424841564011525832527 : Nat.Prime 3314217424841564011525832527 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 31, 3717583, 1597666481316522559] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_31
  · exact prime_3717583
  · exact prime_1597666481316522559

private theorem prime_22027 : Nat.Prime 22027 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 3671] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3671

private theorem prime_23143 : Nat.Prime 23143 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 3, 7, 19, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_29

private theorem prime_50311 : Nat.Prime 50311 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 5, 13, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_43

private theorem prime_301867 : Nat.Prime 301867 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 3, 50311] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_50311

private theorem prime_1634267 : Nat.Prime 1634267 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 19, 29, 1483] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_29
  · exact prime_1483

private theorem prime_3340314817537827373267505107 : Nat.Prime 3340314817537827373267505107 := by
  apply prime_of_lucas_list (a := 2) (fuel := 92) (by decide +kernel)
    [2, 3, 1033, 2143, 22027, 23143, 301867, 1634267] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1033
  · exact prime_2143
  · exact prime_22027
  · exact prime_23143
  · exact prime_301867
  · exact prime_1634267

private theorem prime_12383743 : Nat.Prime 12383743 := by
  apply prime_of_lucas_list (a := 6) (fuel := 24) (by decide +kernel)
    [2, 3, 7, 43, 6857] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_43
  · exact prime_6857

private theorem prime_123837431 : Nat.Prime 123837431 := by
  apply prime_of_lucas_list (a := 7) (fuel := 27) (by decide +kernel)
    [2, 5, 12383743] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_12383743

private theorem prime_2312899 : Nat.Prime 2312899 := by
  apply prime_of_lucas_list (a := 12) (fuel := 22) (by decide +kernel)
    [2, 3, 7, 7, 7867] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_7867

private theorem prime_69386971 : Nat.Prime 69386971 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 3, 5, 2312899] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_2312899

private theorem prime_269360221423 : Nat.Prime 269360221423 := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 3, 647, 69386971] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_647
  · exact prime_69386971

private theorem prime_2693602214231 : Nat.Prime 2693602214231 := by
  apply prime_of_lucas_list (a := 11) (fuel := 42) (by decide +kernel)
    [2, 5, 269360221423] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_269360221423

private theorem prime_15344163803928819305807 : Nat.Prime 15344163803928819305807 := by
  apply prime_of_lucas_list (a := 5) (fuel := 74) (by decide +kernel)
    [2, 23, 123837431, 2693602214231] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_123837431
  · exact prime_2693602214231

private theorem prime_3533546105751552082657070803 : Nat.Prime 3533546105751552082657070803 := by
  apply prime_of_lucas_list (a := 2) (fuel := 92) (by decide +kernel)
    [2, 3, 7, 5483, 15344163803928819305807] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_5483
  · exact prime_15344163803928819305807

private theorem prime_15278953 : Nat.Prime 15278953 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 3, 13, 13, 3767] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_13
  · exact prime_3767

private theorem prime_19404270311 : Nat.Prime 19404270311 := by
  apply prime_of_lucas_list (a := 23) (fuel := 35) (by decide +kernel)
    [2, 5, 127, 15278953] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_127
  · exact prime_15278953

private theorem prime_164377 : Nat.Prime 164377 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 761] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_761

private theorem prime_27381591907 : Nat.Prime 27381591907 := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide +kernel)
    [2, 3, 27763, 164377] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_27763
  · exact prime_164377

private theorem prime_3533556216764842611815888503 : Nat.Prime 3533556216764842611815888503 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 109, 10169, 19404270311, 27381591907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_109
  · exact prime_10169
  · exact prime_19404270311
  · exact prime_27381591907

private theorem prime_10131813127 : Nat.Prime 10131813127 := by
  apply prime_of_lucas_list (a := 3) (fuel := 34) (by decide +kernel)
    [2, 3, 3, 3, 109, 227, 7583] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_109
  · exact prime_227
  · exact prime_7583

private theorem prime_37856101295197721 : Nat.Prime 37856101295197721 := by
  apply prime_of_lucas_list (a := 3) (fuel := 56) (by decide +kernel)
    [2, 2, 2, 5, 29, 3221, 10131813127] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_3221
  · exact prime_10131813127

private theorem prime_34070491165677948901 : Nat.Prime 34070491165677948901 := by
  apply prime_of_lucas_list (a := 2) (fuel := 65) (by decide +kernel)
    [2, 2, 3, 3, 5, 5, 37856101295197721] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_37856101295197721

private theorem prime_3737976819374759778113880031 : Nat.Prime 3737976819374759778113880031 := by
  apply prime_of_lucas_list (a := 6) (fuel := 92) (by decide +kernel)
    [2, 3, 5, 7, 19, 31, 887, 34070491165677948901] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_31
  · exact prime_887
  · exact prime_34070491165677948901

private theorem prime_115153 : Nat.Prime 115153 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 3, 2399] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_2399

private theorem prime_1133641 : Nat.Prime 1133641 := by
  apply prime_of_lucas_list (a := 7) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 47, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_47
  · exact prime_67

private theorem prime_984000389 : Nat.Prime 984000389 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 2, 7, 31, 1133641] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_31
  · exact prime_1133641

private theorem prime_10211 : Nat.Prime 10211 := by
  apply prime_of_lucas_list (a := 6) (fuel := 14) (by decide +kernel)
    [2, 5, 1021] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1021

private theorem prime_81689 : Nat.Prime 81689 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 10211] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_10211

private theorem prime_9312547 : Nat.Prime 9312547 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 3, 19, 81689] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_81689

private theorem prime_5364027073 : Nat.Prime 5364027073 := by
  apply prime_of_lucas_list (a := 5) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 3, 9312547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_9312547

private theorem prime_3737976819510993666646257151 : Nat.Prime 3737976819510993666646257151 := by
  apply prime_of_lucas_list (a := 12) (fuel := 92) (by decide +kernel)
    [2, 3, 5, 5, 41, 115153, 984000389, 5364027073] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_41
  · exact prime_115153
  · exact prime_984000389
  · exact prime_5364027073

private theorem prime_22511 : Nat.Prime 22511 := by
  apply prime_of_lucas_list (a := 11) (fuel := 15) (by decide +kernel)
    [2, 5, 2251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2251

private theorem prime_59113 : Nat.Prime 59113 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 3, 821] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_821

private theorem prime_14503 : Nat.Prime 14503 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 2417] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2417

private theorem prime_78254765293 : Nat.Prime 78254765293 := by
  apply prime_of_lucas_list (a := 2) (fuel := 37) (by decide +kernel)
    [2, 2, 3, 11, 41, 997, 14503] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_41
  · exact prime_997
  · exact prime_14503

private theorem prime_28171715505481 : Nat.Prime 28171715505481 := by
  apply prime_of_lucas_list (a := 13) (fuel := 45) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 78254765293] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_78254765293

private theorem prime_659037235958052841400653141 : Nat.Prime 659037235958052841400653141 := by
  apply prime_of_lucas_list (a := 2) (fuel := 90) (by decide +kernel)
    [2, 2, 3, 5, 293, 22511, 59113, 28171715505481] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_293
  · exact prime_22511
  · exact prime_59113
  · exact prime_28171715505481

private theorem prime_3954223415748317048403918847 : Nat.Prime 3954223415748317048403918847 := by
  apply prime_of_lucas_list (a := 6) (fuel := 92) (by decide +kernel)
    [2, 3, 659037235958052841400653141] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_659037235958052841400653141

private theorem prime_347629 : Nat.Prime 347629 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 3, 59, 491] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_59
  · exact prime_491

private theorem prime_570649 : Nat.Prime 570649 := by
  apply prime_of_lucas_list (a := 11) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 3, 13, 31, 59] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_31
  · exact prime_59

private theorem prime_488757444607 : Nat.Prime 488757444607 := by
  apply prime_of_lucas_list (a := 5) (fuel := 39) (by decide +kernel)
    [2, 3, 3, 3, 3, 17, 311, 570649] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_311
  · exact prime_570649

private theorem prime_264249092214142758380993 : Nat.Prime 264249092214142758380993 := by
  apply prime_of_lucas_list (a := 3) (fuel := 78) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 19, 1279, 347629, 488757444607] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_1279
  · exact prime_347629
  · exact prime_488757444607

private theorem prime_3954223415892432236413179253 : Nat.Prime 3954223415892432236413179253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 92) (by decide +kernel)
    [2, 2, 3, 29, 43, 264249092214142758380993] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_43
  · exact prime_264249092214142758380993

private theorem prime_10939 : Nat.Prime 10939 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 1823] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1823

private theorem prime_1904042341 : Nat.Prime 1904042341 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 2, 3, 3, 5, 967, 10939] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_967
  · exact prime_10939

private theorem prime_44122999 : Nat.Prime 44122999 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 3, 1721, 4273] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1721
  · exact prime_4273

private theorem prime_231130035137689 : Nat.Prime 231130035137689 := by
  apply prime_of_lucas_list (a := 11) (fuel := 48) (by decide +kernel)
    [2, 2, 2, 3, 17, 37, 347, 44122999] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_37
  · exact prime_347
  · exact prime_44122999

private theorem prime_4010901635153202036790995187 : Nat.Prime 4010901635153202036790995187 := by
  apply prime_of_lucas_list (a := 5) (fuel := 92) (by decide +kernel)
    [2, 3, 7, 7, 31, 1904042341, 231130035137689] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_31
  · exact prime_1904042341
  · exact prime_231130035137689

private theorem prime_317729 : Nat.Prime 317729 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 2, 9929] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_9929

private theorem prime_165854539 : Nat.Prime 165854539 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 3, 3, 29, 317729] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_29
  · exact prime_317729

private theorem prime_20959 : Nat.Prime 20959 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 3, 7, 499] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_499

private theorem prime_7017534299 : Nat.Prime 7017534299 := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide +kernel)
    [2, 83, 2017, 20959] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_83
  · exact prime_2017
  · exact prime_20959

private theorem prime_1829892243807241 : Nat.Prime 1829892243807241 := by
  apply prime_of_lucas_list (a := 7) (fuel := 51) (by decide +kernel)
    [2, 2, 2, 3, 5, 41, 53, 7017534299] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_41
  · exact prime_53
  · exact prime_7017534299

private theorem prime_27314634106469300482520911 : Nat.Prime 27314634106469300482520911 := by
  apply prime_of_lucas_list (a := 3) (fuel := 85) (by decide +kernel)
    [2, 3, 3, 5, 165854539, 1829892243807241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_165854539
  · exact prime_1829892243807241

private theorem prime_4424970725248026678168387583 : Nat.Prime 4424970725248026678168387583 := by
  apply prime_of_lucas_list (a := 5) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 3, 3, 27314634106469300482520911] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_27314634106469300482520911

private theorem prime_18253 : Nat.Prime 18253 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 3, 3, 13, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_13

private theorem prime_73013 : Nat.Prime 73013 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 18253] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_18253

private theorem prime_10951951 : Nat.Prime 10951951 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 3, 5, 5, 73013] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_73013

private theorem prime_12353800729 : Nat.Prime 12353800729 := by
  apply prime_of_lucas_list (a := 11) (fuel := 34) (by decide +kernel)
    [2, 2, 2, 3, 47, 10951951] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_10951951

private theorem prime_2059367 : Nat.Prime 2059367 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 389, 2647] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_389
  · exact prime_2647

private theorem prime_4223257 : Nat.Prime 4223257 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 3, 149, 1181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_149
  · exact prime_1181

private theorem prime_16893029 : Nat.Prime 16893029 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 4223257] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_4223257

private theorem prime_59697832112735389 : Nat.Prime 59697832112735389 := by
  apply prime_of_lucas_list (a := 2) (fuel := 56) (by decide +kernel)
    [2, 2, 3, 11, 13, 2059367, 16893029] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_13
  · exact prime_2059367
  · exact prime_16893029

private theorem prime_4424970731244180352873791487 : Nat.Prime 4424970731244180352873791487 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 12353800729, 59697832112735389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_12353800729
  · exact prime_59697832112735389

private theorem prime_10159 : Nat.Prime 10159 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 1693] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1693

private theorem prime_369979 : Nat.Prime 369979 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 3, 7, 23, 383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_23
  · exact prime_383

private theorem prime_8104341998616202265051791 : Nat.Prime 8104341998616202265051791 := by
  apply prime_of_lucas_list (a := 7) (fuel := 83) (by decide +kernel)
    [2, 3, 3, 3, 3, 5, 7, 19, 521, 1973, 10159, 19471, 369979] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_521
  · exact prime_1973
  · exact prime_10159
  · exact prime_19471
  · exact prime_369979

private theorem prime_4424970731244446436718277887 : Nat.Prime 4424970731244446436718277887 := by
  apply prime_of_lucas_list (a := 7) (fuel := 92) (by decide +kernel)
    [2, 3, 7, 13, 8104341998616202265051791] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_8104341998616202265051791

private theorem prime_13241 : Nat.Prime 13241 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 5, 331] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_331

private theorem prime_47129 : Nat.Prime 47129 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 43, 137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_43
  · exact prime_137

private theorem prime_504563 : Nat.Prime 504563 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 43, 5867] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_5867

private theorem prime_411707 : Nat.Prime 411707 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 17, 12109] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_12109

private theorem prime_2470243 : Nat.Prime 2470243 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 3, 411707] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_411707

private theorem prime_2358760933411 : Nat.Prime 2358760933411 := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide +kernel)
    [2, 3, 5, 7, 4547, 2470243] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_4547
  · exact prime_2470243

private theorem prime_4456147802880508603859975863 : Nat.Prime 4456147802880508603859975863 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 13241, 47129, 504563, 2358760933411] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13241
  · exact prime_47129
  · exact prime_504563
  · exact prime_2358760933411

private theorem prime_153371 : Nat.Prime 153371 := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide +kernel)
    [2, 5, 7, 7, 313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_313

private theorem prime_1449662693 : Nat.Prime 1449662693 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 2, 17, 139, 153371] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_139
  · exact prime_153371

private theorem prime_1530843803809 : Nat.Prime 1530843803809 := by
  apply prime_of_lucas_list (a := 17) (fuel := 41) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 11, 1449662693] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_1449662693

private theorem prime_94483 : Nat.Prime 94483 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 3, 29, 181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_29
  · exact prime_181

private theorem prime_1611799291519 : Nat.Prime 1611799291519 := by
  apply prime_of_lucas_list (a := 3) (fuel := 41) (by decide +kernel)
    [2, 3, 13, 23, 37, 257, 94483] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_23
  · exact prime_37
  · exact prime_257
  · exact prime_94483

private theorem prime_4456147802880508603874143027 : Nat.Prime 4456147802880508603874143027 := by
  apply prime_of_lucas_list (a := 2) (fuel := 92) (by decide +kernel)
    [2, 3, 7, 43, 1530843803809, 1611799291519] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_43
  · exact prime_1530843803809
  · exact prime_1611799291519

private theorem prime_35801 : Nat.Prime 35801 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 5, 5, 179] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_179

private theorem prime_79687 : Nat.Prime 79687 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 3, 19, 233] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_233

private theorem prime_2714629 : Nat.Prime 2714629 := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 7, 17, 1901] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_1901

private theorem prime_2111981363 : Nat.Prime 2111981363 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 389, 2714629] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_389
  · exact prime_2714629

private theorem prime_4223962727 : Nat.Prime 4223962727 := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide +kernel)
    [2, 2111981363] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2111981363

private theorem prime_640386541115017 : Nat.Prime 640386541115017 := by
  apply prime_of_lucas_list (a := 5) (fuel := 50) (by decide +kernel)
    [2, 2, 2, 3, 6317, 4223962727] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_6317
  · exact prime_4223962727

private theorem prime_4592932934376181376493847807 : Nat.Prime 4592932934376181376493847807 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 419, 35801, 79687, 640386541115017] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_419
  · exact prime_35801
  · exact prime_79687
  · exact prime_640386541115017

private theorem prime_38453 : Nat.Prime 38453 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 9613] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_9613

private theorem prime_52069 : Nat.Prime 52069 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 4339] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_4339

private theorem prime_208277 : Nat.Prime 208277 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 52069] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_52069

private theorem prime_73189 : Nat.Prime 73189 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 3, 19, 107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_107

private theorem prime_15662447 : Nat.Prime 15662447 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 107, 73189] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_107
  · exact prime_73189

private theorem prime_717903920693 : Nat.Prime 717903920693 := by
  apply prime_of_lucas_list (a := 2) (fuel := 40) (by decide +kernel)
    [2, 2, 7, 1637, 15662447] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_1637
  · exact prime_15662447

private theorem prime_4680947376852168449317658623 : Nat.Prime 4680947376852168449317658623 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 47, 2887, 38453, 208277, 717903920693] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_2887
  · exact prime_38453
  · exact prime_208277
  · exact prime_717903920693

private theorem prime_51383 : Nat.Prime 51383 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 23, 1117] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_1117

private theorem prime_30007673 : Nat.Prime 30007673 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 73, 51383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_73
  · exact prime_51383

private theorem prime_80677 : Nat.Prime 80677 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 3, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_83

private theorem prime_355575683 : Nat.Prime 355575683 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 7, 11, 11, 79, 2657] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_11
  · exact prime_79
  · exact prime_2657

private theorem prime_57373558754783 : Nat.Prime 57373558754783 := by
  apply prime_of_lucas_list (a := 5) (fuel := 46) (by decide +kernel)
    [2, 80677, 355575683] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_80677
  · exact prime_355575683

private theorem prime_13540159866128789 : Nat.Prime 13540159866128789 := by
  apply prime_of_lucas_list (a := 2) (fuel := 54) (by decide +kernel)
    [2, 2, 59, 57373558754783] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_59
  · exact prime_57373558754783

private theorem prime_4858639310601716022375648127 : Nat.Prime 4858639310601716022375648127 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 1993, 30007673, 13540159866128789] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1993
  · exact prime_30007673
  · exact prime_13540159866128789

private theorem prime_70067 : Nat.Prime 70067 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 53, 661] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_661

private theorem prime_24571 : Nat.Prime 24571 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 3, 5, 7, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13

private theorem prime_853999 : Nat.Prime 853999 := by
  apply prime_of_lucas_list (a := 11) (fuel := 20) (by decide +kernel)
    [2, 3, 317, 449] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_317
  · exact prime_449

private theorem prime_209836094291 : Nat.Prime 209836094291 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 5, 24571, 853999] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_24571
  · exact prime_853999

private theorem prime_1259016565747 : Nat.Prime 1259016565747 := by
  apply prime_of_lucas_list (a := 5) (fuel := 41) (by decide +kernel)
    [2, 3, 209836094291] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_209836094291

private theorem prime_89974802053674342140250529 : Nat.Prime 89974802053674342140250529 := by
  apply prime_of_lucas_list (a := 7) (fuel := 87) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 197, 17977, 70067, 1259016565747] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_197
  · exact prime_17977
  · exact prime_70067
  · exact prime_1259016565747

private theorem prime_4858639310898414475573528567 : Nat.Prime 4858639310898414475573528567 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 3, 89974802053674342140250529] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_89974802053674342140250529

private theorem prime_57946799 : Nat.Prime 57946799 := by
  apply prime_of_lucas_list (a := 7) (fuel := 26) (by decide +kernel)
    [2, 7, 13, 23, 109, 127] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_23
  · exact prime_109
  · exact prime_127

private theorem prime_12437 : Nat.Prime 12437 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3109] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3109

private theorem prime_17422408313269 : Nat.Prime 17422408313269 := by
  apply prime_of_lucas_list (a := 6) (fuel := 44) (by decide +kernel)
    [2, 2, 3, 7, 7, 53, 79, 569, 12437] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_53
  · exact prime_79
  · exact prime_569
  · exact prime_12437

private theorem prime_4858639734602948666612252671 : Nat.Prime 4858639734602948666612252671 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 5, 7, 7639, 57946799, 17422408313269] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7639
  · exact prime_57946799
  · exact prime_17422408313269

private theorem prime_21433 : Nat.Prime 21433 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 19, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_47

private theorem prime_85733 : Nat.Prime 85733 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 21433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_21433

private theorem prime_514399 : Nat.Prime 514399 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 3, 85733] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_85733

private theorem prime_2057597 : Nat.Prime 2057597 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 514399] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_514399

private theorem prime_1226677 : Nat.Prime 1226677 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 3, 11, 9293] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_9293

private theorem prime_7360063 : Nat.Prime 7360063 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 3, 1226677] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1226677

private theorem prime_2347663 : Nat.Prime 2347663 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 3, 373, 1049] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_373
  · exact prime_1049

private theorem prime_178422389 : Nat.Prime 178422389 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 19, 2347663] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_2347663

private theorem prime_356844779 : Nat.Prime 356844779 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 178422389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_178422389

private theorem prime_4858639798171279711483768831 : Nat.Prime 4858639798171279711483768831 := by
  apply prime_of_lucas_list (a := 12) (fuel := 92) (by decide +kernel)
    [2, 3, 5, 23, 1303, 2057597, 7360063, 356844779] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_1303
  · exact prime_2057597
  · exact prime_7360063
  · exact prime_356844779

private theorem prime_822407 : Nat.Prime 822407 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 13, 47, 673] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_47
  · exact prime_673

private theorem prime_4661017 : Nat.Prime 4661017 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 3, 157, 1237] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_157
  · exact prime_1237

private theorem prime_31079382065811789638659 : Nat.Prime 31079382065811789638659 := by
  apply prime_of_lucas_list (a := 2) (fuel := 75) (by decide +kernel)
    [2, 3, 359, 1063, 3541, 822407, 4661017] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_359
  · exact prime_1063
  · exact prime_3541
  · exact prime_822407
  · exact prime_4661017

private theorem prime_4858639798348357074211561471 : Nat.Prime 4858639798348357074211561471 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 3, 3, 3, 5, 193, 31079382065811789638659] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_193
  · exact prime_31079382065811789638659

private theorem prime_13913 : Nat.Prime 13913 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 37, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_37
  · exact prime_47

private theorem prime_15877 : Nat.Prime 15877 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 7, 7] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7

private theorem prime_40559 : Nat.Prime 40559 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 7, 2897] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2897

private theorem prime_324473 : Nat.Prime 324473 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 40559] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_40559

private theorem prime_158489 : Nat.Prime 158489 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 11, 1801] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_1801

private theorem prime_45010877 : Nat.Prime 45010877 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 2, 71, 158489] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_71
  · exact prime_158489

private theorem prime_3789657212701193081 : Nat.Prime 3789657212701193081 := by
  apply prime_of_lucas_list (a := 6) (fuel := 62) (by decide +kernel)
    [2, 2, 2, 5, 13, 499, 324473, 45010877] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_499
  · exact prime_324473
  · exact prime_45010877

private theorem prime_5022736657239293102141554687 : Nat.Prime 5022736657239293102141554687 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 13913, 15877, 3789657212701193081] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13913
  · exact prime_15877
  · exact prime_3789657212701193081

private theorem prime_42043 : Nat.Prime 42043 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 3, 7, 7, 11, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_11
  · exact prime_13

private theorem prime_20499157769 : Nat.Prime 20499157769 := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide +kernel)
    [2, 2, 2, 59, 1033, 42043] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_59
  · exact prime_1033
  · exact prime_42043

private theorem prime_2705888825509 : Nat.Prime 2705888825509 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 2, 3, 11, 20499157769] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_20499157769

private theorem prime_14378873 : Nat.Prime 14378873 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 17, 105727] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_105727

private theorem prime_2752835235851 : Nat.Prime 2752835235851 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 5, 5, 7, 547, 14378873] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_547
  · exact prime_14378873

private theorem prime_5139717611178090846084979711 : Nat.Prime 5139717611178090846084979711 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 23, 2705888825509, 2752835235851] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_2705888825509
  · exact prime_2752835235851

private theorem prime_74551 : Nat.Prime 74551 := by
  apply prime_of_lucas_list (a := 11) (fuel := 17) (by decide +kernel)
    [2, 3, 5, 5, 7, 71] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_71

private theorem prime_117127 : Nat.Prime 117127 := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide +kernel)
    [2, 3, 3, 3, 3, 3, 241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_241

private theorem prime_850107767 : Nat.Prime 850107767 := by
  apply prime_of_lucas_list (a := 10) (fuel := 30) (by decide +kernel)
    [2, 19, 191, 117127] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_191
  · exact prime_117127

private theorem prime_2905680459941464217 : Nat.Prime 2905680459941464217 := by
  apply prime_of_lucas_list (a := 5) (fuel := 62) (by decide +kernel)
    [2, 2, 2, 11, 521, 74551, 850107767] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_521
  · exact prime_74551
  · exact prime_850107767

private theorem prime_5139717617826608684827123711 : Nat.Prime 5139717617826608684827123711 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 5, 7, 13, 31, 6967, 2905680459941464217] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_31
  · exact prime_6967
  · exact prime_2905680459941464217

private theorem prime_36241 : Nat.Prime 36241 := by
  apply prime_of_lucas_list (a := 19) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 151] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_151

private theorem prime_8187337 : Nat.Prime 8187337 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 3, 3, 17, 6689] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_6689

private theorem prime_97879 : Nat.Prime 97879 := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide +kernel)
    [2, 3, 11, 1483] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_1483

private theorem prime_1174549 : Nat.Prime 1174549 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 3, 97879] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_97879

private theorem prime_140945881 : Nat.Prime 140945881 := by
  apply prime_of_lucas_list (a := 11) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 3, 5, 1174549] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1174549

private theorem prime_5751581240390527653706202623 : Nat.Prime 5751581240390527653706202623 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 7, 461, 7103, 36241, 8187337, 140945881] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_461
  · exact prime_7103
  · exact prime_36241
  · exact prime_8187337
  · exact prime_140945881

private theorem prime_15107 : Nat.Prime 15107 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 7, 13, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_83

private theorem prime_79031 : Nat.Prime 79031 := by
  apply prime_of_lucas_list (a := 7) (fuel := 17) (by decide +kernel)
    [2, 5, 7, 1129] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_1129

private theorem prime_1418267 : Nat.Prime 1418267 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 577, 1229] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_577
  · exact prime_1229

private theorem prime_51665945327631961169 : Nat.Prime 51665945327631961169 := by
  apply prime_of_lucas_list (a := 3) (fuel := 66) (by decide +kernel)
    [2, 2, 2, 2, 1907, 15107, 79031, 1418267] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1907
  · exact prime_15107
  · exact prime_79031
  · exact prime_1418267

private theorem prime_87832107056974333987301 : Nat.Prime 87832107056974333987301 := by
  apply prime_of_lucas_list (a := 2) (fuel := 77) (by decide +kernel)
    [2, 2, 5, 5, 17, 51665945327631961169] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_17
  · exact prime_51665945327631961169

private theorem prime_8958874919811382066704703 : Nat.Prime 8958874919811382066704703 := by
  apply prime_of_lucas_list (a := 3) (fuel := 83) (by decide +kernel)
    [2, 3, 17, 87832107056974333987301] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_87832107056974333987301

private theorem prime_5751597698518907286824419327 : Nat.Prime 5751597698518907286824419327 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 107, 8958874919811382066704703] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_107
  · exact prime_8958874919811382066704703

private theorem prime_215191 : Nat.Prime 215191 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 3, 3, 5, 797] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_797

private theorem prime_9788927 : Nat.Prime 9788927 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 7, 7, 59, 1693] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_59
  · exact prime_1693

private theorem prime_330313673 : Nat.Prime 330313673 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 13, 17, 23, 8123] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_17
  · exact prime_23
  · exact prime_8123

private theorem prime_151689948051791 : Nat.Prime 151689948051791 := by
  apply prime_of_lucas_list (a := 7) (fuel := 48) (by decide +kernel)
    [2, 5, 19, 2417, 330313673] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_2417
  · exact prime_330313673

private theorem prime_5751597698521488329760757567 : Nat.Prime 5751597698521488329760757567 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 215191, 9788927, 151689948051791] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_215191
  · exact prime_9788927
  · exact prime_151689948051791

private theorem prime_173293 : Nat.Prime 173293 := by
  apply prime_of_lucas_list (a := 14) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 7, 2063] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_2063

private theorem prime_375983 : Nat.Prime 375983 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 53, 3547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_3547

private theorem prime_2255899 : Nat.Prime 2255899 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 3, 375983] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_375983

private theorem prime_13828660871 : Nat.Prime 13828660871 := by
  apply prime_of_lucas_list (a := 7) (fuel := 34) (by decide +kernel)
    [2, 5, 613, 2255899] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_613
  · exact prime_2255899

private theorem prime_655111429598603790517 : Nat.Prime 655111429598603790517 := by
  apply prime_of_lucas_list (a := 2) (fuel := 70) (by decide +kernel)
    [2, 2, 3, 11, 19, 109, 173293, 13828660871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_19
  · exact prime_109
  · exact prime_173293
  · exact prime_13828660871

private theorem prime_2696438644227853201767973 : Nat.Prime 2696438644227853201767973 := by
  apply prime_of_lucas_list (a := 2) (fuel := 82) (by decide +kernel)
    [2, 2, 3, 7, 7, 7, 655111429598603790517] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_655111429598603790517

private theorem prime_5969915158320466988714292223 : Nat.Prime 5969915158320466988714292223 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 3, 41, 2696438644227853201767973] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_41
  · exact prime_2696438644227853201767973

private theorem prime_1127209 : Nat.Prime 1127209 := by
  apply prime_of_lucas_list (a := 7) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 3, 67, 701] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_67
  · exact prime_701

private theorem prime_94685557 : Nat.Prime 94685557 := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide +kernel)
    [2, 2, 3, 7, 1127209] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1127209

private theorem prime_19073 : Nat.Prime 19073 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 149] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_149

private theorem prime_3318703 : Nat.Prime 3318703 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 3, 29, 19073] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_19073

private theorem prime_654255746827 : Nat.Prime 654255746827 := by
  apply prime_of_lucas_list (a := 5) (fuel := 40) (by decide +kernel)
    [2, 3, 11, 29, 103, 3318703] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_29
  · exact prime_103
  · exact prime_3318703

private theorem prime_6315282150950576649218244607 : Nat.Prime 6315282150950576649218244607 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 3, 7, 37, 37, 197, 94685557, 654255746827] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_37
  · exact prime_37
  · exact prime_197
  · exact prime_94685557
  · exact prime_654255746827

private theorem prime_91183 : Nat.Prime 91183 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 7, 13, 167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_167

private theorem prime_4671669823 : Nat.Prime 4671669823 := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide +kernel)
    [2, 3, 8539, 91183] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_8539
  · exact prime_91183

private theorem prime_6322753 : Nat.Prime 6322753 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 3, 3, 3659] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_3
  · exact prime_3659

private theorem prime_6834858056483 : Nat.Prime 6834858056483 := by
  apply prime_of_lucas_list (a := 2) (fuel := 43) (by decide +kernel)
    [2, 89, 6073, 6322753] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_89
  · exact prime_6073
  · exact prime_6322753

private theorem prime_1052547116985111438030746677 : Nat.Prime 1052547116985111438030746677 := by
  apply prime_of_lucas_list (a := 2) (fuel := 90) (by decide +kernel)
    [2, 2, 3, 41, 67, 4671669823, 6834858056483] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_67
  · exact prime_4671669823
  · exact prime_6834858056483

private theorem prime_6315282701910668628184480063 : Nat.Prime 6315282701910668628184480063 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 1052547116985111438030746677] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1052547116985111438030746677

private theorem prime_18089 : Nat.Prime 18089 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 7, 17, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_19

private theorem prime_217069 : Nat.Prime 217069 := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 18089] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_18089

private theorem prime_19102073 : Nat.Prime 19102073 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 11, 217069] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_217069

private theorem prime_10667 : Nat.Prime 10667 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 5333] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5333

private theorem prime_3125921683 : Nat.Prime 3125921683 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 3, 13, 13, 17, 17, 10667] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_13
  · exact prime_17
  · exact prime_17
  · exact prime_10667

private theorem prime_35940283095344756334383 : Nat.Prime 35940283095344756334383 := by
  apply prime_of_lucas_list (a := 5) (fuel := 75) (by decide +kernel)
    [2, 11, 109, 251, 19102073, 3125921683] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_109
  · exact prime_251
  · exact prime_19102073
  · exact prime_3125921683

private theorem prime_350849043576755511336246847 : Nat.Prime 350849043576755511336246847 := by
  apply prime_of_lucas_list (a := 5) (fuel := 89) (by decide +kernel)
    [2, 3, 1627, 35940283095344756334383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1627
  · exact prime_35940283095344756334383

private theorem prime_6315282784381599204052443247 : Nat.Prime 6315282784381599204052443247 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 350849043576755511336246847] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_350849043576755511336246847

private theorem prime_9406249 : Nat.Prime 9406249 := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 3, 349, 1123] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_349
  · exact prime_1123

private theorem prime_884187407 : Nat.Prime 884187407 := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide +kernel)
    [2, 47, 9406249] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_9406249

private theorem prime_522073 : Nat.Prime 522073 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 2417] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_2417

private theorem prime_123357496733 : Nat.Prime 123357496733 := by
  apply prime_of_lucas_list (a := 2) (fuel := 37) (by decide +kernel)
    [2, 2, 19, 3109, 522073] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_3109
  · exact prime_522073

private theorem prime_6315282784770462923889354643 : Nat.Prime 6315282784770462923889354643 := by
  apply prime_of_lucas_list (a := 2) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 3, 3, 3, 109, 1093, 884187407, 123357496733] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_109
  · exact prime_1093
  · exact prime_884187407
  · exact prime_123357496733

private theorem prime_70589 : Nat.Prime 70589 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 7, 2521] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_2521

private theorem prime_141179 : Nat.Prime 141179 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 70589] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_70589

private theorem prime_7058951 : Nat.Prime 7058951 := by
  apply prime_of_lucas_list (a := 7) (fuel := 23) (by decide +kernel)
    [2, 5, 5, 141179] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_141179

private theorem prime_14117903 : Nat.Prime 14117903 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 7058951] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7058951

private theorem prime_84707419 : Nat.Prime 84707419 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 3, 14117903] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_14117903

private theorem prime_365169547 : Nat.Prime 365169547 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 3, 3, 3, 3, 7, 61, 5279] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_61
  · exact prime_5279

private theorem prime_3480582132649459 : Nat.Prime 3480582132649459 := by
  apply prime_of_lucas_list (a := 3) (fuel := 52) (by decide +kernel)
    [2, 3, 3, 53, 97, 103, 365169547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_53
  · exact prime_97
  · exact prime_103
  · exact prime_365169547

private theorem prime_30072775165573632970904743 : Nat.Prime 30072775165573632970904743 := by
  apply prime_of_lucas_list (a := 5) (fuel := 85) (by decide +kernel)
    [2, 3, 17, 84707419, 3480582132649459] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_84707419
  · exact prime_3480582132649459

private theorem prime_6315282784770462923889996031 : Nat.Prime 6315282784770462923889996031 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 7, 30072775165573632970904743] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_30072775165573632970904743

private theorem prime_4528852561 : Nat.Prime 4528852561 := by
  apply prime_of_lucas_list (a := 33) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3, 3, 5, 701, 997] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_701
  · exact prime_997

private theorem prime_228199 : Nat.Prime 228199 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 73, 521] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_521

private theorem prime_912797 : Nat.Prime 912797 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 228199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_228199

private theorem prime_1118846317999 : Nat.Prime 1118846317999 := by
  apply prime_of_lucas_list (a := 12) (fuel := 41) (by decide +kernel)
    [2, 3, 17, 61, 197, 912797] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_61
  · exact prime_197
  · exact prime_912797

private theorem prime_6481669531462557969179205631 : Nat.Prime 6481669531462557969179205631 := by
  apply prime_of_lucas_list (a := 6) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 5, 61, 233, 4528852561, 1118846317999] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_61
  · exact prime_233
  · exact prime_4528852561
  · exact prime_1118846317999

private theorem prime_135427 : Nat.Prime 135427 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 3, 22571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_22571

private theorem prime_4062811 : Nat.Prime 4062811 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 3, 5, 135427] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_135427

private theorem prime_2559570931 : Nat.Prime 2559570931 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 3, 3, 5, 7, 4062811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_4062811

private theorem prime_26558835371 : Nat.Prime 26558835371 := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide +kernel)
    [2, 5, 269, 1613, 6121] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_269
  · exact prime_1613
  · exact prime_6121

private theorem prime_6680629722732390531056507383 : Nat.Prime 6680629722732390531056507383 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 7, 773, 1009, 2559570931, 26558835371] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_773
  · exact prime_1009
  · exact prime_2559570931
  · exact prime_26558835371

private theorem prime_26171 : Nat.Prime 26171 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 5, 2617] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2617

private theorem prime_28087 : Nat.Prime 28087 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 31, 151] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_151

private theorem prime_193723 : Nat.Prime 193723 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 3, 83, 389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_389

private theorem prime_4649353 : Nat.Prime 4649353 := by
  apply prime_of_lucas_list (a := 13) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 3, 193723] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_193723

private theorem prime_18597413 : Nat.Prime 18597413 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 4649353] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_4649353

private theorem prime_1707465682357 : Nat.Prime 1707465682357 := by
  apply prime_of_lucas_list (a := 5) (fuel := 41) (by decide +kernel)
    [2, 2, 3, 7, 1093, 18597413] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1093
  · exact prime_18597413

private theorem prime_68298627294281 : Nat.Prime 68298627294281 := by
  apply prime_of_lucas_list (a := 6) (fuel := 46) (by decide +kernel)
    [2, 2, 2, 5, 1707465682357] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_1707465682357

private theorem prime_7056161247126767577918820351 : Nat.Prime 7056161247126767577918820351 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 5, 937, 26171, 28087, 68298627294281] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_937
  · exact prime_26171
  · exact prime_28087
  · exact prime_68298627294281

private theorem prime_96152239 : Nat.Prime 96152239 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 3, 3, 3, 7, 13, 17, 1151] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_1151

private theorem prime_58199 : Nat.Prime 58199 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 7, 4157] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_4157

private theorem prime_574423780807 : Nat.Prime 574423780807 := by
  apply prime_of_lucas_list (a := 5) (fuel := 40) (by decide +kernel)
    [2, 3, 3, 71, 7723, 58199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_71
  · exact prime_7723
  · exact prime_58199

private theorem prime_8856030614879652190370567 : Nat.Prime 8856030614879652190370567 := by
  apply prime_of_lucas_list (a := 5) (fuel := 83) (by decide +kernel)
    [2, 7, 13, 881, 96152239, 574423780807] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_881
  · exact prime_96152239
  · exact prime_574423780807

private theorem prime_7067112430673962447915712467 : Nat.Prime 7067112430673962447915712467 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 7, 19, 8856030614879652190370567] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_8856030614879652190370567

private theorem prime_59863 : Nat.Prime 59863 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 3, 11, 907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_907

private theorem prime_2110529929 : Nat.Prime 2110529929 := by
  apply prime_of_lucas_list (a := 11) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 3, 13, 113, 59863] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_113
  · exact prime_59863

private theorem prime_1593499 : Nat.Prime 1593499 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 53, 5011] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_5011

private theorem prime_345017 : Nat.Prime 345017 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 7, 61, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_61
  · exact prime_101

private theorem prime_998479199 : Nat.Prime 998479199 := by
  apply prime_of_lucas_list (a := 7) (fuel := 30) (by decide +kernel)
    [2, 1447, 345017] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_1447
  · exact prime_345017

private theorem prime_3182151210254603 : Nat.Prime 3182151210254603 := by
  apply prime_of_lucas_list (a := 2) (fuel := 52) (by decide +kernel)
    [2, 1593499, 998479199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_1593499
  · exact prime_998479199

private theorem prime_38185814523055237 : Nat.Prime 38185814523055237 := by
  apply prime_of_lucas_list (a := 2) (fuel := 56) (by decide +kernel)
    [2, 2, 3, 3182151210254603] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3182151210254603

private theorem prime_7253307397273584438781935571 : Nat.Prime 7253307397273584438781935571 := by
  apply prime_of_lucas_list (a := 10) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 5, 2110529929, 38185814523055237] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_2110529929
  · exact prime_38185814523055237

private theorem prime_18371 : Nat.Prime 18371 := by
  apply prime_of_lucas_list (a := 11) (fuel := 15) (by decide +kernel)
    [2, 5, 11, 167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_167

private theorem prime_654191311 : Nat.Prime 654191311 := by
  apply prime_of_lucas_list (a := 6) (fuel := 30) (by decide +kernel)
    [2, 3, 5, 1187, 18371] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1187
  · exact prime_18371

private theorem prime_2783584157834879579 : Nat.Prime 2783584157834879579 := by
  apply prime_of_lucas_list (a := 2) (fuel := 62) (by decide +kernel)
    [2, 79, 3947, 6823, 654191311] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_79
  · exact prime_3947
  · exact prime_6823
  · exact prime_654191311

private theorem prime_38970178209688314107 : Nat.Prime 38970178209688314107 := by
  apply prime_of_lucas_list (a := 2) (fuel := 66) (by decide +kernel)
    [2, 7, 2783584157834879579] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2783584157834879579

private theorem prime_7728448286428262453121521503 : Nat.Prime 7728448286428262453121521503 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 7, 1873, 2521, 38970178209688314107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1873
  · exact prime_2521
  · exact prime_38970178209688314107

private theorem prime_234043 : Nat.Prime 234043 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 19, 2053] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_2053

private theorem prime_739393 : Nat.Prime 739393 := by
  apply prime_of_lucas_list (a := 13) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 3851] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3851

private theorem prime_2558909 : Nat.Prime 2558909 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 11, 11, 17, 311] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_11
  · exact prime_17
  · exact prime_311

private theorem prime_286946438425904715769 : Nat.Prime 286946438425904715769 := by
  apply prime_of_lucas_list (a := 7) (fuel := 68) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 3, 234043, 739393, 2558909] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_234043
  · exact prime_739393
  · exact prime_2558909

private theorem prime_7759724383738823648377626367 : Nat.Prime 7759724383738823648377626367 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 7, 7, 59, 1559, 286946438425904715769] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_59
  · exact prime_1559
  · exact prime_286946438425904715769

private theorem prime_533593 : Nat.Prime 533593 := by
  apply prime_of_lucas_list (a := 10) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 3, 3, 7411] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7411

private theorem prime_16633 : Nat.Prime 16633 := by
  apply prime_of_lucas_list (a := 15) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 7, 11] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_11

private theorem prime_18842200382561 : Nat.Prime 18842200382561 := by
  apply prime_of_lucas_list (a := 3) (fuel := 45) (by decide +kernel)
    [2, 2, 2, 2, 2, 5, 47, 97, 1553, 16633] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_47
  · exact prime_97
  · exact prime_1553
  · exact prime_16633

private theorem prime_490177544203877742559 : Nat.Prime 490177544203877742559 := by
  apply prime_of_lucas_list (a := 23) (fuel := 69) (by decide +kernel)
    [2, 3, 3, 3, 89, 5413, 18842200382561] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_89
  · exact prime_5413
  · exact prime_18842200382561

private theorem prime_7846659190331392088558534611 : Nat.Prime 7846659190331392088558534611 := by
  apply prime_of_lucas_list (a := 12) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 533593, 490177544203877742559] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_533593
  · exact prime_490177544203877742559

private theorem prime_53527 : Nat.Prime 53527 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 11, 811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_811

private theorem prime_30763 : Nat.Prime 30763 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 1709] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1709

private theorem prime_1230521 : Nat.Prime 1230521 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 5, 30763] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_30763

private theorem prime_2160763413660071533 : Nat.Prime 2160763413660071533 := by
  apply prime_of_lucas_list (a := 6) (fuel := 61) (by decide +kernel)
    [2, 2, 3, 3, 13, 191, 367, 53527, 1230521] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_191
  · exact prime_367
  · exact prime_53527
  · exact prime_1230521

private theorem prime_8208634058831152289192869843 : Nat.Prime 8208634058831152289192869843 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 29, 47, 97, 4789, 2160763413660071533] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_47
  · exact prime_97
  · exact prime_4789
  · exact prime_2160763413660071533

private theorem prime_16267 : Nat.Prime 16267 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 2711] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2711

private theorem prime_162671 : Nat.Prime 162671 := by
  apply prime_of_lucas_list (a := 11) (fuel := 18) (by decide +kernel)
    [2, 5, 16267] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_16267

private theorem prime_150791 : Nat.Prime 150791 := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide +kernel)
    [2, 5, 17, 887] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_887

private theorem prime_235535543 : Nat.Prime 235535543 := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide +kernel)
    [2, 11, 71, 150791] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_71
  · exact prime_150791

private theorem prime_53831 : Nat.Prime 53831 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 5, 7, 769] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_769

private theorem prime_11950483 : Nat.Prime 11950483 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 3, 37, 53831] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_53831

private theorem prime_645326083 : Nat.Prime 645326083 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 3, 3, 3, 11950483] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_11950483

private theorem prime_273618259193 : Nat.Prime 273618259193 := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 53, 645326083] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_53
  · exact prime_645326083

private theorem prime_8365936349658949314477522943 : Nat.Prime 8365936349658949314477522943 := by
  apply prime_of_lucas_list (a := 5) (fuel := 93) (by decide +kernel)
    [2, 3, 7, 19, 162671, 235535543, 273618259193] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_162671
  · exact prime_235535543
  · exact prime_273618259193

private theorem prime_1533487 : Nat.Prime 1533487 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 3, 131, 1951] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_131
  · exact prime_1951

private theorem prime_106877 : Nat.Prime 106877 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 7, 11, 347] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_347

private theorem prime_3764849203 : Nat.Prime 3764849203 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 3, 3, 19, 103, 106877] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_103
  · exact prime_106877

private theorem prime_15059396813 : Nat.Prime 15059396813 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 2, 3764849203] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3764849203

private theorem prime_11376320134444591 : Nat.Prime 11376320134444591 := by
  apply prime_of_lucas_list (a := 3) (fuel := 54) (by decide +kernel)
    [2, 3, 5, 13, 13, 149, 15059396813] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_13
  · exact prime_149
  · exact prime_15059396813

private theorem prime_8365960288759031544398692351 : Nat.Prime 8365960288759031544398692351 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 5, 23, 139, 1533487, 11376320134444591] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_23
  · exact prime_139
  · exact prime_1533487
  · exact prime_11376320134444591

private theorem prime_61027 : Nat.Prime 61027 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 3, 7, 1453] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1453

private theorem prime_1464649 : Nat.Prime 1464649 := by
  apply prime_of_lucas_list (a := 17) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 3, 61027] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_61027

private theorem prime_62331781 : Nat.Prime 62331781 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 2, 3, 5, 7, 19, 73, 107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_73
  · exact prime_107

private theorem prime_623317811 : Nat.Prime 623317811 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 5, 62331781] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_62331781

private theorem prime_265533387487 : Nat.Prime 265533387487 := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 3, 71, 623317811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71
  · exact prime_623317811

private theorem prime_118958957594177 : Nat.Prime 118958957594177 := by
  apply prime_of_lucas_list (a := 3) (fuel := 47) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 7, 265533387487] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_265533387487

private theorem prime_8485874533877848937342931967 : Nat.Prime 8485874533877848937342931967 := by
  apply prime_of_lucas_list (a := 3) (fuel := 93) (by decide +kernel)
    [2, 3, 1571, 5167, 1464649, 118958957594177] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1571
  · exact prime_5167
  · exact prime_1464649
  · exact prime_118958957594177

private theorem prime_540559 : Nat.Prime 540559 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 3, 3, 59, 509] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_59
  · exact prime_509

private theorem prime_283910023 : Nat.Prime 283910023 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 3, 3, 3, 3, 3, 11, 23, 2309] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_23
  · exact prime_2309

private theorem prime_26687542163 : Nat.Prime 26687542163 := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide +kernel)
    [2, 47, 283910023] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_283910023

private theorem prime_1850620923751073 : Nat.Prime 1850620923751073 := by
  apply prime_of_lucas_list (a := 3) (fuel := 51) (by decide +kernel)
    [2, 2, 2, 2, 2, 11, 197, 26687542163] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_197
  · exact prime_26687542163

private theorem prime_8849941462488892873413492691 : Nat.Prime 8849941462488892873413492691 := by
  apply prime_of_lucas_list (a := 10) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 7, 103, 409, 540559, 1850620923751073] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_103
  · exact prime_409
  · exact prime_540559
  · exact prime_1850620923751073

private theorem prime_16381 : Nat.Prime 16381 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 3, 5, 7, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13

private theorem prime_163811 : Nat.Prime 163811 := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide +kernel)
    [2, 5, 16381] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_16381

private theorem prime_393017 : Nat.Prime 393017 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 13, 3779] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_3779

private theorem prime_5903489 : Nat.Prime 5903489 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 17, 2713] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_2713

private theorem prime_679432572623957 : Nat.Prime 679432572623957 := by
  apply prime_of_lucas_list (a := 2) (fuel := 50) (by decide +kernel)
    [2, 2, 4481, 6421, 5903489] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_4481
  · exact prime_6421
  · exact prime_5903489

private theorem prime_9185864946837202398863163391 : Nat.Prime 9185864946837202398863163391 := by
  apply prime_of_lucas_list (a := 7) (fuel := 93) (by decide +kernel)
    [2, 3, 5, 7, 163811, 393017, 679432572623957] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_163811
  · exact prime_393017
  · exact prime_679432572623957

private theorem prime_11549 : Nat.Prime 11549 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 2887] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2887

private theorem prime_56636297 : Nat.Prime 56636297 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 613, 11549] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_613
  · exact prime_11549

private theorem prime_13093 : Nat.Prime 13093 := by
  apply prime_of_lucas_list (a := 6) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 1091] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1091

private theorem prime_165159082273 : Nat.Prime 165159082273 := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 23, 29, 197, 13093] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_29
  · exact prime_197
  · exact prime_13093

private theorem prime_9717279583533462051379390627 : Nat.Prime 9717279583533462051379390627 := by
  apply prime_of_lucas_list (a := 5) (fuel := 93) (by decide +kernel)
    [2, 3, 7, 7, 1277, 2767, 56636297, 165159082273] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_1277
  · exact prime_2767
  · exact prime_56636297
  · exact prime_165159082273

private theorem prime_36713 : Nat.Prime 36713 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 13, 353] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_353

private theorem prime_1835651 : Nat.Prime 1835651 := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide +kernel)
    [2, 5, 5, 36713] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_36713

private theorem prime_223949423 : Nat.Prime 223949423 := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide +kernel)
    [2, 61, 1835651] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_1835651

private theorem prime_5317849 : Nat.Prime 5317849 := by
  apply prime_of_lucas_list (a := 7) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 3, 3, 73859] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_73859

private theorem prime_53178491 : Nat.Prime 53178491 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 5, 5317849] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5317849

private theorem prime_313753096901 : Nat.Prime 313753096901 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 2, 5, 5, 59, 53178491] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_59
  · exact prime_53178491

private theorem prime_62123113186399 : Nat.Prime 62123113186399 := by
  apply prime_of_lucas_list (a := 3) (fuel := 46) (by decide +kernel)
    [2, 3, 3, 11, 313753096901] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_313753096901

private theorem prime_9717279596696714317297323421 : Nat.Prime 9717279596696714317297323421 := by
  apply prime_of_lucas_list (a := 6) (fuel := 93) (by decide +kernel)
    [2, 2, 3, 5, 7, 1663, 223949423, 62123113186399] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_1663
  · exact prime_223949423
  · exact prime_62123113186399

private theorem prime_234121 : Nat.Prime 234121 := by
  apply prime_of_lucas_list (a := 14) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 3, 5, 1951] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1951

private theorem prime_300980806939 : Nat.Prime 300980806939 := by
  apply prime_of_lucas_list (a := 3) (fuel := 39) (by decide +kernel)
    [2, 3, 3, 3, 7, 19, 179, 234121] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_179
  · exact prime_234121

private theorem prime_1127051699567 : Nat.Prime 1127051699567 := by
  apply prime_of_lucas_list (a := 5) (fuel := 41) (by decide +kernel)
    [2, 13, 17, 443, 1867, 3083] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_17
  · exact prime_443
  · exact prime_1867
  · exact prime_3083

private theorem prime_9966989365190865825701024767 : Nat.Prime 9966989365190865825701024767 := by
  apply prime_of_lucas_list (a := 5) (fuel := 94) (by decide +kernel)
    [2, 3, 59, 83, 300980806939, 1127051699567] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_59
  · exact prime_83
  · exact prime_300980806939
  · exact prime_1127051699567

private theorem prime_16948543 : Nat.Prime 16948543 := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide +kernel)
    [2, 3, 13, 151, 1439] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_151
  · exact prime_1439

private theorem prime_17020673 : Nat.Prime 17020673 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 17, 3911] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_3911

private theorem prime_42030707 : Nat.Prime 42030707 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 23, 941, 971] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_941
  · exact prime_971

private theorem prime_252184243 : Nat.Prime 252184243 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 3, 42030707] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_42030707

private theorem prime_156858599147 : Nat.Prime 156858599147 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 311, 252184243] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_311
  · exact prime_252184243

private theorem prime_10045473314478586204262854327 : Nat.Prime 10045473314478586204262854327 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 37, 16948543, 17020673, 156858599147] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_16948543
  · exact prime_17020673
  · exact prime_156858599147

private theorem prime_11059 : Nat.Prime 11059 := by
  apply prime_of_lucas_list (a := 10) (fuel := 14) (by decide +kernel)
    [2, 3, 19, 97] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_97

private theorem prime_39537551 : Nat.Prime 39537551 := by
  apply prime_of_lucas_list (a := 11) (fuel := 26) (by decide +kernel)
    [2, 5, 5, 13, 13, 4679] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_13
  · exact prime_13
  · exact prime_4679

private theorem prime_828981696789247 : Nat.Prime 828981696789247 := by
  apply prime_of_lucas_list (a := 3) (fuel := 50) (by decide +kernel)
    [2, 3, 7, 11, 13, 3491, 39537551] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_3491
  · exact prime_39537551

private theorem prime_41037909917854883489 : Nat.Prime 41037909917854883489 := by
  apply prime_of_lucas_list (a := 15) (fuel := 66) (by decide +kernel)
    [2, 2, 2, 2, 2, 7, 13, 17, 828981696789247] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_828981696789247

private theorem prime_10279436266952269594834875151 : Nat.Prime 10279436266952269594834875151 := by
  apply prime_of_lucas_list (a := 12) (fuel := 94) (by decide +kernel)
    [2, 3, 5, 5, 151, 11059, 41037909917854883489] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_151
  · exact prime_11059
  · exact prime_41037909917854883489

private theorem prime_32309 : Nat.Prime 32309 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 41, 197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_41
  · exact prime_197

private theorem prime_444817 : Nat.Prime 444817 := by
  apply prime_of_lucas_list (a := 10) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3089] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3089

private theorem prime_1843999 : Nat.Prime 1843999 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 13, 47, 503] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_47
  · exact prime_503

private theorem prime_486815737 : Nat.Prime 486815737 := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 3, 11, 1843999] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_1843999

private theorem prime_444420072095979044996443 : Nat.Prime 444420072095979044996443 := by
  apply prime_of_lucas_list (a := 2) (fuel := 79) (by decide +kernel)
    [2, 3, 3, 3529, 32309, 444817, 486815737] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3529
  · exact prime_32309
  · exact prime_444817
  · exact prime_486815737

private theorem prime_10279436267579995310767726591 : Nat.Prime 10279436267579995310767726591 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 3, 5, 257, 444420072095979044996443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_257
  · exact prime_444420072095979044996443

private theorem prime_41411 : Nat.Prime 41411 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 5, 41, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_41
  · exact prime_101

private theorem prime_7101161 : Nat.Prime 7101161 := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 5, 11, 16139] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_16139

private theorem prime_691241 : Nat.Prime 691241 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 5, 11, 1571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_1571

private theorem prime_8294893 : Nat.Prime 8294893 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 691241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_691241

private theorem prime_643693 : Nat.Prime 643693 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 7, 79, 97] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_79
  · exact prime_97

private theorem prime_242028569 : Nat.Prime 242028569 := by
  apply prime_of_lucas_list (a := 3) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 47, 643693] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_47
  · exact prime_643693

private theorem prime_10626616398787264745015472127 : Nat.Prime 10626616398787264745015472127 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 3, 41411, 7101161, 8294893, 242028569] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_41411
  · exact prime_7101161
  · exact prime_8294893
  · exact prime_242028569

private theorem prime_48163 : Nat.Prime 48163 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 23, 349] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_349

private theorem prime_21587 : Nat.Prime 21587 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 43, 251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_251

private theorem prime_245579583377 : Nat.Prime 245579583377 := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 2, 41, 157, 593, 4021] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_41
  · exact prime_157
  · exact prime_593
  · exact prime_4021

private theorem prime_383975075958404026571 : Nat.Prime 383975075958404026571 := by
  apply prime_of_lucas_list (a := 6) (fuel := 69) (by decide +kernel)
    [2, 5, 7243, 21587, 245579583377] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7243
  · exact prime_21587
  · exact prime_245579583377

private theorem prime_767950151916808053143 : Nat.Prime 767950151916808053143 := by
  apply prime_of_lucas_list (a := 5) (fuel := 70) (by decide +kernel)
    [2, 383975075958404026571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_383975075958404026571

private theorem prime_10874114251030152521476734847 : Nat.Prime 10874114251030152521476734847 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 7, 7, 48163, 767950151916808053143] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_48163
  · exact prime_767950151916808053143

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
    4592932934376181376493847807, 4680947376852168449317658623, 4858639310601716022375648127,
    4858639310898414475573528567, 4858639734602948666612252671, 4858639798171279711483768831,
    4858639798348357074211561471, 5022736657239293102141554687, 5139717611178090846084979711,
    5139717617826608684827123711, 5751581240390527653706202623, 5751597698518907286824419327,
    5751597698521488329760757567}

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
  · exact prime_5751597698521488329760757567

private def group9 : Finset ℕ :=
  {5969915158320466988714292223, 6315282150950576649218244607, 6315282701910668628184480063,
    6315282784381599204052443247, 6315282784770462923889354643, 6315282784770462923889996031,
    6481669531462557969179205631, 6680629722732390531056507383, 7056161247126767577918820351,
    7067112430673962447915712467, 7253307397273584438781935571, 7728448286428262453121521503,
    7759724383738823648377626367, 7846659190331392088558534611, 8208634058831152289192869843,
    8365936349658949314477522943, 8365960288759031544398692351, 8485874533877848937342931967,
    8849941462488892873413492691, 9185864946837202398863163391, 9717279583533462051379390627,
    9717279596696714317297323421, 9966989365190865825701024767, 10045473314478586204262854327,
    10279436266952269594834875151, 10279436267579995310767726591, 10626616398787264745015472127,
    10874114251030152521476734847}

private theorem prime_of_mem_group9 {p : ℕ} (hp : p ∈ group9) : p.Prime := by
  simp only [group9, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_10874114251030152521476734847

/-- Eighth-prime candidates supported by an earlier exterior divisor. -/
def eighthSourcePrimes : Finset ℕ :=
  group1 ∪ group2 ∪ group3 ∪ group4 ∪ group5 ∪ group6 ∪ group7 ∪ group8 ∪ group9

theorem prime_of_mem_eighthSourcePrimes {p : ℕ} (hp : p ∈ eighthSourcePrimes) : p.Prime := by
  simp only [eighthSourcePrimes, Finset.mem_union] at hp
  rcases hp with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
  · exact prime_of_mem_group1 h1
  · exact prime_of_mem_group2 h2
  · exact prime_of_mem_group3 h3
  · exact prime_of_mem_group4 h4
  · exact prime_of_mem_group5 h5
  · exact prime_of_mem_group6 h6
  · exact prime_of_mem_group7 h7
  · exact prime_of_mem_group8 h8
  · exact prime_of_mem_group9 h9

end OMA.Erdos1052Z11EighthSourcePrimes
