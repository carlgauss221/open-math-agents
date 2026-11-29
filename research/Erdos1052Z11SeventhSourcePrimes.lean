import Erdos1052Z11SixthCorePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeventhSourcePrimes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private prime_2 prime_3 prime_5 prime_7 from Erdos1052Z11Core46CandidatePrimes
open private prime_11 prime_13 prime_17 prime_19 from Erdos1052Z11Core46CandidatePrimes
open private prime_23 prime_29 prime_31 prime_37 from Erdos1052Z11Core46CandidatePrimes
open private prime_41 prime_43 prime_47 prime_53 from Erdos1052Z11Core46CandidatePrimes
open private prime_59 prime_61 prime_67 prime_71 from Erdos1052Z11Core46CandidatePrimes
open private prime_73 prime_79 prime_83 prime_89 from Erdos1052Z11Core46CandidatePrimes
open private prime_97 prime_101 prime_103 prime_107 from Erdos1052Z11Core46CandidatePrimes
open private prime_109 prime_113 prime_127 prime_137 from Erdos1052Z11Core46CandidatePrimes
open private prime_139 prime_149 prime_157 prime_163 from Erdos1052Z11Core46CandidatePrimes
open private prime_167 prime_179 prime_181 prime_191 from Erdos1052Z11Core46CandidatePrimes
open private prime_193 prime_197 prime_223 prime_227 from Erdos1052Z11Core46CandidatePrimes
open private prime_229 prime_233 prime_239 prime_241 from Erdos1052Z11Core46CandidatePrimes
open private prime_251 prime_269 prime_281 prime_283 from Erdos1052Z11Core46CandidatePrimes
open private prime_311 prime_313 prime_317 prime_337 from Erdos1052Z11Core46CandidatePrimes
open private prime_349 prime_359 prime_397 prime_401 from Erdos1052Z11Core46CandidatePrimes
open private prime_409 prime_419 prime_431 prime_433 from Erdos1052Z11Core46CandidatePrimes
open private prime_439 prime_443 prime_463 prime_571 from Erdos1052Z11Core46CandidatePrimes
open private prime_599 prime_619 prime_643 prime_661 from Erdos1052Z11Core46CandidatePrimes
open private prime_709 prime_829 prime_919 prime_983 from Erdos1052Z11Core46CandidatePrimes
open private prime_1013 prime_1063 prime_1181 prime_2161 from Erdos1052Z11Core46CandidatePrimes
open private prime_7001 prime_9733 from Erdos1052Z11Core46CandidatePrimes
open private prime_449 prime_541 prime_613 prime_953 from Erdos1052Z11FifthCorePrimes
open private prime_1153 prime_4943 from Erdos1052Z11FifthCorePrimes
open private prime_199 prime_347 prime_353 prime_379 from Erdos1052Z11FifthSourcePrimes
open private prime_389 prime_479 prime_701 prime_827 from Erdos1052Z11FifthSourcePrimes
open private prime_883 prime_1303 prime_2039 prime_13219 from Erdos1052Z11FifthSourcePrimes
open private prime_173 prime_257 prime_271 prime_277 from Erdos1052Z11FourthHighCorePrimes
open private prime_293 prime_331 prime_467 prime_503 from Erdos1052Z11FourthHighCorePrimes
open private prime_1061 prime_1237 prime_2441 prime_3491 from Erdos1052Z11FourthHighCorePrimes
open private prime_751 prime_823 prime_1033 prime_1709 from Erdos1052Z11SixthCorePrimes
open private prime_1871 prime_2207 prime_4139 prime_4679 from Erdos1052Z11SixthCorePrimes
open private prime_6599 prime_13127 prime_8447183 prime_2332489783323924247 from Erdos1052Z11SixthCorePrimes
open private prime_211 prime_487 prime_509 prime_569 from Erdos1052Z11SixthSourcePrimes
open private prime_593 prime_641 prime_691 prime_743 from Erdos1052Z11SixthSourcePrimes
open private prime_761 prime_769 prime_773 prime_821 from Erdos1052Z11SixthSourcePrimes
open private prime_1021 prime_1039 prime_1553 prime_1741 from Erdos1052Z11SixthSourcePrimes
open private prime_1811 prime_1987 prime_2179 prime_2389 from Erdos1052Z11SixthSourcePrimes
open private prime_2579 prime_2671 prime_3023 prime_3137 from Erdos1052Z11SixthSourcePrimes
open private prime_4289 prime_6257 prime_6833 prime_14081 from Erdos1052Z11SixthSourcePrimes
open private prime_69809 prime_2345807 prime_22036661 prime_46094689 from Erdos1052Z11SixthSourcePrimes
open private prime_238669487153 prime_94353219403755181 prime_1476949494201244717 from Erdos1052Z11SixthSourcePrimes

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem prime_523 : Nat.Prime 523 := by norm_num
private theorem prime_631 : Nat.Prime 631 := by norm_num
private theorem prime_659 : Nat.Prime 659 := by norm_num
private theorem prime_797 : Nat.Prime 797 := by norm_num
private theorem prime_811 : Nat.Prime 811 := by norm_num
private theorem prime_1051 : Nat.Prime 1051 := by norm_num
private theorem prime_1231 : Nat.Prime 1231 := by norm_num
private theorem prime_1307 : Nat.Prime 1307 := by norm_num
private theorem prime_1423 : Nat.Prime 1423 := by norm_num
private theorem prime_1489 : Nat.Prime 1489 := by norm_num
private theorem prime_1579 : Nat.Prime 1579 := by norm_num
private theorem prime_1597 : Nat.Prime 1597 := by norm_num
private theorem prime_1733 : Nat.Prime 1733 := by norm_num
private theorem prime_1787 : Nat.Prime 1787 := by norm_num
private theorem prime_1999 : Nat.Prime 1999 := by norm_num
private theorem prime_2063 : Nat.Prime 2063 := by norm_num
private theorem prime_2137 : Nat.Prime 2137 := by norm_num
private theorem prime_2141 : Nat.Prime 2141 := by norm_num
private theorem prime_2239 : Nat.Prime 2239 := by norm_num
private theorem prime_2251 : Nat.Prime 2251 := by norm_num
private theorem prime_2447 : Nat.Prime 2447 := by norm_num
private theorem prime_2477 : Nat.Prime 2477 := by norm_num
private theorem prime_2521 : Nat.Prime 2521 := by norm_num
private theorem prime_2543 : Nat.Prime 2543 := by norm_num
private theorem prime_2591 : Nat.Prime 2591 := by norm_num
private theorem prime_2843 : Nat.Prime 2843 := by norm_num
private theorem prime_2857 : Nat.Prime 2857 := by norm_num
private theorem prime_2879 : Nat.Prime 2879 := by norm_num
private theorem prime_2917 : Nat.Prime 2917 := by norm_num
private theorem prime_2999 : Nat.Prime 2999 := by norm_num
private theorem prime_3041 : Nat.Prime 3041 := by norm_num
private theorem prime_3163 : Nat.Prime 3163 := by norm_num
private theorem prime_3329 : Nat.Prime 3329 := by norm_num
private theorem prime_3389 : Nat.Prime 3389 := by norm_num
private theorem prime_3463 : Nat.Prime 3463 := by norm_num
private theorem prime_3467 : Nat.Prime 3467 := by norm_num
private theorem prime_3631 : Nat.Prime 3631 := by norm_num
private theorem prime_3767 : Nat.Prime 3767 := by norm_num
private theorem prime_4271 : Nat.Prime 4271 := by norm_num
private theorem prime_4327 : Nat.Prime 4327 := by norm_num
private theorem prime_4357 : Nat.Prime 4357 := by norm_num
private theorem prime_4561 : Nat.Prime 4561 := by norm_num
private theorem prime_4643 : Nat.Prime 4643 := by norm_num
private theorem prime_4783 : Nat.Prime 4783 := by norm_num
private theorem prime_4789 : Nat.Prime 4789 := by norm_num
private theorem prime_4801 : Nat.Prime 4801 := by norm_num
private theorem prime_4861 : Nat.Prime 4861 := by norm_num
private theorem prime_5231 : Nat.Prime 5231 := by norm_num
private theorem prime_5417 : Nat.Prime 5417 := by norm_num
private theorem prime_5923 : Nat.Prime 5923 := by norm_num
private theorem prime_5927 : Nat.Prime 5927 := by norm_num
private theorem prime_6043 : Nat.Prime 6043 := by norm_num
private theorem prime_6373 : Nat.Prime 6373 := by norm_num
private theorem prime_6871 : Nat.Prime 6871 := by norm_num
private theorem prime_6997 : Nat.Prime 6997 := by norm_num
private theorem prime_7603 : Nat.Prime 7603 := by norm_num
private theorem prime_7673 : Nat.Prime 7673 := by norm_num
private theorem prime_8017 : Nat.Prime 8017 := by norm_num
private theorem prime_8069 : Nat.Prime 8069 := by norm_num
private theorem prime_8501 : Nat.Prime 8501 := by norm_num
private theorem prime_8609 : Nat.Prime 8609 := by norm_num
private theorem prime_8641 : Nat.Prime 8641 := by norm_num
private theorem prime_9029 : Nat.Prime 9029 := by norm_num
private theorem prime_9221 : Nat.Prime 9221 := by norm_num
private theorem prime_9311 : Nat.Prime 9311 := by norm_num
private theorem prime_9479 : Nat.Prime 9479 := by norm_num

private theorem prime_1149339649797187947661 : Nat.Prime 1149339649797187947661 :=
  Erdos1052Z11SuppliesFirstSieve.q_prime_of_mem_pairCandidates (b := 0) (p := 574669824898593973831) (by decide +kernel)

private theorem prime_9194717198377503581287 : Nat.Prime 9194717198377503581287 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_17520646718308761651703 : Nat.Prime 17520646718308761651703 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_35041293895100411982967 : Nat.Prime 35041293895100411982967 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_53917788955420250865421 : Nat.Prime 53917788955420250865421 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_57036999860165631842623 : Nat.Prime 57036999860165631842623 :=
  Erdos1052Z11FourthHighSourcePrime.high_source_prime

private theorem prime_60336660955433136406351 : Nat.Prime 60336660955433136406351 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_87762416054060474957647 : Nat.Prime 87762416054060474957647 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_91093684069060194970621 : Nat.Prime 91093684069060194970621 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_114073999773451109268991 : Nat.Prime 114073999773451109268991 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_117926762237962366222207 : Nat.Prime 117926762237962366222207 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_140165173746470093213623 : Nat.Prime 140165173746470093213623 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_202283778371677490937853 : Nat.Prime 202283778371677490937853 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_235853524475924732444413 : Nat.Prime 235853524475924732444413 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_239461034749679768948911 : Nat.Prime 239461034749679768948911 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_255308116139494302809983 : Nat.Prime 255308116139494302809983 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_271981677421906042716751 : Nat.Prime 271981677421906042716751 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_296547839236551427688413 : Nat.Prime 296547839236551427688413 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_331851635537959957370323 : Nat.Prime 331851635537959957370323 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_371358321973635051420991 : Nat.Prime 371358321973635051420991 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_543963354843812085433501 : Nat.Prime 543963354843812085433501 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_571404709088399468910847 : Nat.Prime 571404709088399468910847 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_593095670727597189855691 : Nat.Prime 593095670727597189855691 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_627406935769849692972061 : Nat.Prime 627406935769849692972061 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_663703262391977082609661 : Nat.Prime 663703262391977082609661 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_770908455605585512674931 : Nat.Prime 770908455605585512674931 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_791219425227363033347071 : Nat.Prime 791219425227363033347071 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_855944496988117465063423 : Nat.Prime 855944496988117465063423 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_885413500643748100440061 : Nat.Prime 885413500643748100440061 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_1186191341455798014309631 : Nat.Prime 1186191341455798014309631 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_1254813997507323646333951 : Nat.Prime 1254813997507323646333951 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_1327406542818340180588543 : Nat.Prime 1327406542818340180588543 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_1571367446443149456572173 : Nat.Prime 1571367446443149456572173 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_1825183993901852376292147 : Nat.Prime 1825183993901852376292147 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_1886828195807397859555327 : Nat.Prime 1886828195807397859555327 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_1915688278889500021618687 : Nat.Prime 1915688278889500021618687 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_1995983545048621501322707 : Nat.Prime 1995983545048621501322707 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_1995983545048621501322743 : Nat.Prime 1995983545048621501322743 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_2242643004939868120804147 : Nat.Prime 2242643004939868120804147 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_2650699191257238008233741 : Nat.Prime 2650699191257238008233741 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_3059542147760114316681391 : Nat.Prime 3059542147760114316681391 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_3541654002574992401758207 : Nat.Prime 3541654002574992401758207 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_3567284557698361578221791 : Nat.Prime 3567284557698361578221791 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_3650367991050600437972287 : Nat.Prime 3650367991050600437972287 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_4980041209378758845262643 : Nat.Prime 4980041209378758845262643 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_5019255987694575602150911 : Nat.Prime 5019255987694575602150911 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_5019255987694575602212687 : Nat.Prime 5019255987694575602212687 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_5309626168607359317925183 : Nat.Prime 5309626168607359317925183 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_5616794627116874309042047 : Nat.Prime 5616794627116874309042047 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_6375562496258772745646167 : Nat.Prime 6375562496258772745646167 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_8169883094490750468410167 : Nat.Prime 8169883094490750468410167 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_8970572019759472483216591 : Nat.Prime 8970572019759472483216591 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_8970572137458044237769523 : Nat.Prime 8970572137458044237769523 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_9206916948100224388164403 : Nat.Prime 9206916948100224388164403 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_9273546379485389180895223 : Nat.Prime 9273546379485389180895223 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_10377555076940688227544271 : Nat.Prime 10377555076940688227544271 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_10602796765028952032934967 : Nat.Prime 10602796765028952032934967 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_11022335772356283591445261 : Nat.Prime 11022335772356283591445261 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_11233589239702460305485007 : Nat.Prime 11233589239702460305485007 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_11233589239702460305498111 : Nat.Prime 11233589239702460305498111 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_13048104756007138176826147 : Nat.Prime 13048104756007138176826147 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_13695111951809879441014783 : Nat.Prime 13695111951809879441014783 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_16339766181373686927327187 : Nat.Prime 16339766181373686927327187 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_17284992449924083934638093 : Nat.Prime 17284992449924083934638093 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_21238504685082634939750573 : Nat.Prime 21238504685082634939750573 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_23319983427649720469553151 : Nat.Prime 23319983427649720469553151 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_24476337182972976403480333 : Nat.Prime 24476337182972976403480333 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_27605907945161120219346943 : Nat.Prime 27605907945161120219346943 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_29202943942003483972947967 : Nat.Prime 29202943942003483972947967 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_32679532362730743741292051 : Nat.Prime 32679532362730743741292051 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_33919972491693442354511743 : Nat.Prime 33919972491693442354511743 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_37958123424615855290093791 : Nat.Prime 37958123424615855290093791 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_39840329656477971558875233 : Nat.Prime 39840329656477971558875233 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_42476887265389505509064527 : Nat.Prime 42476887265389505509064527 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_42477008793086533287018367 : Nat.Prime 42477008793086533287018367 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_44934352490674414150811647 : Nat.Prime 44934352490674414150811647 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_49338141158757472811195647 : Nat.Prime 49338141158757472811195647 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_52111542413472831843761107 : Nat.Prime 52111542413472831843761107 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_53192736038273885736525823 : Nat.Prime 53192736038273885736525823 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_58405887880410622697925427 : Nat.Prime 58405887880410622697925427 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_58405887884006967945723391 : Nat.Prime 58405887884006967945723391 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_61302024895918020850961203 : Nat.Prime 61302024895918020850961203 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_71203889984235387733494271 : Nat.Prime 71203889984235387733494271 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_78480260269363954720879423 : Nat.Prime 78480260269363954720879423 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_80307866039808001878569791 : Nat.Prime 80307866039808001878569791 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_87823276023035245826490367 : Nat.Prime 87823276023035245826490367 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_95067730554074187268772863 : Nat.Prime 95067730554074187268772863 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_98523384875472072704605603 : Nat.Prime 98523384875472072704605603 :=
  Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes (by decide +kernel)

private theorem prime_466201 : Nat.Prime 466201 := by
  apply prime_of_lucas_list (a := 29) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 5, 7, 37] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_37

private theorem prime_317949083 : Nat.Prime 317949083 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 11, 31, 466201] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_31
  · exact prime_466201

private theorem prime_15817 : Nat.Prime 15817 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 3, 659] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_659

private theorem prime_380367217 : Nat.Prime 380367217 := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 167, 15817] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_167
  · exact prime_15817

private theorem prime_37732471248704547433 : Nat.Prime 37732471248704547433 := by
  apply prime_of_lucas_list (a := 5) (fuel := 66) (by decide +kernel)
    [2, 2, 2, 3, 13, 317949083, 380367217] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_317949083
  · exact prime_380367217

private theorem prime_404567556728610157576627 : Nat.Prime 404567556728610157576627 := by
  apply prime_of_lucas_list (a := 3) (fuel := 79) (by decide +kernel)
    [2, 3, 1787, 37732471248704547433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1787
  · exact prime_37732471248704547433

private theorem prime_1265083 : Nat.Prime 1265083 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 7, 7, 13, 331] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_13
  · exact prime_331

private theorem prime_544694890330308871 : Nat.Prime 544694890330308871 := by
  apply prime_of_lucas_list (a := 15) (fuel := 59) (by decide +kernel)
    [2, 3, 3, 5, 109, 4861, 9029, 1265083] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_109
  · exact prime_4861
  · exact prime_9029
  · exact prime_1265083

private theorem prime_39218032103782238713 : Nat.Prime 39218032103782238713 := by
  apply prime_of_lucas_list (a := 5) (fuel := 66) (by decide +kernel)
    [2, 2, 2, 3, 3, 544694890330308871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_544694890330308871

private theorem prime_728749472552481559764967 : Nat.Prime 728749472552481559764967 := by
  apply prime_of_lucas_list (a := 3) (fuel := 80) (by decide +kernel)
    [2, 3, 19, 163, 39218032103782238713] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_163
  · exact prime_39218032103782238713

private theorem prime_2755583943089070897861373 : Nat.Prime 2755583943089070897861373 := by
  apply prime_of_lucas_list (a := 2) (fuel := 82) (by decide +kernel)
    [2, 2, 3, 3, 7, 47, 101, 4139, 4679, 14081, 8447183] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_47
  · exact prime_101
  · exact prime_4139
  · exact prime_4679
  · exact prime_14081
  · exact prime_8447183

private theorem prime_4485286009879736241608293 : Nat.Prime 4485286009879736241608293 := by
  apply prime_of_lucas_list (a := 5) (fuel := 82) (by decide +kernel)
    [2, 2, 3, 41, 181, 3023, 69809, 238669487153] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_181
  · exact prime_3023
  · exact prime_69809
  · exact prime_238669487153

private theorem prime_71479 : Nat.Prime 71479 := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide +kernel)
    [2, 3, 3, 11, 19, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_19
  · exact prime_19

private theorem prime_19577 : Nat.Prime 19577 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2447] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2447

private theorem prime_4972559 : Nat.Prime 4972559 := by
  apply prime_of_lucas_list (a := 7) (fuel := 23) (by decide +kernel)
    [2, 127, 19577] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_127
  · exact prime_19577

private theorem prime_397804721 : Nat.Prime 397804721 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 2, 5, 4972559] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_4972559

private theorem prime_18379 : Nat.Prime 18379 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 1021] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1021

private theorem prime_955709 : Nat.Prime 955709 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 13, 18379] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_18379

private theorem prime_30582689 : Nat.Prime 30582689 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 2, 2, 955709] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_955709

private theorem prime_36148738399 : Nat.Prime 36148738399 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 3, 197, 30582689] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_197
  · exact prime_30582689

private theorem prime_6167267644844684101399447 : Nat.Prime 6167267644844684101399447 := by
  apply prime_of_lucas_list (a := 7) (fuel := 83) (by decide +kernel)
    [2, 3, 71479, 397804721, 36148738399] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71479
  · exact prime_397804721
  · exact prime_36148738399

private theorem prime_11883466318528263000948733 : Nat.Prime 11883466318528263000948733 := by
  apply prime_of_lucas_list (a := 5) (fuel := 84) (by decide +kernel)
    [2, 2, 3, 3, 137, 1033, 2332489783323924247] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_137
  · exact prime_1033
  · exact prime_2332489783323924247

private theorem prime_92419 : Nat.Prime 92419 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 73, 211] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_211

private theorem prime_2772571 : Nat.Prime 2772571 := by
  apply prime_of_lucas_list (a := 7) (fuel := 22) (by decide +kernel)
    [2, 3, 5, 92419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_92419

private theorem prime_17551 : Nat.Prime 17551 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 3, 5, 5, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_13

private theorem prime_105411307 : Nat.Prime 105411307 := by
  apply prime_of_lucas_list (a := 7) (fuel := 27) (by decide +kernel)
    [2, 3, 7, 11, 13, 17551] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_17551

private theorem prime_1874634683689 : Nat.Prime 1874634683689 := by
  apply prime_of_lucas_list (a := 7) (fuel := 41) (by decide +kernel)
    [2, 2, 2, 3, 3, 13, 19, 105411307] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_19
  · exact prime_105411307

private theorem prime_13048104926408262818290171 : Nat.Prime 13048104926408262818290171 := by
  apply prime_of_lucas_list (a := 2) (fuel := 84) (by decide +kernel)
    [2, 3, 5, 13, 41, 157, 2772571, 1874634683689] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_41
  · exact prime_157
  · exact prime_2772571
  · exact prime_1874634683689

private theorem prime_40903 : Nat.Prime 40903 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 17, 401] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_401

private theorem prime_35491 : Nat.Prime 35491 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 3, 5, 7, 13, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_13

private theorem prime_780803 : Nat.Prime 780803 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 11, 35491] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_35491

private theorem prime_185385454489 : Nat.Prime 185385454489 := by
  apply prime_of_lucas_list (a := 17) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 13, 13, 1741, 2917] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_13
  · exact prime_1741
  · exact prime_2917

private theorem prime_14185452864094717367 : Nat.Prime 14185452864094717367 := by
  apply prime_of_lucas_list (a := 5) (fuel := 64) (by decide +kernel)
    [2, 7, 7, 780803, 185385454489] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_780803
  · exact prime_185385454489

private theorem prime_17406827355001986733872031 : Nat.Prime 17406827355001986733872031 := by
  apply prime_of_lucas_list (a := 3) (fuel := 84) (by decide +kernel)
    [2, 3, 5, 40903, 14185452864094717367] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_40903
  · exact prime_14185452864094717367

private theorem prime_8112089 : Nat.Prime 8112089 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 19, 83, 643] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_83
  · exact prime_643

private theorem prime_16224179 : Nat.Prime 16224179 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 8112089] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_8112089

private theorem prime_231666674358901 : Nat.Prime 231666674358901 := by
  apply prime_of_lucas_list (a := 2) (fuel := 48) (by decide +kernel)
    [2, 2, 3, 5, 5, 11, 4327, 16224179] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_11
  · exact prime_4327
  · exact prime_16224179

private theorem prime_954930031707389923 : Nat.Prime 954930031707389923 := by
  apply prime_of_lucas_list (a := 2) (fuel := 60) (by decide +kernel)
    [2, 3, 3, 229, 231666674358901] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_229
  · exact prime_231666674358901

private theorem prime_133846812964234601167373 : Nat.Prime 133846812964234601167373 := by
  apply prime_of_lucas_list (a := 2) (fuel := 77) (by decide +kernel)
    [2, 2, 67, 523, 954930031707389923] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_67
  · exact prime_523
  · exact prime_954930031707389923

private theorem prime_20077021944635190175105951 : Nat.Prime 20077021944635190175105951 := by
  apply prime_of_lucas_list (a := 3) (fuel := 85) (by decide +kernel)
    [2, 3, 5, 5, 133846812964234601167373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_133846812964234601167373

private theorem prime_685453 : Nat.Prime 685453 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 239, 239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_239
  · exact prime_239

private theorem prime_127695781183 : Nat.Prime 127695781183 := by
  apply prime_of_lucas_list (a := 3) (fuel := 37) (by decide +kernel)
    [2, 3, 61, 509, 685453] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_509
  · exact prime_685453

private theorem prime_8172529995713 : Nat.Prime 8172529995713 := by
  apply prime_of_lucas_list (a := 3) (fuel := 43) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 127695781183] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_127695781183

private theorem prime_16345059991427 : Nat.Prime 16345059991427 := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide +kernel)
    [2, 8172529995713] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_8172529995713

private theorem prime_39840329675030070762101143 : Nat.Prime 39840329675030070762101143 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 3, 41, 107, 3631, 8501, 16345059991427] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_41
  · exact prime_107
  · exact prime_3631
  · exact prime_8501
  · exact prime_16345059991427

private theorem prime_12251 : Nat.Prime 12251 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 5, 5, 5, 7, 7] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_7

private theorem prime_44587 : Nat.Prime 44587 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 2477] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_2477

private theorem prime_11079869501 : Nat.Prime 11079869501 := by
  apply prime_of_lucas_list (a := 10) (fuel := 34) (by decide +kernel)
    [2, 2, 5, 5, 5, 7, 71, 44587] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_71
  · exact prime_44587

private theorem prime_64987777932209393 : Nat.Prime 64987777932209393 := by
  apply prime_of_lucas_list (a := 3) (fuel := 56) (by decide +kernel)
    [2, 2, 2, 2, 13, 163, 173, 11079869501] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_163
  · exact prime_173
  · exact prime_11079869501

private theorem prime_7079501558143145757233557 : Nat.Prime 7079501558143145757233557 := by
  apply prime_of_lucas_list (a := 23) (fuel := 83) (by decide +kernel)
    [2, 2, 3, 3, 13, 19, 12251, 64987777932209393] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_19
  · exact prime_12251
  · exact prime_64987777932209393

private theorem prime_42477009348858874543401343 : Nat.Prime 42477009348858874543401343 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 7079501558143145757233557] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7079501558143145757233557

private theorem prime_11960762849944058983692697 : Nat.Prime 11960762849944058983692697 := by
  apply prime_of_lucas_list (a := 7) (fuel := 84) (by decide +kernel)
    [2, 2, 2, 3, 773, 6833, 94353219403755181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_773
  · exact prime_6833
  · exact prime_94353219403755181

private theorem prime_71764577099664353902156183 : Nat.Prime 71764577099664353902156183 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 11960762849944058983692697] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11960762849944058983692697

private theorem prime_84953774530779011018129053 : Nat.Prime 84953774530779011018129053 := by
  apply prime_of_lucas_list (a := 2) (fuel := 87) (by decide +kernel)
    [2, 2, 3, 3, 7, 31, 37, 199, 1476949494201244717] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_31
  · exact prime_37
  · exact prime_199
  · exact prime_1476949494201244717

private theorem prime_34631 : Nat.Prime 34631 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 5, 3463] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_3463

private theorem prime_1731551 : Nat.Prime 1731551 := by
  apply prime_of_lucas_list (a := 19) (fuel := 21) (by decide +kernel)
    [2, 5, 5, 34631] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_34631

private theorem prime_469420988779 : Nat.Prime 469420988779 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 3, 3, 7, 439, 1987, 4271] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_439
  · exact prime_1987
  · exact prime_4271

private theorem prime_57006484877321761 : Nat.Prime 57006484877321761 := by
  apply prime_of_lucas_list (a := 13) (fuel := 56) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 5, 11, 23, 469420988779] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_23
  · exact prime_469420988779

private theorem prime_101276086429102468268425087 : Nat.Prime 101276086429102468268425087 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 3, 3, 19, 1731551, 57006484877321761] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_1731551
  · exact prime_57006484877321761

private theorem prime_23993 : Nat.Prime 23993 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2999] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2999

private theorem prime_1412132009 : Nat.Prime 1412132009 := by
  apply prime_of_lucas_list (a := 6) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 7, 1051, 23993] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_1051
  · exact prime_23993

private theorem prime_628477 : Nat.Prime 628477 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 83, 631] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_631

private theorem prime_20154000437 : Nat.Prime 20154000437 := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide +kernel)
    [2, 2, 8017, 628477] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_8017
  · exact prime_628477

private theorem prime_403080008741 : Nat.Prime 403080008741 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 2, 5, 20154000437] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_20154000437

private theorem prime_102008999940140363930354167 : Nat.Prime 102008999940140363930354167 := by
  apply prime_of_lucas_list (a := 6) (fuel := 87) (by decide +kernel)
    [2, 3, 7, 17, 251, 1412132009, 403080008741] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_251
  · exact prime_1412132009
  · exact prime_403080008741

private theorem prime_12601 : Nat.Prime 12601 := by
  apply prime_of_lucas_list (a := 11) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 5, 7] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7

private theorem prime_2143993 : Nat.Prime 2143993 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 3, 157, 569] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_157
  · exact prime_569

private theorem prime_302373431 : Nat.Prime 302373431 := by
  apply prime_of_lucas_list (a := 34) (fuel := 29) (by decide +kernel)
    [2, 5, 29, 487, 2141] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_487
  · exact prime_2141

private theorem prime_96555698227507 : Nat.Prime 96555698227507 := by
  apply prime_of_lucas_list (a := 2) (fuel := 47) (by decide +kernel)
    [2, 3, 7, 7603, 302373431] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7603
  · exact prime_302373431

private theorem prime_109560895614479035528118143 : Nat.Prime 109560895614479035528118143 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 7, 12601, 2143993, 96555698227507] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_12601
  · exact prime_2143993
  · exact prime_96555698227507

private theorem prime_276443 : Nat.Prime 276443 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 67, 2063] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_2063

private theorem prime_552887 : Nat.Prime 552887 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 276443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_276443

private theorem prime_44621 : Nat.Prime 44621 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 5, 23, 97] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_97

private theorem prime_7316587 : Nat.Prime 7316587 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 3, 3, 311, 1307] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_311
  · exact prime_1307

private theorem prime_2468139119664121 : Nat.Prime 2468139119664121 := by
  apply prime_of_lucas_list (a := 13) (fuel := 52) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 5, 7, 44621, 7316587] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_44621
  · exact prime_7316587

private theorem prime_44426504153954179 : Nat.Prime 44426504153954179 := by
  apply prime_of_lucas_list (a := 3) (fuel := 56) (by decide +kernel)
    [2, 3, 3, 2468139119664121] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_2468139119664121

private theorem prime_113332928082399756856262623 : Nat.Prime 113332928082399756856262623 := by
  apply prime_of_lucas_list (a := 6) (fuel := 87) (by decide +kernel)
    [2, 3, 769, 552887, 44426504153954179] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_769
  · exact prime_552887
  · exact prime_44426504153954179

private theorem prime_22003 : Nat.Prime 22003 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 19, 193] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_193

private theorem prime_132019 : Nat.Prime 132019 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 22003] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_22003

private theorem prime_27763 : Nat.Prime 27763 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 7, 661] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_661

private theorem prime_444209 : Nat.Prime 444209 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 27763] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_27763

private theorem prime_10601 : Nat.Prime 10601 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 5, 5, 53] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_53

private theorem prime_192620171 : Nat.Prime 192620171 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 5, 23, 79, 10601] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_79
  · exact prime_10601

private theorem prime_6489542446750768541448419 : Nat.Prime 6489542446750768541448419 := by
  apply prime_of_lucas_list (a := 2) (fuel := 83) (by decide +kernel)
    [2, 17, 61, 277, 132019, 444209, 192620171] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_61
  · exact prime_277
  · exact prime_132019
  · exact prime_444209
  · exact prime_192620171

private theorem prime_116811764041513833746071543 : Nat.Prime 116811764041513833746071543 := by
  apply prime_of_lucas_list (a := 5) (fuel := 87) (by decide +kernel)
    [2, 3, 3, 6489542446750768541448419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_6489542446750768541448419

private theorem prime_106427 : Nat.Prime 106427 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 127, 419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_127
  · exact prime_419

private theorem prime_155170567 : Nat.Prime 155170567 := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide +kernel)
    [2, 3, 3, 3, 3, 3, 3, 106427] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_106427

private theorem prime_425167353581 : Nat.Prime 425167353581 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 2, 5, 137, 155170567] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_137
  · exact prime_155170567

private theorem prime_383813 : Nat.Prime 383813 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 11, 11, 13, 61] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_11
  · exact prime_13
  · exact prime_61

private theorem prime_5373383 : Nat.Prime 5373383 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 7, 383813] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_383813

private theorem prime_816754217 : Nat.Prime 816754217 := by
  apply prime_of_lucas_list (a := 3) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 19, 5373383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_5373383

private theorem prime_627267238657 : Nat.Prime 627267238657 := by
  apply prime_of_lucas_list (a := 7) (fuel := 40) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 816754217] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_3
  · exact prime_816754217

private theorem prime_116811775709361904994354047 : Nat.Prime 116811775709361904994354047 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 73, 425167353581, 627267238657] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_425167353581
  · exact prime_627267238657

private theorem prime_36017 : Nat.Prime 36017 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 2251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2251

private theorem prime_1296613 : Nat.Prime 1296613 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 2, 3, 3, 36017] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_36017

private theorem prime_7779679 : Nat.Prime 7779679 := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide +kernel)
    [2, 3, 1296613] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1296613

private theorem prime_213613 : Nat.Prime 213613 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 7, 2543] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_2543

private theorem prime_47422087 : Nat.Prime 47422087 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 3, 37, 213613] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_213613

private theorem prime_6828780529 : Nat.Prime 6828780529 := by
  apply prime_of_lucas_list (a := 17) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 47422087] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_47422087

private theorem prime_7840559967298757 : Nat.Prime 7840559967298757 := by
  apply prime_of_lucas_list (a := 2) (fuel := 53) (by decide +kernel)
    [2, 2, 41, 7001, 6828780529] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_41
  · exact prime_7001
  · exact prime_6828780529

private theorem prime_122604049848928001383596031 : Nat.Prime 122604049848928001383596031 := by
  apply prime_of_lucas_list (a := 6) (fuel := 87) (by decide +kernel)
    [2, 3, 5, 67, 7779679, 7840559967298757] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_67
  · exact prime_7779679
  · exact prime_7840559967298757

private theorem prime_12823 : Nat.Prime 12823 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 2137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2137

private theorem prime_11497 : Nat.Prime 11497 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 3, 479] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_479

private theorem prime_45989 : Nat.Prime 45989 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 11497] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11497

private theorem prime_12509009 : Nat.Prime 12509009 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 17, 45989] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_45989

private theorem prime_150108109 : Nat.Prime 150108109 := by
  apply prime_of_lucas_list (a := 10) (fuel := 28) (by decide +kernel)
    [2, 2, 3, 12509009] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_12509009

private theorem prime_57341297639 : Nat.Prime 57341297639 := by
  apply prime_of_lucas_list (a := 13) (fuel := 36) (by decide +kernel)
    [2, 191, 150108109] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_191
  · exact prime_150108109

private theorem prime_21570190615457909 : Nat.Prime 21570190615457909 := by
  apply prime_of_lucas_list (a := 2) (fuel := 55) (by decide +kernel)
    [2, 2, 157, 599, 57341297639] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_157
  · exact prime_599
  · exact prime_57341297639

private theorem prime_129696846060785234197074943 : Nat.Prime 129696846060785234197074943 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 31, 2521, 12823, 21570190615457909] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_2521
  · exact prime_12823
  · exact prime_21570190615457909

private theorem prime_1147711 : Nat.Prime 1147711 := by
  apply prime_of_lucas_list (a := 13) (fuel := 21) (by decide +kernel)
    [2, 3, 5, 67, 571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_67
  · exact prime_571

private theorem prime_75833 : Nat.Prime 75833 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 9479] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_9479

private theorem prime_1584445905373 : Nat.Prime 1584445905373 := by
  apply prime_of_lucas_list (a := 2) (fuel := 41) (by decide +kernel)
    [2, 2, 3, 11, 17, 9311, 75833] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_17
  · exact prime_9311
  · exact prime_75833

private theorem prime_2331299044950988642247 : Nat.Prime 2331299044950988642247 := by
  apply prime_of_lucas_list (a := 5) (fuel := 71) (by decide +kernel)
    [2, 641, 1147711, 1584445905373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_641
  · exact prime_1147711
  · exact prime_1584445905373

private theorem prime_131639131872202524673119103 : Nat.Prime 131639131872202524673119103 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 3, 3137, 2331299044950988642247] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3137
  · exact prime_2331299044950988642247

private theorem prime_289019 : Nat.Prime 289019 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 23, 61, 103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_61
  · exact prime_103

private theorem prime_5202343 : Nat.Prime 5202343 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 3, 3, 289019] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_289019

private theorem prime_123701 : Nat.Prime 123701 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 5, 5, 1237] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_1237

private theorem prime_161591 : Nat.Prime 161591 := by
  apply prime_of_lucas_list (a := 11) (fuel := 18) (by decide +kernel)
    [2, 5, 11, 13, 113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_13
  · exact prime_113

private theorem prime_2947743023 : Nat.Prime 2947743023 := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide +kernel)
    [2, 7, 1303, 161591] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1303
  · exact prime_161591

private theorem prime_41268402323 : Nat.Prime 41268402323 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 7, 2947743023] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2947743023

private theorem prime_30629655814544539 : Nat.Prime 30629655814544539 := by
  apply prime_of_lucas_list (a := 2) (fuel := 55) (by decide +kernel)
    [2, 3, 123701, 41268402323] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_123701
  · exact prime_41268402323

private theorem prime_146279605526630264041177087 : Nat.Prime 146279605526630264041177087 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 3, 3, 17, 5202343, 30629655814544539] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_5202343
  · exact prime_30629655814544539

private theorem prime_824339 : Nat.Prime 824339 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 349, 1181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_349
  · exact prime_1181

private theorem prime_20706809 : Nat.Prime 20706809 := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 19, 23, 5923] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_23
  · exact prime_5923

private theorem prime_62539 : Nat.Prime 62539 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 3, 7, 1489] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1489

private theorem prime_1751093 : Nat.Prime 1751093 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 7, 62539] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_62539

private theorem prime_21013117 : Nat.Prime 21013117 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 3, 1751093] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1751093

private theorem prime_210131171 : Nat.Prime 210131171 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 5, 21013117] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_21013117

private theorem prime_147310671169603590210715471 : Nat.Prime 147310671169603590210715471 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 5, 37, 37, 824339, 20706809, 210131171] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_37
  · exact prime_824339
  · exact prime_20706809
  · exact prime_210131171

private theorem prime_146681 : Nat.Prime 146681 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 5, 19, 193] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_193

private theorem prime_223003603090643 : Nat.Prime 223003603090643 := by
  apply prime_of_lucas_list (a := 2) (fuel := 48) (by decide +kernel)
    [2, 11, 73, 139, 173, 2239, 2579] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_73
  · exact prime_139
  · exact prime_173
  · exact prime_2239
  · exact prime_2579

private theorem prime_151832478456303625699238761 : Nat.Prime 151832478456303625699238761 := by
  apply prime_of_lucas_list (a := 13) (fuel := 87) (by decide +kernel)
    [2, 2, 2, 3, 5, 47, 823, 146681, 223003603090643] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_47
  · exact prime_823
  · exact prime_146681
  · exact prime_223003603090643

private theorem prime_830441 : Nat.Prime 830441 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 5, 13, 1597] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_1597

private theorem prime_6290443 : Nat.Prime 6290443 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 3, 3, 17, 61, 337] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_61
  · exact prime_337

private theorem prime_11903 : Nat.Prime 11903 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 11, 541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_541

private theorem prime_71419 : Nat.Prime 71419 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 11903] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11903

private theorem prime_35138149 : Nat.Prime 35138149 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 2, 3, 41, 71419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_71419

private theorem prime_10157420488783461679 : Nat.Prime 10157420488783461679 := by
  apply prime_of_lucas_list (a := 6) (fuel := 64) (by decide +kernel)
    [2, 3, 3, 3, 23, 37, 6290443, 35138149] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_23
  · exact prime_37
  · exact prime_6290443
  · exact prime_35138149

private theorem prime_151832491706264880603067903 : Nat.Prime 151832491706264880603067903 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 3, 830441, 10157420488783461679] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_830441
  · exact prime_10157420488783461679

private theorem prime_25305415616410570193395861 : Nat.Prime 25305415616410570193395861 := by
  apply prime_of_lucas_list (a := 2) (fuel := 85) (by decide +kernel)
    [2, 2, 3, 3, 5, 59, 2345807, 22036661, 46094689] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_59
  · exact prime_2345807
  · exact prime_22036661
  · exact prime_46094689

private theorem prime_151832493698463421160375167 : Nat.Prime 151832493698463421160375167 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 25305415616410570193395861] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_25305415616410570193395861

private theorem prime_10826791 : Nat.Prime 10826791 := by
  apply prime_of_lucas_list (a := 12) (fuel := 24) (by decide +kernel)
    [2, 3, 5, 13, 17, 23, 71] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_17
  · exact prime_23
  · exact prime_71

private theorem prime_76001 : Nat.Prime 76001 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 2, 5, 5, 5, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_19

private theorem prime_429565860109 : Nat.Prime 429565860109 := by
  apply prime_of_lucas_list (a := 6) (fuel := 39) (by decide +kernel)
    [2, 2, 3, 3, 7, 11, 2039, 76001] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_2039
  · exact prime_76001

private theorem prime_9450448922399 : Nat.Prime 9450448922399 := by
  apply prime_of_lucas_list (a := 7) (fuel := 44) (by decide +kernel)
    [2, 11, 429565860109] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_429565860109

private theorem prime_160616191606226419268826367 : Nat.Prime 160616191606226419268826367 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 61, 4289, 10826791, 9450448922399] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_4289
  · exact prime_10826791
  · exact prime_9450448922399

private theorem prime_1501441 : Nat.Prime 1501441 := by
  apply prime_of_lucas_list (a := 11) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_23

private theorem prime_551116393 : Nat.Prime 551116393 := by
  apply prime_of_lucas_list (a := 23) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 3, 4783, 4801] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_4783
  · exact prime_4801

private theorem prime_303114016151 : Nat.Prime 303114016151 := by
  apply prime_of_lucas_list (a := 7) (fuel := 39) (by decide +kernel)
    [2, 5, 5, 11, 551116393] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_11
  · exact prime_551116393

private theorem prime_191145280839984908221 : Nat.Prime 191145280839984908221 := by
  apply prime_of_lucas_list (a := 2) (fuel := 68) (by decide +kernel)
    [2, 2, 3, 5, 7, 1501441, 303114016151] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_1501441
  · exact prime_303114016151

private theorem prime_164847895392581464517771263 : Nat.Prime 164847895392581464517771263 := by
  apply prime_of_lucas_list (a := 5) (fuel := 88) (by decide +kernel)
    [2, 3, 11, 73, 179, 191145280839984908221] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_73
  · exact prime_179
  · exact prime_191145280839984908221

private theorem prime_2136649 : Nat.Prime 2136649 := by
  apply prime_of_lucas_list (a := 13) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 3, 127, 701] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_127
  · exact prime_701

private theorem prime_457242887 : Nat.Prime 457242887 := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide +kernel)
    [2, 107, 2136649] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_107
  · exact prime_2136649

private theorem prime_548686153 : Nat.Prime 548686153 := by
  apply prime_of_lucas_list (a := 10) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 3, 3, 7, 17, 17, 3767] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_17
  · exact prime_3767

private theorem prime_61569170600437 : Nat.Prime 61569170600437 := by
  apply prime_of_lucas_list (a := 2) (fuel := 46) (by decide +kernel)
    [2, 2, 3, 3, 3, 1039, 548686153] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_1039
  · exact prime_548686153

private theorem prime_166040881231051011640868863 : Nat.Prime 166040881231051011640868863 := by
  apply prime_of_lucas_list (a := 5) (fuel := 88) (by decide +kernel)
    [2, 3, 983, 457242887, 61569170600437] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_983
  · exact prime_457242887
  · exact prime_61569170600437

private theorem prime_18443 : Nat.Prime 18443 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 9221] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_9221

private theorem prime_36887 : Nat.Prime 36887 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 18443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_18443

private theorem prime_319051853 : Nat.Prime 319051853 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 2, 7, 17, 29, 29, 797] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_29
  · exact prime_29
  · exact prime_797

private theorem prime_223897177495499881 : Nat.Prime 223897177495499881 := by
  apply prime_of_lucas_list (a := 11) (fuel := 58) (by decide +kernel)
    [2, 2, 2, 3, 5, 17, 419, 821, 319051853] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_419
  · exact prime_821
  · exact prime_319051853

private theorem prime_445980340058931221964139 : Nat.Prime 445980340058931221964139 := by
  apply prime_of_lucas_list (a := 2) (fuel := 79) (by decide +kernel)
    [2, 3, 3, 3, 36887, 223897177495499881] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_36887
  · exact prime_223897177495499881

private theorem prime_168580568542276001902444543 : Nat.Prime 168580568542276001902444543 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 3, 3, 7, 445980340058931221964139] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_445980340058931221964139

private theorem prime_15361 : Nat.Prime 15361 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5

private theorem prime_153611 : Nat.Prime 153611 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 5, 15361] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_15361

private theorem prime_921667 : Nat.Prime 921667 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 3, 153611] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_153611

private theorem prime_40961 : Nat.Prime 40961 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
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

private theorem prime_2539583 : Nat.Prime 2539583 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 31, 40961] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_40961

private theorem prime_1706599777 : Nat.Prime 1706599777 := by
  apply prime_of_lucas_list (a := 10) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 7, 2539583] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_2539583

private theorem prime_4177756254097 : Nat.Prime 4177756254097 := by
  apply prime_of_lucas_list (a := 5) (fuel := 42) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 17, 1706599777] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_1706599777

private theorem prime_377572336201852130044543 : Nat.Prime 377572336201852130044543 := by
  apply prime_of_lucas_list (a := 3) (fuel := 79) (by decide +kernel)
    [2, 3, 59, 277, 921667, 4177756254097] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_59
  · exact prime_277
  · exact prime_921667
  · exact prime_4177756254097

private theorem prime_169907551290833458520044351 : Nat.Prime 169907551290833458520044351 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 3, 5, 5, 377572336201852130044543] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_377572336201852130044543

private theorem prime_201121 : Nat.Prime 201121 := by
  apply prime_of_lucas_list (a := 11) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 5, 419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_419

private theorem prime_2011211 : Nat.Prime 2011211 := by
  apply prime_of_lucas_list (a := 10) (fuel := 21) (by decide +kernel)
    [2, 5, 201121] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_201121

private theorem prime_3028055147069 : Nat.Prime 3028055147069 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 2, 7, 17, 3163, 2011211] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_3163
  · exact prime_2011211

private theorem prime_84664421912049241 : Nat.Prime 84664421912049241 := by
  apply prime_of_lucas_list (a := 14) (fuel := 57) (by decide +kernel)
    [2, 2, 2, 3, 5, 233, 3028055147069] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_233
  · exact prime_3028055147069

private theorem prime_21629050537027395499789 : Nat.Prime 21629050537027395499789 := by
  apply prime_of_lucas_list (a := 2) (fuel := 75) (by decide +kernel)
    [2, 2, 3, 61, 349, 84664421912049241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_349
  · exact prime_84664421912049241

private theorem prime_179737409962697656603246591 : Nat.Prime 179737409962697656603246591 := by
  apply prime_of_lucas_list (a := 6) (fuel := 88) (by decide +kernel)
    [2, 3, 5, 277, 21629050537027395499789] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_277
  · exact prime_21629050537027395499789

private theorem prime_38933 : Nat.Prime 38933 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 9733] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_9733

private theorem prime_77867 : Nat.Prime 77867 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 38933] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_38933

private theorem prime_2176694119 : Nat.Prime 2176694119 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 3, 3, 1553, 77867] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1553
  · exact prime_77867

private theorem prime_1621284494207723 : Nat.Prime 1621284494207723 := by
  apply prime_of_lucas_list (a := 2) (fuel := 51) (by decide +kernel)
    [2, 17, 19, 1153, 2176694119] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_19
  · exact prime_1153
  · exact prime_2176694119

private theorem prime_139349402277153791851 : Nat.Prime 139349402277153791851 := by
  apply prime_of_lucas_list (a := 7) (fuel := 67) (by decide +kernel)
    [2, 3, 3, 5, 5, 191, 1621284494207723] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_191
  · exact prime_1621284494207723

private theorem prime_3901783263760306171829 : Nat.Prime 3901783263760306171829 := by
  apply prime_of_lucas_list (a := 2) (fuel := 72) (by decide +kernel)
    [2, 2, 7, 139349402277153791851] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_139349402277153791851

private theorem prime_186559864973435279299831807 : Nat.Prime 186559864973435279299831807 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 13, 613, 3901783263760306171829] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_613
  · exact prime_3901783263760306171829

private theorem prime_54779 : Nat.Prime 54779 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 61, 449] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_449

private theorem prime_94329439 : Nat.Prime 94329439 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 3, 7, 41, 54779] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_41
  · exact prime_54779

private theorem prime_15256119942001 : Nat.Prime 15256119942001 := by
  apply prime_of_lucas_list (a := 19) (fuel := 44) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 37, 83, 89, 443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_37
  · exact prime_83
  · exact prime_89
  · exact prime_443

private theorem prime_174346938697187429 : Nat.Prime 174346938697187429 := by
  apply prime_of_lucas_list (a := 2) (fuel := 58) (by decide +kernel)
    [2, 2, 2857, 15256119942001] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2857
  · exact prime_15256119942001

private theorem prime_348693877394374859 : Nat.Prime 348693877394374859 := by
  apply prime_of_lucas_list (a := 2) (fuel := 59) (by decide +kernel)
    [2, 174346938697187429] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_174346938697187429

private theorem prime_197352587024076973231044607 : Nat.Prime 197352587024076973231044607 := by
  apply prime_of_lucas_list (a := 5) (fuel := 88) (by decide +kernel)
    [2, 3, 94329439, 348693877394374859] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_94329439
  · exact prime_348693877394374859

private theorem prime_273283 : Nat.Prime 273283 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 3, 37, 1231] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_1231

private theorem prime_1334167607 : Nat.Prime 1334167607 := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide +kernel)
    [2, 2441, 273283] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2441
  · exact prime_273283

private theorem prime_13212907 : Nat.Prime 13212907 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 3, 7, 41, 7673] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_41
  · exact prime_7673

private theorem prime_55547061029 : Nat.Prime 55547061029 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 2, 1051, 13212907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_1051
  · exact prime_13212907

private theorem prime_111094122059 : Nat.Prime 111094122059 := by
  apply prime_of_lucas_list (a := 2) (fuel := 37) (by decide +kernel)
    [2, 55547061029] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_55547061029

private theorem prime_1196483694575431 : Nat.Prime 1196483694575431 := by
  apply prime_of_lucas_list (a := 6) (fuel := 51) (by decide +kernel)
    [2, 3, 5, 359, 111094122059] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_359
  · exact prime_111094122059

private theorem prime_201135033238383928941215743 : Nat.Prime 201135033238383928941215743 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 3, 7, 1334167607, 1196483694575431] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_1334167607
  · exact prime_1196483694575431

private theorem prime_95707 : Nat.Prime 95707 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 3, 13, 409] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_409

private theorem prime_166909 : Nat.Prime 166909 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 7, 1987] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1987

private theorem prime_2323823 : Nat.Prime 2323823 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 31, 37, 1013] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_37
  · exact prime_1013

private theorem prime_62129 : Nat.Prime 62129 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 11, 353] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_353

private theorem prime_4846063 : Nat.Prime 4846063 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 3, 13, 62129] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_62129

private theorem prime_22522785317699 : Nat.Prime 22522785317699 := by
  apply prime_of_lucas_list (a := 2) (fuel := 45) (by decide +kernel)
    [2, 2323823, 4846063] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2323823
  · exact prime_4846063

private theorem prime_226665856164799513712525311 : Nat.Prime 226665856164799513712525311 := by
  apply prime_of_lucas_list (a := 7) (fuel := 88) (by decide +kernel)
    [2, 3, 3, 5, 7, 95707, 166909, 22522785317699] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_95707
  · exact prime_166909
  · exact prime_22522785317699

private theorem prime_5646679 : Nat.Prime 5646679 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 3, 503, 1871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_503
  · exact prime_1871

private theorem prime_90977 : Nat.Prime 90977 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 2, 2843] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2843

private theorem prime_19832987 : Nat.Prime 19832987 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 109, 90977] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_109
  · exact prime_90977

private theorem prime_271359779923657590396104191 : Nat.Prime 271359779923657590396104191 := by
  apply prime_of_lucas_list (a := 12) (fuel := 88) (by decide +kernel)
    [2, 3, 5, 29, 29, 167, 541, 1063, 5646679, 19832987] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_29
  · exact prime_167
  · exact prime_541
  · exact prime_1063
  · exact prime_5646679
  · exact prime_19832987

private theorem prime_3395701 : Nat.Prime 3395701 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 3, 5, 5, 7, 7, 7, 11] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_11

private theorem prime_900743 : Nat.Prime 900743 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 97, 4643] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_97
  · exact prime_4643

private theorem prime_28351 : Nat.Prime 28351 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 3, 3, 5, 5, 7] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7

private theorem prime_667439243 : Nat.Prime 667439243 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 79, 149, 28351] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_79
  · exact prime_149
  · exact prime_28351

private theorem prime_1334878487 : Nat.Prime 1334878487 := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide +kernel)
    [2, 667439243] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_667439243

private theorem prime_271359779933547538836093943 : Nat.Prime 271359779933547538836093943 := by
  apply prime_of_lucas_list (a := 5) (fuel := 88) (by decide +kernel)
    [2, 3, 11, 19, 53, 900743, 3395701, 1334878487] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_19
  · exact prime_53
  · exact prime_900743
  · exact prime_3395701
  · exact prime_1334878487

private theorem prime_316891163647 : Nat.Prime 316891163647 := by
  apply prime_of_lucas_list (a := 5) (fuel := 39) (by decide +kernel)
    [2, 3, 3, 71, 283, 397, 2207] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_71
  · exact prime_283
  · exact prime_397
  · exact prime_2207

private theorem prime_10463 : Nat.Prime 10463 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 5231] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5231

private theorem prime_185529917 : Nat.Prime 185529917 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 11, 13, 31, 10463] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_13
  · exact prime_31
  · exact prime_10463

private theorem prime_1841198896309 : Nat.Prime 1841198896309 := by
  apply prime_of_lucas_list (a := 2) (fuel := 41) (by decide +kernel)
    [2, 2, 3, 827, 185529917] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_827
  · exact prime_185529917

private theorem prime_276559879198785342954209503 : Nat.Prime 276559879198785342954209503 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 79, 316891163647, 1841198896309] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
  · exact prime_316891163647
  · exact prime_1841198896309

private theorem prime_41983 : Nat.Prime 41983 := by
  apply prime_of_lucas_list (a := 6) (fuel := 16) (by decide +kernel)
    [2, 3, 6997] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_6997

private theorem prime_671729 : Nat.Prime 671729 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 2, 41983] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_41983

private theorem prime_10141 : Nat.Prime 10141 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 5, 13, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_13

private theorem prime_162257 : Nat.Prime 162257 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 10141] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_10141

private theorem prime_45302261165107 : Nat.Prime 45302261165107 := by
  apply prime_of_lucas_list (a := 2) (fuel := 46) (by decide +kernel)
    [2, 3, 11, 67, 103, 613, 162257] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_67
  · exact prime_103
  · exact prime_613
  · exact prime_162257

private theorem prime_276560670702761272054464511 : Nat.Prime 276560670702761272054464511 := by
  apply prime_of_lucas_list (a := 12) (fuel := 88) (by decide +kernel)
    [2, 3, 5, 7, 13, 3329, 671729, 45302261165107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_3329
  · exact prime_671729
  · exact prime_45302261165107

private theorem prime_422761 : Nat.Prime 422761 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 3, 5, 13, 271] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_271

private theorem prime_23321 : Nat.Prime 23321 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 5, 11, 53] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_53

private theorem prime_46643 : Nat.Prime 46643 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 23321] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_23321

private theorem prime_107682641809 : Nat.Prime 107682641809 := by
  apply prime_of_lucas_list (a := 13) (fuel := 37) (by decide +kernel)
    [2, 2, 2, 2, 3, 7, 6871, 46643] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_6871
  · exact prime_46643

private theorem prime_438123181316632181977 : Nat.Prime 438123181316632181977 := by
  apply prime_of_lucas_list (a := 5) (fuel := 69) (by decide +kernel)
    [2, 2, 2, 3, 401, 422761, 107682641809] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_401
  · exact prime_422761
  · exact prime_107682641809

private theorem prime_73604694461194206572137 : Nat.Prime 73604694461194206572137 := by
  apply prime_of_lucas_list (a := 5) (fuel := 76) (by decide +kernel)
    [2, 2, 2, 3, 7, 438123181316632181977] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_438123181316632181977

private theorem prime_287058308398657405631334301 : Nat.Prime 287058308398657405631334301 := by
  apply prime_of_lucas_list (a := 6) (fuel := 88) (by decide +kernel)
    [2, 2, 3, 5, 5, 13, 73604694461194206572137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_13
  · exact prime_73604694461194206572137

private theorem prime_41423531 : Nat.Prime 41423531 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 5, 41, 71, 1423] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_41
  · exact prime_71
  · exact prime_1423

private theorem prime_16606373059 : Nat.Prime 16606373059 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 3, 3, 3, 11, 17, 761, 2161] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_17
  · exact prime_761
  · exact prime_2161

private theorem prime_303664987367161326782788351 : Nat.Prime 303664987367161326782788351 := by
  apply prime_of_lucas_list (a := 3) (fuel := 88) (by decide +kernel)
    [2, 3, 5, 5, 487, 6043, 41423531, 16606373059] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_487
  · exact prime_6043
  · exact prime_41423531
  · exact prime_16606373059

private theorem prime_4630181 : Nat.Prime 4630181 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 5, 37, 6257] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_37
  · exact prime_6257

private theorem prime_305591947 : Nat.Prime 305591947 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 3, 11, 4630181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_4630181

private theorem prime_1833551683 : Nat.Prime 1833551683 := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide +kernel)
    [2, 3, 305591947] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_305591947

private theorem prime_682081226077 : Nat.Prime 682081226077 := by
  apply prime_of_lucas_list (a := 2) (fuel := 40) (by decide +kernel)
    [2, 2, 3, 31, 1833551683] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_1833551683

private theorem prime_2110359313482239 : Nat.Prime 2110359313482239 := by
  apply prime_of_lucas_list (a := 7) (fuel := 51) (by decide +kernel)
    [2, 7, 13, 17, 682081226077] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_682081226077

private theorem prime_1882448949063411116957 : Nat.Prime 1882448949063411116957 := by
  apply prime_of_lucas_list (a := 2) (fuel := 71) (by decide +kernel)
    [2, 2, 269, 829, 2110359313482239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_269
  · exact prime_829
  · exact prime_2110359313482239

private theorem prime_321232383361874853464244223 : Nat.Prime 321232383361874853464244223 := by
  apply prime_of_lucas_list (a := 5) (fuel := 89) (by decide +kernel)
    [2, 3, 7, 17, 239, 1882448949063411116957] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_239
  · exact prime_1882448949063411116957

private theorem prime_4389223 : Nat.Prime 4389223 := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide +kernel)
    [2, 3, 211, 3467] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_211
  · exact prime_3467

private theorem prime_52670677 : Nat.Prime 52670677 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 2, 3, 4389223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_4389223

private theorem prime_15791 : Nat.Prime 15791 := by
  apply prime_of_lucas_list (a := 29) (fuel := 14) (by decide +kernel)
    [2, 5, 1579] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1579

private theorem prime_109583 : Nat.Prime 109583 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 11, 17, 293] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_17
  · exact prime_293

private theorem prime_2388839 : Nat.Prime 2388839 := by
  apply prime_of_lucas_list (a := 13) (fuel := 22) (by decide +kernel)
    [2, 181, 6599] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_181
  · exact prime_6599

private theorem prime_74406727657212607 : Nat.Prime 74406727657212607 := by
  apply prime_of_lucas_list (a := 17) (fuel := 57) (by decide +kernel)
    [2, 3, 3, 15791, 109583, 2388839] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_15791
  · exact prime_109583
  · exact prime_2388839

private theorem prime_352714744715401074926244511 : Nat.Prime 352714744715401074926244511 := by
  apply prime_of_lucas_list (a := 6) (fuel := 89) (by decide +kernel)
    [2, 3, 3, 5, 52670677, 74406727657212607] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_52670677
  · exact prime_74406727657212607

private theorem prime_19157 : Nat.Prime 19157 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 4789] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_4789

private theorem prime_459829 : Nat.Prime 459829 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 3, 3, 53, 241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_53
  · exact prime_241

private theorem prime_504323 : Nat.Prime 504323 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 7, 13, 17, 163] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_163

private theorem prime_3707782697 : Nat.Prime 3707782697 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 919, 504323] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_919
  · exact prime_504323

private theorem prime_9196478776746917323 : Nat.Prime 9196478776746917323 := by
  apply prime_of_lucas_list (a := 2) (fuel := 63) (by decide +kernel)
    [2, 3, 29, 31, 459829, 3707782697] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_31
  · exact prime_459829
  · exact prime_3707782697

private theorem prime_417539357104953447521405071 : Nat.Prime 417539357104953447521405071 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 5, 79, 19157, 9196478776746917323] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_79
  · exact prime_19157
  · exact prime_9196478776746917323

private theorem prime_37313 : Nat.Prime 37313 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 11, 53] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_53

private theorem prime_3805927 : Nat.Prime 3805927 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 3, 17, 37313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_37313

private theorem prime_823141661 : Nat.Prime 823141661 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 2, 5, 11, 433, 8641] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_433
  · exact prime_8641

private theorem prime_95569717611389331983 : Nat.Prime 95569717611389331983 := by
  apply prime_of_lucas_list (a := 5) (fuel := 67) (by decide +kernel)
    [2, 7, 2179, 3805927, 823141661] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2179
  · exact prime_3805927
  · exact prime_823141661

private theorem prime_456612423385390282012385503 : Nat.Prime 456612423385390282012385503 := by
  apply prime_of_lucas_list (a := 5) (fuel := 89) (by decide +kernel)
    [2, 3, 3, 7, 7, 5417, 95569717611389331983] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_5417
  · exact prime_95569717611389331983

private theorem prime_665501 : Nat.Prime 665501 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 2, 5, 5, 5, 11, 11, 11] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_11
  · exact prime_11
  · exact prime_11

private theorem prime_128519 : Nat.Prime 128519 := by
  apply prime_of_lucas_list (a := 23) (fuel := 17) (by decide +kernel)
    [2, 13, 4943] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_4943

private theorem prime_169858586044321 : Nat.Prime 169858586044321 := by
  apply prime_of_lucas_list (a := 7) (fuel := 48) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 5, 19, 313, 463, 128519] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_313
  · exact prime_463
  · exact prime_128519

private theorem prime_490416199395712005534728191 : Nat.Prime 490416199395712005534728191 := by
  apply prime_of_lucas_list (a := 6) (fuel := 89) (by decide +kernel)
    [2, 3, 5, 7, 73, 283, 665501, 169858586044321] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_73
  · exact prime_283
  · exact prime_665501
  · exact prime_169858586044321

private theorem prime_101107 : Nat.Prime 101107 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 3, 41, 137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_41
  · exact prime_137

private theorem prime_1011071 : Nat.Prime 1011071 := by
  apply prime_of_lucas_list (a := 19) (fuel := 20) (by decide +kernel)
    [2, 5, 101107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_101107

private theorem prime_7006722031 : Nat.Prime 7006722031 := by
  apply prime_of_lucas_list (a := 11) (fuel := 33) (by decide +kernel)
    [2, 3, 3, 5, 7, 11, 1011071] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_1011071

private theorem prime_13009 : Nat.Prime 13009 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 3, 271] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_271

private theorem prime_312217 : Nat.Prime 312217 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 3, 13009] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13009

private theorem prime_8742077 : Nat.Prime 8742077 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 2, 7, 312217] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_312217

private theorem prime_1258859089 : Nat.Prime 1258859089 := by
  apply prime_of_lucas_list (a := 7) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 8742077] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_8742077

private theorem prime_634464980857 : Nat.Prime 634464980857 := by
  apply prime_of_lucas_list (a := 5) (fuel := 40) (by decide +kernel)
    [2, 2, 2, 3, 3, 7, 1258859089] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_1258859089

private theorem prime_2537859923429 : Nat.Prime 2537859923429 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 2, 634464980857] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_634464980857

private theorem prime_569631119873883101867954167 : Nat.Prime 569631119873883101867954167 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 19, 281, 7006722031, 2537859923429] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_281
  · exact prime_7006722031
  · exact prime_2537859923429

private theorem prime_162749 : Nat.Prime 162749 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 23, 29, 61] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_29
  · exact prime_61

private theorem prime_2228684807 : Nat.Prime 2228684807 := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide +kernel)
    [2, 41, 167, 162749] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_167
  · exact prime_162749

private theorem prime_38153 : Nat.Prime 38153 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 19, 251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_251

private theorem prime_991979 : Nat.Prime 991979 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 13, 38153] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_38153

private theorem prime_595187401 : Nat.Prime 595187401 := by
  apply prime_of_lucas_list (a := 29) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 3, 5, 5, 991979] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_991979

private theorem prime_10713373219 : Nat.Prime 10713373219 := by
  apply prime_of_lucas_list (a := 14) (fuel := 34) (by decide +kernel)
    [2, 3, 3, 595187401] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_595187401

private theorem prime_1050576213495863284253 : Nat.Prime 1050576213495863284253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 70) (by decide +kernel)
    [2, 2, 11, 2228684807, 10713373219] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_2228684807
  · exact prime_10713373219

private theorem prime_585118422106521056164708351 : Nat.Prime 585118422106521056164708351 := by
  apply prime_of_lucas_list (a := 12) (fuel := 89) (by decide +kernel)
    [2, 3, 5, 5, 47, 79, 1050576213495863284253] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_47
  · exact prime_79
  · exact prime_1050576213495863284253

private theorem prime_291619 : Nat.Prime 291619 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 3, 3, 17, 953] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_953

private theorem prime_53995649 : Nat.Prime 53995649 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 7, 7, 8609] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_7
  · exact prime_7
  · exact prime_8609

private theorem prime_1295895577 : Nat.Prime 1295895577 := by
  apply prime_of_lucas_list (a := 10) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 3, 53995649] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_53995649

private theorem prime_94882816014707831063 : Nat.Prime 94882816014707831063 := by
  apply prime_of_lucas_list (a := 5) (fuel := 67) (by decide +kernel)
    [2, 47, 2671, 291619, 1295895577] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_2671
  · exact prime_291619
  · exact prime_1295895577

private theorem prime_607329913825214502796955047 : Nat.Prime 607329913825214502796955047 := by
  apply prime_of_lucas_list (a := 5) (fuel := 89) (by decide +kernel)
    [2, 3, 7, 257, 593, 94882816014707831063] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_257
  · exact prime_593
  · exact prime_94882816014707831063

private theorem prime_51193 : Nat.Prime 51193 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 3, 79] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_79

private theorem prime_91737857 : Nat.Prime 91737857 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 7, 51193] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_7
  · exact prime_51193

private theorem prime_447227329 : Nat.Prime 447227329 := by
  apply prime_of_lucas_list (a := 7) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 29, 31, 2591] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_29
  · exact prime_31
  · exact prime_2591

private theorem prime_1596601564531 : Nat.Prime 1596601564531 := by
  apply prime_of_lucas_list (a := 7) (fuel := 41) (by decide +kernel)
    [2, 3, 5, 7, 17, 447227329] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_17
  · exact prime_447227329

private theorem prime_18389656820268059 : Nat.Prime 18389656820268059 := by
  apply prime_of_lucas_list (a := 2) (fuel := 55) (by decide +kernel)
    [2, 13, 443, 1596601564531] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_443
  · exact prime_1596601564531

private theorem prime_1103379409216083541 : Nat.Prime 1103379409216083541 := by
  apply prime_of_lucas_list (a := 2) (fuel := 60) (by decide +kernel)
    [2, 2, 3, 5, 18389656820268059] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_18389656820268059

private theorem prime_607329974756457323905869823 : Nat.Prime 607329974756457323905869823 := by
  apply prime_of_lucas_list (a := 3) (fuel := 89) (by decide +kernel)
    [2, 3, 91737857, 1103379409216083541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_91737857
  · exact prime_1103379409216083541

private theorem prime_11821 : Nat.Prime 11821 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 5, 197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_197

private theorem prime_141853 : Nat.Prime 141853 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 11821] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11821

private theorem prime_3404473 : Nat.Prime 3404473 := by
  apply prime_of_lucas_list (a := 10) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 3, 141853] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_141853

private theorem prime_20426839 : Nat.Prime 20426839 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 3, 3404473] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3404473

private theorem prime_3766117 : Nat.Prime 3766117 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 157, 1999] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_157
  · exact prime_1999

private theorem prime_407527 : Nat.Prime 407527 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 3, 7, 31, 313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_31
  · exact prime_313

private theorem prime_46396133897 : Nat.Prime 46396133897 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 7, 19, 107, 407527] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_107
  · exact prime_407527

private theorem prime_349466537207535899 : Nat.Prime 349466537207535899 := by
  apply prime_of_lucas_list (a := 2) (fuel := 59) (by decide +kernel)
    [2, 3766117, 46396133897] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3766117
  · exact prime_46396133897

private theorem prime_642464702228326085603393491 : Nat.Prime 642464702228326085603393491 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 5, 20426839, 349466537207535899] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_20426839
  · exact prime_349466537207535899

private theorem prime_33113 : Nat.Prime 33113 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 4139] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_4139

private theorem prime_4047117019523 : Nat.Prime 4047117019523 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 43, 223, 6373, 33113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_223
  · exact prime_6373
  · exact prime_33113

private theorem prime_317257 : Nat.Prime 317257 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 3, 13219] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13219

private theorem prime_12690281 : Nat.Prime 12690281 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 5, 317257] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_317257

private theorem prime_380708431 : Nat.Prime 380708431 := by
  apply prime_of_lucas_list (a := 6) (fuel := 29) (by decide +kernel)
    [2, 3, 5, 12690281] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_12690281

private theorem prime_51776346617 : Nat.Prime 51776346617 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 17, 380708431] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_380708431

private theorem prime_642464766424905677075316607 : Nat.Prime 642464766424905677075316607 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 7, 73, 51776346617, 4047117019523] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_73
  · exact prime_51776346617
  · exact prime_4047117019523

private theorem prime_23279 : Nat.Prime 23279 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 103, 113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_103
  · exact prime_113

private theorem prime_21221 : Nat.Prime 21221 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 5, 1061] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_1061

private theorem prime_169769 : Nat.Prime 169769 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 21221] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_21221

private theorem prime_7469837 : Nat.Prime 7469837 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 2, 11, 169769] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_169769

private theorem prime_299439157770607 : Nat.Prime 299439157770607 := by
  apply prime_of_lucas_list (a := 6) (fuel := 49) (by decide +kernel)
    [2, 3, 7, 41, 23279, 7469837] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_41
  · exact prime_23279
  · exact prime_7469837

private theorem prime_679630196246232088133500927 : Nat.Prime 679630196246232088133500927 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 13, 29, 29, 71, 239, 2039, 299439157770607] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_29
  · exact prime_29
  · exact prime_71
  · exact prime_239
  · exact prime_2039
  · exact prime_299439157770607

private theorem prime_1848929 : Nat.Prime 1848929 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 2, 19, 3041] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_3041

private theorem prime_25903495291 : Nat.Prime 25903495291 := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide +kernel)
    [2, 3, 5, 467, 1848929] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_467
  · exact prime_1848929

private theorem prime_144541503723781 : Nat.Prime 144541503723781 := by
  apply prime_of_lucas_list (a := 10) (fuel := 48) (by decide +kernel)
    [2, 2, 3, 3, 5, 31, 25903495291] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_31
  · exact prime_25903495291

private theorem prime_679632140689384532592293887 : Nat.Prime 679632140689384532592293887 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 43, 43, 83, 389, 13127, 144541503723781] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_43
  · exact prime_83
  · exact prime_389
  · exact prime_13127
  · exact prime_144541503723781

private theorem prime_22814749 : Nat.Prime 22814749 := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide +kernel)
    [2, 2, 3, 3, 11, 17, 3389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_17
  · exact prime_3389

private theorem prime_91258997 : Nat.Prime 91258997 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 22814749] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_22814749

private theorem prime_547553983 : Nat.Prime 547553983 := by
  apply prime_of_lucas_list (a := 7) (fuel := 30) (by decide +kernel)
    [2, 3, 91258997] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_91258997

private theorem prime_2148601829293 : Nat.Prime 2148601829293 := by
  apply prime_of_lucas_list (a := 2) (fuel := 41) (by decide +kernel)
    [2, 2, 3, 3, 109, 547553983] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_109
  · exact prime_547553983

private theorem prime_28669 : Nat.Prime 28669 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 2389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_2389

private theorem prime_54720041642377 : Nat.Prime 54720041642377 := by
  apply prime_of_lucas_list (a := 5) (fuel := 46) (by decide +kernel)
    [2, 2, 2, 3, 11, 19, 109, 3491, 28669] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_19
  · exact prime_109
  · exact prime_3491
  · exact prime_28669

private theorem prime_705429489430802149852496767 : Nat.Prime 705429489430802149852496767 := by
  apply prime_of_lucas_list (a := 5) (fuel := 90) (by decide +kernel)
    [2, 3, 2148601829293, 54720041642377] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2148601829293
  · exact prime_54720041642377

private theorem prime_45377 : Nat.Prime 45377 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 709] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_709

private theorem prime_23669 : Nat.Prime 23669 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 61, 97] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_61
  · exact prime_97

private theorem prime_189353 : Nat.Prime 189353 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 23669] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_23669

private theorem prime_2529783059 : Nat.Prime 2529783059 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 11, 11, 2879, 3631] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_11
  · exact prime_2879
  · exact prime_3631

private theorem prime_1092866281489 : Nat.Prime 1092866281489 := by
  apply prime_of_lucas_list (a := 19) (fuel := 40) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3, 2529783059] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_2529783059

private theorem prime_746239459893741117199327231 : Nat.Prime 746239459893741117199327231 := by
  apply prime_of_lucas_list (a := 7) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 5, 883, 45377, 189353, 1092866281489] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_883
  · exact prime_45377
  · exact prime_189353
  · exact prime_1092866281489

private theorem prime_47417 : Nat.Prime 47417 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 5927] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5927

private theorem prime_992911981 : Nat.Prime 992911981 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 2, 3, 5, 349, 47417] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_349
  · exact prime_47417

private theorem prime_2469289 : Nat.Prime 2469289 := by
  apply prime_of_lucas_list (a := 17) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 3, 137, 751] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_137
  · exact prime_751

private theorem prime_3654647 : Nat.Prime 3654647 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 103, 113, 157] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_103
  · exact prime_113
  · exact prime_157

private theorem prime_18048759271967 : Nat.Prime 18048759271967 := by
  apply prime_of_lucas_list (a := 5) (fuel := 45) (by decide +kernel)
    [2, 2469289, 3654647] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2469289
  · exact prime_3654647

private theorem prime_765900403620087416279964727 : Nat.Prime 765900403620087416279964727 := by
  apply prime_of_lucas_list (a := 21) (fuel := 90) (by decide +kernel)
    [2, 3, 17, 419, 992911981, 18048759271967] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_419
  · exact prime_992911981
  · exact prime_18048759271967

private theorem prime_16139 : Nat.Prime 16139 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 8069] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_8069

private theorem prime_1255333 : Nat.Prime 1255333 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 2, 3, 13, 13, 619] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_13
  · exact prime_619

private theorem prime_730603807 : Nat.Prime 730603807 := by
  apply prime_of_lucas_list (a := 3) (fuel := 30) (by decide +kernel)
    [2, 3, 97, 1255333] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_97
  · exact prime_1255333

private theorem prime_2659397857481 : Nat.Prime 2659397857481 := by
  apply prime_of_lucas_list (a := 6) (fuel := 42) (by decide +kernel)
    [2, 2, 2, 5, 7, 13, 730603807] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_730603807

private theorem prime_2015823575970599 : Nat.Prime 2015823575970599 := by
  apply prime_of_lucas_list (a := 13) (fuel := 51) (by decide +kernel)
    [2, 379, 2659397857481] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_379
  · exact prime_2659397857481

private theorem prime_789410348096307892924178431 : Nat.Prime 789410348096307892924178431 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 3, 5, 13, 31, 223, 16139, 2015823575970599] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_31
  · exact prime_223
  · exact prime_16139
  · exact prime_2015823575970599

private theorem prime_12520219 : Nat.Prime 12520219 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 3, 31, 83, 811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_83
  · exact prime_811

private theorem prime_78427 : Nat.Prime 78427 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 3, 4357] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_4357

private theorem prime_2666519 : Nat.Prime 2666519 := by
  apply prime_of_lucas_list (a := 7) (fuel := 22) (by decide +kernel)
    [2, 17, 78427] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_78427

private theorem prime_17344918134326405297 : Nat.Prime 17344918134326405297 := by
  apply prime_of_lucas_list (a := 3) (fuel := 64) (by decide +kernel)
    [2, 2, 2, 2, 19, 1709, 2666519, 12520219] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_1709
  · exact prime_2666519
  · exact prime_12520219

private theorem prime_172894143962965608000497 : Nat.Prime 172894143962965608000497 := by
  apply prime_of_lucas_list (a := 3) (fuel := 78) (by decide +kernel)
    [2, 2, 2, 2, 7, 89, 17344918134326405297] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_89
  · exact prime_17344918134326405297

private theorem prime_835078715341123886642400511 : Nat.Prime 835078715341123886642400511 := by
  apply prime_of_lucas_list (a := 6) (fuel := 90) (by decide +kernel)
    [2, 3, 5, 7, 23, 172894143962965608000497] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_23
  · exact prime_172894143962965608000497

private theorem prime_56093 : Nat.Prime 56093 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 37, 379] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_37
  · exact prime_379

private theorem prime_27036827 : Nat.Prime 27036827 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 241, 56093] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_241
  · exact prime_56093

private theorem prime_97961 : Nat.Prime 97961 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 5, 31, 79] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_79

private theorem prime_783689 : Nat.Prime 783689 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 97961] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_97961

private theorem prime_2430595759721 : Nat.Prime 2430595759721 := by
  apply prime_of_lucas_list (a := 6) (fuel := 42) (by decide +kernel)
    [2, 2, 2, 5, 17, 4561, 783689] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_4561
  · exact prime_783689

private theorem prime_835078715341548816382063423 : Nat.Prime 835078715341548816382063423 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 17, 19, 79, 83, 27036827, 2430595759721] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_19
  · exact prime_79
  · exact prime_83
  · exact prime_27036827
  · exact prime_2430595759721

private theorem prime_786241 : Nat.Prime 786241 := by
  apply prime_of_lucas_list (a := 53) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13

private theorem prime_283046761 : Nat.Prime 283046761 := by
  apply prime_of_lucas_list (a := 22) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 786241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_786241

private theorem prime_118691 : Nat.Prime 118691 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 5, 11, 13, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_13
  · exact prime_83

private theorem prime_20287 : Nat.Prime 20287 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 7, 7, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_23

private theorem prime_2921329 : Nat.Prime 2921329 := by
  apply prime_of_lucas_list (a := 7) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 20287] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_20287

private theorem prime_96392457974243 : Nat.Prime 96392457974243 := by
  apply prime_of_lucas_list (a := 2) (fuel := 47) (by decide +kernel)
    [2, 139, 118691, 2921329] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_139
  · exact prime_118691
  · exact prime_2921329

private theorem prime_851083776612382171784536063 : Nat.Prime 851083776612382171784536063 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 1733, 283046761, 96392457974243] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1733
  · exact prime_283046761
  · exact prime_96392457974243

private theorem prime_215393 : Nat.Prime 215393 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 2, 53, 127] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_53
  · exact prime_127

private theorem prime_67202617 : Nat.Prime 67202617 := by
  apply prime_of_lucas_list (a := 15) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 3, 13, 215393] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_215393

private theorem prime_2047613 : Nat.Prime 2047613 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 7, 7, 31, 337] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_31
  · exact prime_337

private theorem prime_2108337011129 : Nat.Prime 2108337011129 := by
  apply prime_of_lucas_list (a := 3) (fuel := 41) (by decide +kernel)
    [2, 2, 2, 17, 67, 113, 2047613] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_67
  · exact prime_113
  · exact prime_2047613

private theorem prime_863282862963003501929673421 : Nat.Prime 863282862963003501929673421 := by
  apply prime_of_lucas_list (a := 10) (fuel := 90) (by decide +kernel)
    [2, 2, 3, 5, 7, 89, 163, 67202617, 2108337011129] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_89
  · exact prime_163
  · exact prime_67202617
  · exact prime_2108337011129

private theorem prime_24691 : Nat.Prime 24691 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 5, 823] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_823

private theorem prime_148147 : Nat.Prime 148147 := by
  apply prime_of_lucas_list (a := 19) (fuel := 18) (by decide +kernel)
    [2, 3, 24691] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_24691

private theorem prime_592589 : Nat.Prime 592589 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 148147] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_148147

private theorem prime_4740713 : Nat.Prime 4740713 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 592589] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_592589

private theorem prime_28444279 : Nat.Prime 28444279 := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide +kernel)
    [2, 3, 4740713] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_4740713

private theorem prime_344753 : Nat.Prime 344753 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 29, 743] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_29
  · exact prime_743

private theorem prime_3286875103 : Nat.Prime 3286875103 := by
  apply prime_of_lucas_list (a := 7) (fuel := 32) (by decide +kernel)
    [2, 3, 7, 227, 344753] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_227
  · exact prime_344753

private theorem prime_147231509040934231697085781 : Nat.Prime 147231509040934231697085781 := by
  apply prime_of_lucas_list (a := 7) (fuel := 87) (by decide +kernel)
    [2, 2, 3, 3, 5, 71, 149, 827, 28444279, 3286875103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_71
  · exact prime_149
  · exact prime_827
  · exact prime_28444279
  · exact prime_3286875103

private theorem prime_883389054245605390182514687 : Nat.Prime 883389054245605390182514687 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 147231509040934231697085781] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_147231509040934231697085781

private theorem prime_5084939 : Nat.Prime 5084939 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 17, 347, 431] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_347
  · exact prime_431

private theorem prime_10169879 : Nat.Prime 10169879 := by
  apply prime_of_lucas_list (a := 11) (fuel := 24) (by decide +kernel)
    [2, 5084939] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5084939

private theorem prime_2510332932361 : Nat.Prime 2510332932361 := by
  apply prime_of_lucas_list (a := 26) (fuel := 42) (by decide +kernel)
    [2, 2, 2, 3, 5, 11, 11, 17, 10169879] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_11
  · exact prime_17
  · exact prime_10169879

private theorem prime_43933 : Nat.Prime 43933 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 7, 523] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_523

private theorem prime_2987843 : Nat.Prime 2987843 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 11, 13, 31, 337] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_13
  · exact prime_31
  · exact prime_337

private theorem prime_65632453259501 : Nat.Prime 65632453259501 := by
  apply prime_of_lucas_list (a := 2) (fuel := 46) (by decide +kernel)
    [2, 2, 5, 5, 5, 43933, 2987843] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_43933
  · exact prime_2987843

private theorem prime_988555853093816506881671167 : Nat.Prime 988555853093816506881671167 := by
  apply prime_of_lucas_list (a := 3) (fuel := 90) (by decide +kernel)
    [2, 3, 2510332932361, 65632453259501] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2510332932361
  · exact prime_65632453259501

private theorem prime_52981 : Nat.Prime 52981 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 5, 883] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_883

private theorem prime_38355488989 : Nat.Prime 38355488989 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 2, 3, 23, 43, 61, 52981] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_43
  · exact prime_61
  · exact prime_52981

private theorem prime_1013503 : Nat.Prime 1013503 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 3, 7, 59, 409] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_59
  · exact prime_409

private theorem prime_16216049 : Nat.Prime 16216049 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 1013503] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1013503

private theorem prime_607939677011 : Nat.Prime 607939677011 := by
  apply prime_of_lucas_list (a := 6) (fuel := 40) (by decide +kernel)
    [2, 5, 23, 163, 16216049] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_163
  · exact prime_16216049

private theorem prime_1139262224841574548637744183 : Nat.Prime 1139262224841574548637744183 := by
  apply prime_of_lucas_list (a := 10) (fuel := 90) (by decide +kernel)
    [2, 3, 17, 479, 38355488989, 607939677011] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_479
  · exact prime_38355488989
  · exact prime_607939677011

private theorem prime_211049 : Nat.Prime 211049 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 23, 31, 37] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_31
  · exact prime_37

private theorem prime_285754069 : Nat.Prime 285754069 := by
  apply prime_of_lucas_list (a := 7) (fuel := 29) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 487, 1811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_487
  · exact prime_1811

private theorem prime_159989168887533109 : Nat.Prime 159989168887533109 := by
  apply prime_of_lucas_list (a := 6) (fuel := 58) (by decide +kernel)
    [2, 2, 3, 3, 71, 317, 691, 285754069] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_71
  · exact prime_317
  · exact prime_691
  · exact prime_285754069

private theorem prime_1178485369356828721685043583 : Nat.Prime 1178485369356828721685043583 := by
  apply prime_of_lucas_list (a := 5) (fuel := 90) (by decide +kernel)
    [2, 3, 3, 7, 277, 211049, 159989168887533109] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_277
  · exact prime_211049
  · exact prime_159989168887533109

/-- The seventh-prime values in the two supplying pair tables. -/
def seventhSourcePrimes : Finset ℕ :=
  {1149339649797187947661, 9194717198377503581287, 17520646718308761651703, 35041293895100411982967,
    53917788955420250865421, 57036999860165631842623, 60336660955433136406351, 87762416054060474957647,
    91093684069060194970621, 114073999773451109268991, 117926762237962366222207, 140165173746470093213623,
    202283778371677490937853, 235853524475924732444413, 239461034749679768948911, 255308116139494302809983,
    271981677421906042716751, 296547839236551427688413, 331851635537959957370323, 371358321973635051420991,
    404567556728610157576627, 543963354843812085433501, 571404709088399468910847, 593095670727597189855691,
    627406935769849692972061, 663703262391977082609661, 728749472552481559764967, 770908455605585512674931,
    791219425227363033347071, 855944496988117465063423, 885413500643748100440061, 1186191341455798014309631,
    1254813997507323646333951, 1327406542818340180588543, 1571367446443149456572173, 1825183993901852376292147,
    1886828195807397859555327, 1915688278889500021618687, 1995983545048621501322707, 1995983545048621501322743,
    2242643004939868120804147, 2650699191257238008233741, 2755583943089070897861373, 3059542147760114316681391,
    3541654002574992401758207, 3567284557698361578221791, 3650367991050600437972287, 4485286009879736241608293,
    4980041209378758845262643, 5019255987694575602150911, 5019255987694575602212687, 5309626168607359317925183,
    5616794627116874309042047, 6167267644844684101399447, 6375562496258772745646167, 8169883094490750468410167,
    8970572019759472483216591, 8970572137458044237769523, 9206916948100224388164403, 9273546379485389180895223,
    10377555076940688227544271, 10602796765028952032934967, 11022335772356283591445261, 11233589239702460305485007,
    11233589239702460305498111, 11883466318528263000948733, 13048104756007138176826147, 13048104926408262818290171,
    13695111951809879441014783, 16339766181373686927327187, 17284992449924083934638093, 17406827355001986733872031,
    20077021944635190175105951, 21238504685082634939750573, 23319983427649720469553151, 24476337182972976403480333,
    27605907945161120219346943, 29202943942003483972947967, 32679532362730743741292051, 33919972491693442354511743,
    37958123424615855290093791, 39840329656477971558875233, 39840329675030070762101143, 42476887265389505509064527,
    42477008793086533287018367, 42477009348858874543401343, 44934352490674414150811647, 49338141158757472811195647,
    52111542413472831843761107, 53192736038273885736525823, 58405887880410622697925427, 58405887884006967945723391,
    61302024895918020850961203, 71203889984235387733494271, 71764577099664353902156183, 78480260269363954720879423,
    80307866039808001878569791, 84953774530779011018129053, 87823276023035245826490367, 95067730554074187268772863,
    98523384875472072704605603, 101276086429102468268425087, 102008999940140363930354167, 109560895614479035528118143,
    113332928082399756856262623, 116811764041513833746071543, 116811775709361904994354047, 122604049848928001383596031,
    129696846060785234197074943, 131639131872202524673119103, 146279605526630264041177087, 147310671169603590210715471,
    151832478456303625699238761, 151832491706264880603067903, 151832493698463421160375167, 160616191606226419268826367,
    164847895392581464517771263, 166040881231051011640868863, 168580568542276001902444543, 169907551290833458520044351,
    179737409962697656603246591, 186559864973435279299831807, 197352587024076973231044607, 201135033238383928941215743,
    226665856164799513712525311, 271359779923657590396104191, 271359779933547538836093943, 276559879198785342954209503,
    276560670702761272054464511, 287058308398657405631334301, 303664987367161326782788351, 321232383361874853464244223,
    352714744715401074926244511, 417539357104953447521405071, 456612423385390282012385503, 490416199395712005534728191,
    569631119873883101867954167, 585118422106521056164708351, 607329913825214502796955047, 607329974756457323905869823,
    642464702228326085603393491, 642464766424905677075316607, 679630196246232088133500927, 679632140689384532592293887,
    705429489430802149852496767, 746239459893741117199327231, 765900403620087416279964727, 789410348096307892924178431,
    835078715341123886642400511, 835078715341548816382063423, 851083776612382171784536063, 863282862963003501929673421,
    883389054245605390182514687, 988555853093816506881671167, 1139262224841574548637744183, 1178485369356828721685043583}

/-- Every listed supplying candidate is prime. -/
theorem prime_of_mem_seventhSourcePrimes {p : ℕ} (hp : p ∈ seventhSourcePrimes) : p.Prime := by
  simp only [seventhSourcePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_791219425227363033347071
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
  · exact prime_37958123424615855290093791
  · exact prime_39840329656477971558875233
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
  · exact prime_585118422106521056164708351
  · exact prime_607329913825214502796955047
  · exact prime_607329974756457323905869823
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
  · exact prime_988555853093816506881671167
  · exact prime_1139262224841574548637744183
  · exact prime_1178485369356828721685043583

end OMA.Erdos1052Z11SeventhSourcePrimes
