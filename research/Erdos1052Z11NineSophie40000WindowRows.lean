import Erdos1052Z11NineSophieSingletonChainBlockData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophie40000WindowBlockData

open OMA.Erdos1052Z11NineSophieSingletonChainComposites (sophieSingletonChainBlock ChainRow)
open private blockCheck from Erdos1052Z11NineSophieSingletonChainBlockData

set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 62000

def window40000FermatKeys : List (ℕ × Bool) :=
  [(40609, false), (42257, true), (42379, false), (42499, false), (43003, false), (44257, true),
   (46051, false), (47017, false), (48073, true), (48563, false), (49193, true), (50993, true),
   (52361, true), (52363, false), (52673, false), (53161, true), (54091, false), (54193, true),
   (54721, false), (54721, true), (55201, true), (55681, true), (56681, true), (56857, true),
   (57059, false), (57793, true), (57923, false), (58049, false), (59113, false), (59113, true),
   (59779, false)]

/-- Check an odd divisor of the successor or mark its Fermat certificate. -/
def window40000BlockCheck (u : ℕ) (sign : Bool) (d : ℕ) : Bool :=
  if d = 0 then decide ((u, sign) ∈ window40000FermatKeys) else blockCheck (sophieSingletonChainBlock sign u) d

private def window40000RowCheck (row : ChainRow) : Bool :=
  window40000BlockCheck row.index false row.negativeDivisor && window40000BlockCheck row.index true row.positiveDivisor

private def window40000Page00 : List ChainRow :=
  [⟨40111, 3, 3⟩, ⟨40129, 3457, 5⟩, ⟨40213, 3, 3⟩, ⟨40241, 97, 157⟩, ⟨40289, 193, 5⟩, ⟨40357, 3,
   3⟩, ⟨40387, 5, 73⟩, ⟨40427, 5, 7⟩, ⟨40433, 97, 59⟩, ⟨40493, 3, 3⟩, ⟨40507, 5, 73⟩, ⟨40531,
   37, 73⟩, ⟨40559, 3, 3⟩, ⟨40577, 769, 103⟩, ⟨40591, 3, 3⟩, ⟨40609, 0, 5⟩, ⟨40637, 3, 3⟩,
   ⟨40751, 3, 3⟩, ⟨40763, 3347, 7⟩, ⟨40771, 7001, 2593⟩, ⟨40847, 3, 3⟩, ⟨40883, 37, 7⟩, ⟨41039,
   3, 3⟩, ⟨41057, 193, 23⟩, ⟨41117, 3, 3⟩]

private theorem window40000Page00_checked : window40000Page00.all window40000RowCheck = true := by decide +kernel

private def window40000Page01 : List ChainRow :=
  [⟨41189, 3, 3⟩, ⟨41221, 3, 3⟩, ⟨41233, 577, 23⟩, ⟨41269, 3, 3⟩, ⟨41281, 3457, 157⟩, ⟨41341, 3,
   3⟩, ⟨41351, 3, 3⟩, ⟨41357, 3, 3⟩, ⟨41387, 5, 7⟩, ⟨41479, 3, 3⟩, ⟨41519, 3, 3⟩, ⟨41687, 3, 3⟩,
   ⟨41761, 8641, 23⟩, ⟨41771, 7001, 7⟩, ⟨41777, 97, 383⟩, ⟨41813, 3, 3⟩, ⟨41851, 443, 2593⟩,
   ⟨41887, 3, 3⟩, ⟨41893, 3, 3⟩, ⟨41903, 3, 3⟩, ⟨41947, 5, 73⟩, ⟨41959, 3, 3⟩, ⟨41981, 3, 3⟩,
   ⟨42043, 37, 73⟩, ⟨42101, 3, 3⟩]

private theorem window40000Page01_checked : window40000Page01.all window40000RowCheck = true := by decide +kernel

private def window40000Page02 : List ChainRow :=
  [⟨42139, 317, 262657⟩, ⟨42181, 3, 3⟩, ⟨42197, 3, 3⟩, ⟨42209, 193, 5⟩, ⟨42239, 3, 3⟩, ⟨42257,
   97, 0⟩, ⟨42283, 14221, 39367⟩, ⟨42307, 5, 73⟩, ⟨42331, 37, 73⟩, ⟨42349, 3, 3⟩, ⟨42379, 0,
   73⟩, ⟨42397, 3, 3⟩, ⟨42451, 5920399, 73⟩, ⟨42461, 3, 3⟩, ⟨42487, 3, 3⟩, ⟨42499, 0, 2593⟩,
   ⟨42643, 13049, 44497⟩, ⟨42649, 433, 5⟩, ⟨42677, 3, 3⟩, ⟨42683, 37, 7⟩, ⟨42719, 3, 3⟩, ⟨42839,
   3, 3⟩, ⟨43003, 0, 262657⟩, ⟨43103, 3, 3⟩, ⟨43117, 3, 3⟩]

private theorem window40000Page02_checked : window40000Page02.all window40000RowCheck = true := by decide +kernel

private def window40000Page03 : List ChainRow :=
  [⟨43151, 3, 3⟩, ⟨43201, 103681, 421⟩, ⟨43291, 449, 271⟩, ⟨43331, 37, 7⟩, ⟨43457, 19555201,
   2267⟩, ⟨43487, 3, 3⟩, ⟨43651, 443, 271⟩, ⟨43661, 3, 3⟩, ⟨43783, 3, 3⟩, ⟨43867, 5, 262657⟩,
   ⟨44041, 433, 67⟩, ⟨44071, 3, 3⟩, ⟨44131, 37, 73⟩, ⟨44257, 1153, 0⟩, ⟨44279, 3, 3⟩, ⟨44357, 3,
   3⟩, ⟨44453, 3, 3⟩, ⟨44483, 37, 7⟩, ⟨44497, 10369, 23⟩, ⟨44501, 3, 3⟩, ⟨44507, 5, 7⟩, ⟨44579,
   14249, 7⟩, ⟨44621, 3, 3⟩, ⟨44623, 3, 3⟩, ⟨44711, 3, 3⟩]

private theorem window40000Page03_checked : window40000Page03.all window40000RowCheck = true := by decide +kernel

private def window40000Page04 : List ChainRow :=
  [⟨44789, 3, 3⟩, ⟨44819, 71, 7⟩, ⟨44867, 5, 7⟩, ⟨44879, 3, 3⟩, ⟨44909, 3, 3⟩, ⟨44983, 3, 3⟩,
   ⟨44987, 5, 7⟩, ⟨45077, 3, 3⟩, ⟨45119, 3, 3⟩, ⟨45121, 3457, 223⟩, ⟨45131, 37, 7⟩, ⟨45307, 5,
   2593⟩, ⟨45361, 10194337, 67⟩, ⟨45557, 3, 3⟩, ⟨45589, 3, 3⟩, ⟨45737, 241, 163⟩, ⟨45751, 3, 3⟩,
   ⟨45817, 433, 23⟩, ⟨45821, 3, 3⟩, ⟨45833, 241, 311⟩, ⟨45853, 3, 3⟩, ⟨45863, 3, 3⟩, ⟨45953,
   769, 971⟩, ⟨46049, 193, 5⟩, ⟨46051, 0, 73⟩]

private theorem window40000Page04_checked : window40000Page04.all window40000RowCheck = true := by decide +kernel

private def window40000Page05 : List ChainRow :=
  [⟨46061, 3, 3⟩, ⟨46093, 3, 3⟩, ⟨46141, 3, 3⟩, ⟨46219, 37, 73⟩, ⟨46439, 3, 3⟩, ⟨46477, 3, 3⟩,
   ⟨46499, 37, 7⟩, ⟨46523, 47, 7⟩, ⟨46559, 3, 3⟩, ⟨46591, 3, 3⟩, ⟨46633, 433, 4931⟩, ⟨46649,
   241, 5⟩, ⟨46811, 1153, 7⟩, ⟨46997, 3, 3⟩, ⟨47017, 0, 59⟩, ⟨47041, 3457, 23⟩, ⟨47093, 3, 3⟩,
   ⟨47123, 2271791, 7⟩, ⟨47137, 1153, 23⟩, ⟨47147, 5, 7⟩, ⟨47161, 2161, 59⟩, ⟨47221, 3, 3⟩,
   ⟨47237, 3, 3⟩, ⟨47293, 3, 3⟩, ⟨47317, 3, 3⟩]

private theorem window40000Page05_checked : window40000Page05.all window40000RowCheck = true := by decide +kernel

private def window40000Page06 : List ChainRow :=
  [⟨47363, 37, 7⟩, ⟨47419, 19661, 73⟩, ⟨47491, 38461, 73⟩, ⟨47533, 3, 3⟩, ⟨47599, 3, 3⟩, ⟨47659,
   37, 73⟩, ⟨47741, 3, 3⟩, ⟨47743, 3, 3⟩, ⟨47869, 3, 3⟩, ⟨48029, 3, 3⟩, ⟨48073, 433, 0⟩, ⟨48109,
   3, 3⟩, ⟨48121, 433, 68927⟩, ⟨48163, 37, 73⟩, ⟨48193, 3457, 23⟩, ⟨48259, 245909, 262657⟩,
   ⟨48271, 3, 3⟩, ⟨48541, 3, 3⟩, ⟨48563, 0, 7⟩, ⟨48677, 3, 3⟩, ⟨48751, 3, 3⟩, ⟨48767, 3, 3⟩,
   ⟨48869, 3, 3⟩, ⟨48883, 37, 73⟩, ⟨48991, 3, 3⟩]

private theorem window40000Page06_checked : window40000Page06.all window40000RowCheck = true := by decide +kernel

private def window40000Page07 : List ChainRow :=
  [⟨49019, 37, 7⟩, ⟨49031, 3, 3⟩, ⟨49109, 3, 3⟩, ⟨49193, 241, 0⟩, ⟨49207, 3, 3⟩, ⟨49277, 3, 3⟩,
   ⟨49367, 3, 3⟩, ⟨49417, 433, 23⟩, ⟨49499, 2423, 7⟩, ⟨49531, 37, 73⟩, ⟨49627, 5, 2593⟩, ⟨49667,
   5, 7⟩, ⟨49711, 3, 3⟩, ⟨49787, 5, 7⟩, ⟨49789, 3, 3⟩, ⟨49877, 3, 3⟩, ⟨49921, 18433, 421⟩,
   ⟨49927, 3, 3⟩, ⟨49937, 97, 229139⟩, ⟨49993, 433, 983⟩, ⟨50069, 3, 3⟩, ⟨50101, 3, 3⟩, ⟨50119,
   3, 3⟩, ⟨50153, 241, 223⟩, ⟨50159, 3, 3⟩]

private theorem window40000Page07_checked : window40000Page07.all window40000RowCheck = true := by decide +kernel

private def window40000Page08 : List ChainRow :=
  [⟨50221, 3, 3⟩, ⟨50287, 3, 3⟩, ⟨50377, 433, 67⟩, ⟨50383, 3, 3⟩, ⟨50387, 5, 7⟩, ⟨50423, 3, 3⟩,
   ⟨50441, 241, 839⟩, ⟨50459, 37, 7⟩, ⟨50461, 3, 3⟩, ⟨50539, 37, 73⟩, ⟨50599, 3, 3⟩, ⟨50723,
   443, 7⟩, ⟨50767, 3, 3⟩, ⟨50777, 241, 103⟩, ⟨50867, 5, 7⟩, ⟨50873, 241, 59⟩, ⟨50893, 3, 3⟩,
   ⟨50993, 97, 0⟩, ⟨51137, 36097, 2473⟩, ⟨51157, 3, 3⟩, ⟨51197, 3, 3⟩, ⟨51203, 3114211, 7⟩,
   ⟨51217, 577, 9839⟩, ⟨51239, 3, 3⟩, ⟨51257, 241, 20089⟩]

private theorem window40000Page08_checked : window40000Page08.all window40000RowCheck = true := by decide +kernel

private def window40000Page09 : List ChainRow :=
  [⟨51341, 3, 3⟩, ⟨51413, 3, 3⟩, ⟨51427, 5, 154279⟩, ⟨51437, 3, 3⟩, ⟨51439, 3, 3⟩, ⟨51449, 241,
   5⟩, ⟨51577, 433, 157⟩, ⟨51581, 3, 3⟩, ⟨51607, 3, 3⟩, ⟨51613, 3, 3⟩, ⟨51803, 449, 7⟩, ⟨51827,
   5, 7⟩, ⟨51859, 47, 6967⟩, ⟨51929, 241, 5⟩, ⟨52021, 3, 3⟩, ⟨52067, 5, 7⟩, ⟨52103, 3, 3⟩,
   ⟨52153, 433, 23⟩, ⟨52181, 3, 3⟩, ⟨52201, 2161, 157⟩, ⟨52291, 67, 271⟩, ⟨52301, 3, 3⟩, ⟨52321,
   1153, 23⟩, ⟨52361, 241, 0⟩, ⟨52363, 0, 262657⟩]

private theorem window40000Page09_checked : window40000Page09.all window40000RowCheck = true := by decide +kernel

private def window40000Page10 : List ChainRow :=
  [⟨52379, 71, 7⟩, ⟨52501, 3, 3⟩, ⟨52517, 3, 3⟩, ⟨52583, 3, 3⟩, ⟨52673, 0, 23⟩, ⟨52709, 3, 3⟩,
   ⟨52721, 97, 157⟩, ⟨52733, 3, 3⟩, ⟨52747, 5, 73⟩, ⟨52769, 193, 5⟩, ⟨52919, 3, 3⟩, ⟨52967, 3,
   3⟩, ⟨53047, 3, 3⟩, ⟨53087, 3, 3⟩, ⟨53147, 5, 7⟩, ⟨53161, 433, 0⟩, ⟨53231, 3, 3⟩, ⟨53269, 3,
   3⟩, ⟨53327, 3, 3⟩, ⟨53419, 37, 73⟩, ⟨53503, 3, 3⟩, ⟨53609, 241, 5⟩, ⟨53633, 769, 103⟩,
   ⟨53653, 3, 3⟩, ⟨53693, 3, 3⟩]

private theorem window40000Page10_checked : window40000Page10.all window40000RowCheck = true := by decide +kernel

private def window40000Page11 : List ChainRow :=
  [⟨53731, 5458469, 2593⟩, ⟨53783, 3, 3⟩, ⟨53861, 3, 3⟩, ⟨53887, 3, 3⟩, ⟨53897, 241, 2753⟩,
   ⟨53951, 3, 3⟩, ⟨54013, 3, 3⟩, ⟨54091, 0, 271⟩, ⟨54101, 3, 3⟩, ⟨54193, 577, 0⟩, ⟨54251, 47,
   7⟩, ⟨54371, 881, 7⟩, ⟨54401, 769, 2161⟩, ⟨54403, 67, 73⟩, ⟨54409, 433, 5⟩, ⟨54413, 3, 3⟩,
   ⟨54419, 37, 7⟩, ⟨54437, 3, 3⟩, ⟨54469, 3, 3⟩, ⟨54493, 3, 3⟩, ⟨54541, 3, 3⟩, ⟨54563, 37, 7⟩,
   ⟨54631, 3, 3⟩, ⟨54721, 0, 0⟩, ⟨54773, 3, 3⟩]

private theorem window40000Page11_checked : window40000Page11.all window40000RowCheck = true := by decide +kernel

private def window40000Page12 : List ChainRow :=
  [⟨54829, 3, 3⟩, ⟨54851, 37, 7⟩, ⟨54917, 3, 3⟩, ⟨54983, 3, 3⟩, ⟨55057, 577, 23⟩, ⟨55201, 1153,
   0⟩, ⟨55207, 3, 3⟩, ⟨55217, 97, 157⟩, ⟨55249, 577, 5⟩, ⟨55339, 59, 73⟩, ⟨55351, 3, 3⟩, ⟨55381,
   3, 3⟩, ⟨55487, 3, 3⟩, ⟨55501, 3, 3⟩, ⟨55511, 3, 3⟩, ⟨55529, 241, 5⟩, ⟨55547, 5, 7⟩, ⟨55589,
   3, 3⟩, ⟨55603, 32261, 262657⟩, ⟨55619, 163, 7⟩, ⟨55681, 17047297, 0⟩, ⟨55691, 881, 7⟩,
   ⟨55711, 3, 3⟩, ⟨55799, 3, 3⟩, ⟨55901, 3, 3⟩]

private theorem window40000Page12_checked : window40000Page12.all window40000RowCheck = true := by decide +kernel

private def window40000Page13 : List ChainRow :=
  [⟨55933, 3, 3⟩, ⟨55949, 3, 3⟩, ⟨55967, 3, 3⟩, ⟨56087, 3, 3⟩, ⟨56093, 3, 3⟩, ⟨56101, 3, 3⟩,
   ⟨56131, 881, 73⟩, ⟨56149, 3, 3⟩, ⟨56171, 514903, 7⟩, ⟨56299, 37, 73⟩, ⟨56359, 3, 3⟩, ⟨56431,
   3, 3⟩, ⟨56489, 241, 5⟩, ⟨56501, 3, 3⟩, ⟨56519, 3, 3⟩, ⟨56543, 3, 3⟩, ⟨56681, 241, 0⟩, ⟨56711,
   3, 3⟩, ⟨56713, 433, 67⟩, ⟨56779, 67, 73⟩, ⟨56809, 1297, 5⟩, ⟨56821, 3, 3⟩, ⟨56843, 463, 7⟩,
   ⟨56857, 433, 0⟩, ⟨56893, 3, 3⟩]

private theorem window40000Page13_checked : window40000Page13.all window40000RowCheck = true := by decide +kernel

private def window40000Page14 : List ChainRow :=
  [⟨56957, 3, 3⟩, ⟨56963, 59, 7⟩, ⟨56983, 3, 3⟩, ⟨57059, 0, 7⟩, ⟨57073, 577, 23⟩, ⟨57097,
   14927329, 269⟩, ⟨57131, 144497, 7⟩, ⟨57149, 3, 3⟩, ⟨57223, 3, 3⟩, ⟨57241, 1297, 67⟩, ⟨57269,
   3, 3⟩, ⟨57271, 3, 3⟩, ⟨57287, 3, 3⟩, ⟨57329, 97, 5⟩, ⟨57331, 509, 271⟩, ⟨57373, 3, 3⟩,
   ⟨57467, 5, 7⟩, ⟨57503, 3, 3⟩, ⟨57557, 3, 3⟩, ⟨57679, 3, 3⟩, ⟨57751, 3, 3⟩, ⟨57793, 3457, 0⟩,
   ⟨57847, 3, 3⟩, ⟨57923, 0, 7⟩, ⟨57943, 3, 3⟩]

private theorem window40000Page14_checked : window40000Page14.all window40000RowCheck = true := by decide +kernel

private def window40000Page15 : List ChainRow :=
  [⟨57991, 3, 3⟩, ⟨58049, 0, 5⟩, ⟨58109, 3, 3⟩, ⟨58111, 3, 3⟩, ⟨58151, 3, 3⟩, ⟨58153, 433, 59⟩,
   ⟨58193, 97, 424139⟩, ⟨58199, 3, 3⟩, ⟨58229, 3, 3⟩, ⟨58237, 3, 3⟩, ⟨58313, 241, 23⟩, ⟨58393,
   1401409, 23⟩, ⟨58567, 3, 3⟩, ⟨58603, 37, 73⟩, ⟨58631, 3, 3⟩, ⟨58679, 3, 3⟩, ⟨58733, 3, 3⟩,
   ⟨58757, 3, 3⟩, ⟨58997, 3, 3⟩, ⟨59009, 769, 5⟩, ⟨59029, 3, 3⟩, ⟨59113, 0, 0⟩, ⟨59123, 12269,
   7⟩, ⟨59149, 3, 3⟩, ⟨59207, 3, 3⟩]

private theorem window40000Page15_checked : window40000Page15.all window40000RowCheck = true := by decide +kernel

private def window40000Page16 : List ChainRow :=
  [⟨59221, 3, 3⟩, ⟨59273, 241, 23⟩, ⟨59333, 3, 3⟩, ⟨59359, 3, 3⟩, ⟨59387, 5, 7⟩, ⟨59393, 12289,
   177967⟩, ⟨59407, 3, 3⟩, ⟨59417, 241, 272999⟩, ⟨59443, 643, 73⟩, ⟨59453, 3, 3⟩, ⟨59467, 5,
   73⟩, ⟨59473, 66529, 311⟩, ⟨59581, 3, 3⟩, ⟨59629, 3, 3⟩, ⟨59651, 881, 7⟩, ⟨59723, 94433, 7⟩,
   ⟨59753, 241, 103⟩, ⟨59771, 47, 7⟩, ⟨59779, 0, 39367⟩, ⟨59797, 3, 3⟩, ⟨59921, 97, 59⟩, ⟨59951,
   3, 3⟩, ⟨59981, 3, 3⟩]

private theorem window40000Page16_checked : window40000Page16.all window40000RowCheck = true := by decide +kernel

def window40000CheckedRows : List ChainRow :=
  window40000Page00 ++ window40000Page01 ++ window40000Page02 ++ window40000Page03 ++
    window40000Page04 ++ window40000Page05 ++ window40000Page06 ++ window40000Page07 ++
    window40000Page08 ++ window40000Page09 ++ window40000Page10 ++ window40000Page11 ++
    window40000Page12 ++ window40000Page13 ++ window40000Page14 ++ window40000Page15 ++
    window40000Page16

private theorem window40000_rows_checked : window40000CheckedRows.all window40000RowCheck = true := by
  simp only [window40000CheckedRows, List.all_append,
    window40000Page00_checked, window40000Page01_checked, window40000Page02_checked,
    window40000Page03_checked, window40000Page04_checked, window40000Page05_checked,
    window40000Page06_checked, window40000Page07_checked, window40000Page08_checked,
    window40000Page09_checked, window40000Page10_checked, window40000Page11_checked,
    window40000Page12_checked, window40000Page13_checked, window40000Page14_checked,
    window40000Page15_checked, window40000Page16_checked, Bool.and_self]

theorem window40000_row_check {row : ChainRow} (hr : row ∈ window40000CheckedRows) (sign : Bool) :
    window40000BlockCheck row.index sign (if sign then row.positiveDivisor else row.negativeDivisor) = true := by
  have hCheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp window40000_rows_checked row hr)
  cases sign
  · exact hCheck.1
  · exact hCheck.2

#print axioms window40000_row_check

end OMA.Erdos1052Z11NineSophie40000WindowBlockData
