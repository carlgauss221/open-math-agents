import Erdos1052Z11NineSophieSingletonChainBlockData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieMidWindowBlockData

open OMA.Erdos1052Z11NineSophieSingletonChainComposites (sophieSingletonChainBlock ChainRow)
open private blockCheck from Erdos1052Z11NineSophieSingletonChainBlockData

set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 42000

def midFermatKeys : List (ℕ × Bool) :=
  [(20089, false), (20563, false), (20809, false), (21577, true), (21601, false), (21713, true),
   (21817, true), (21841, true), (22291, false), (22643, false), (23297, true), (24049, false),
   (25097, true), (25793, true), (25873, true), (26041, true), (26177, false), (27017, true),
   (29179, false), (30859, false), (31321, true), (31337, true), (31393, false), (31393, true),
   (31721, true), (32561, true), (32713, true), (32843, false), (33161, true), (34171, false),
   (34819, false), (34939, false), (35603, false), (36217, false), (36353, false), (37619,
   false), (37993, true), (38737, false), (38737, true), (38953, false), (39241, true)]

/-- Check an odd divisor of the successor or mark its Fermat certificate. -/
def midBlockCheck (u : ℕ) (sign : Bool) (d : ℕ) : Bool :=
  if d = 0 then decide ((u, sign) ∈ midFermatKeys) else blockCheck (sophieSingletonChainBlock sign u) d

private def midRowCheck (row : ChainRow) : Bool :=
  midBlockCheck row.index false row.negativeDivisor && midBlockCheck row.index true row.positiveDivisor

private def midPage00 : List ChainRow :=
  [⟨20021, 3, 3⟩, ⟨20023, 3, 3⟩, ⟨20051, 881, 7⟩, ⟨20089, 0, 5⟩, ⟨20113, 577, 23⟩, ⟨20117, 3,
   3⟩, ⟨20149, 3, 3⟩, ⟨20173, 3, 3⟩, ⟨20287, 3, 3⟩, ⟨20327, 3, 3⟩, ⟨20333, 3, 3⟩, ⟨20341, 3, 3⟩,
   ⟨20357, 3, 3⟩, ⟨20393, 241, 599⟩, ⟨20521, 1297, 421⟩, ⟨20563, 0, 73⟩, ⟨20611, 67, 271⟩,
   ⟨20639, 3, 3⟩, ⟨20663, 3, 3⟩, ⟨20693, 3, 3⟩, ⟨20747, 5, 7⟩, ⟨20753, 97, 199⟩, ⟨20759, 3, 3⟩,
   ⟨20809, 0, 5⟩, ⟨20857, 433, 2357⟩]

private theorem midPage00_checked : midPage00.all midRowCheck = true := by decide +kernel

private def midPage01 : List ChainRow :=
  [⟨20887, 3, 3⟩, ⟨21019, 37, 73⟩, ⟨21023, 3, 3⟩, ⟨21061, 3, 3⟩, ⟨21067, 5, 73⟩, ⟨21143, 3, 3⟩,
   ⟨21149, 3, 3⟩, ⟨21179, 3463, 7⟩, ⟨21191, 3, 3⟩, ⟨21193, 433, 35839⟩, ⟨21227, 5, 7⟩, ⟨21319,
   3, 3⟩, ⟨21323, 59, 7⟩, ⟨21397, 3, 3⟩, ⟨21407, 3, 3⟩, ⟨21481, 433, 1523⟩, ⟨21563, 9940837, 7⟩,
   ⟨21577, 433, 0⟩, ⟨21601, 0, 67⟩, ⟨21617, 97, 23⟩, ⟨21647, 3, 3⟩, ⟨21683, 47, 7⟩, ⟨21713, 97,
   0⟩, ⟨21727, 3, 3⟩, ⟨21739, 37, 73⟩]

private theorem midPage01_checked : midPage01.all midRowCheck = true := by decide +kernel

private def midPage02 : List ChainRow :=
  [⟨21751, 3, 3⟩, ⟨21767, 3, 3⟩, ⟨21773, 3, 3⟩, ⟨21799, 3, 3⟩, ⟨21817, 1297, 0⟩, ⟨21841, 577,
   0⟩, ⟨21911, 3, 3⟩, ⟨21937, 577, 157⟩, ⟨21977, 241, 1277⟩, ⟨21991, 3, 3⟩, ⟨22037, 3, 3⟩,
   ⟨22079, 3, 3⟩, ⟨22093, 3, 3⟩, ⟨22109, 3, 3⟩, ⟨22133, 3, 3⟩, ⟨22159, 3, 3⟩, ⟨22247, 3, 3⟩,
   ⟨22273, 18433, 311⟩, ⟨22283, 1607, 7⟩, ⟨22291, 0, 73⟩, ⟨22349, 3, 3⟩, ⟨22397, 3, 3⟩, ⟨22441,
   433, 7309⟩, ⟨22469, 3, 3⟩, ⟨22483, 59, 67447⟩]

private theorem midPage02_checked : midPage02.all midRowCheck = true := by decide +kernel

private def midPage03 : List ChainRow :=
  [⟨22511, 3, 3⟩, ⟨22531, 37, 73⟩, ⟨22567, 3, 3⟩, ⟨22573, 3, 3⟩, ⟨22643, 0, 7⟩, ⟨22691, 881, 7⟩,
   ⟨22709, 3, 3⟩, ⟨22739, 37, 7⟩, ⟨22783, 3, 3⟩, ⟨22811, 37, 7⟩, ⟨22853, 3, 3⟩, ⟨22943, 3, 3⟩,
   ⟨22961, 97, 19079⟩, ⟨22973, 3, 3⟩, ⟨23053, 3, 3⟩, ⟨23081, 241, 157⟩, ⟨23087, 3, 3⟩, ⟨23099,
   37, 7⟩, ⟨23117, 3, 3⟩, ⟨23203, 191, 262657⟩, ⟨23279, 3, 3⟩, ⟨23291, 20507, 7⟩, ⟨23297,
   419329, 0⟩, ⟨23311, 3, 3⟩, ⟨23321, 241, 1601527⟩]

private theorem midPage03_checked : midPage03.all midRowCheck = true := by decide +kernel

private def midPage04 : List ChainRow :=
  [⟨23509, 3, 3⟩, ⟨23531, 37, 7⟩, ⟨23539, 37, 73⟩, ⟨23603, 37, 7⟩, ⟨23623, 3, 3⟩, ⟨23633, 97,
   23⟩, ⟨23747, 5, 7⟩, ⟨23753, 241, 1511⟩, ⟨23893, 3, 3⟩, ⟨23911, 3, 3⟩, ⟨23971, 37, 73⟩,
   ⟨23981, 3, 3⟩, ⟨24049, 0, 5⟩, ⟨24061, 3, 3⟩, ⟨24109, 3, 3⟩, ⟨24179, 37, 7⟩, ⟨24181, 3, 3⟩,
   ⟨24239, 3, 3⟩, ⟨24317, 3, 3⟩, ⟨24329, 241, 5⟩, ⟨24373, 3, 3⟩, ⟨24391, 3, 3⟩, ⟨24533, 3, 3⟩,
   ⟨24623, 3, 3⟩, ⟨24659, 71, 7⟩]

private theorem midPage04_checked : midPage04.all midRowCheck = true := by decide +kernel

private def midPage05 : List ChainRow :=
  [⟨24697, 7874497, 23⟩, ⟨24733, 3, 3⟩, ⟨24809, 241, 5⟩, ⟨24847, 3, 3⟩, ⟨24889, 433, 5⟩, ⟨24907,
   5, 73⟩, ⟨24919, 3, 3⟩, ⟨24971, 37, 7⟩, ⟨24977, 97, 59⟩, ⟨25031, 3, 3⟩, ⟨25097, 241, 0⟩,
   ⟨25121, 193, 59⟩, ⟨25219, 71, 2593⟩, ⟨25243, 110269, 73⟩, ⟨25307, 5, 7⟩, ⟨25309, 3, 3⟩,
   ⟨25343, 3, 3⟩, ⟨25349, 3, 3⟩, ⟨25367, 3, 3⟩, ⟨25391, 3, 3⟩, ⟨25453, 3, 3⟩, ⟨25603, 1305253,
   73⟩, ⟨25621, 3, 3⟩, ⟨25657, 433, 23⟩, ⟨25717, 3, 3⟩]

private theorem midPage05_checked : midPage05.all midRowCheck = true := by decide +kernel

private def midPage06 : List ChainRow :=
  [⟨25741, 3, 3⟩, ⟨25747, 5, 73⟩, ⟨25793, 129793, 0⟩, ⟨25841, 97, 23⟩, ⟨25873, 577, 0⟩, ⟨25919,
   3, 3⟩, ⟨25933, 3, 3⟩, ⟨26041, 433, 0⟩, ⟨26113, 101377, 8353⟩, ⟨26141, 3, 3⟩, ⟨26177, 0, 223⟩,
   ⟨26183, 3, 3⟩, ⟨26203, 37, 73⟩, ⟨26209, 12097, 5⟩, ⟨26267, 5, 7⟩, ⟨26387, 5, 7⟩, ⟨26407, 3,
   3⟩, ⟨26431, 3, 3⟩, ⟨26489, 241, 5⟩, ⟨26539, 27701, 73⟩, ⟨26573, 3, 3⟩, ⟨26597, 3, 3⟩, ⟨26627,
   5, 7⟩, ⟨26759, 3, 3⟩, ⟨26783, 3, 3⟩]

private theorem midPage06_checked : midPage06.all midRowCheck = true := by decide +kernel

private def midPage07 : List ChainRow :=
  [⟨26801, 97, 23⟩, ⟨26879, 3, 3⟩, ⟨26921, 241, 3150233⟩, ⟨27011, 19872623, 7⟩, ⟨27017, 241, 0⟩,
   ⟨27059, 37, 7⟩, ⟨27067, 5, 73⟩, ⟨27271, 3, 3⟩, ⟨27281, 97, 87407⟩, ⟨27361, 8641, 223⟩,
   ⟨27409, 577, 5⟩, ⟨27449, 241, 5⟩, ⟨27527, 3, 3⟩, ⟨27529, 433, 5⟩, ⟨27541, 3, 3⟩, ⟨27647, 3,
   3⟩, ⟨27673, 433, 59⟩, ⟨27689, 241, 5⟩, ⟨27847, 3, 3⟩, ⟨28109, 3, 3⟩, ⟨28111, 3, 3⟩, ⟨28201,
   433, 67⟩, ⟨28283, 37, 7⟩, ⟨28351, 3, 3⟩, ⟨28387, 5, 57457⟩]

private theorem midPage07_checked : midPage07.all midRowCheck = true := by decide +kernel

private def midPage08 : List ChainRow :=
  [⟨28517, 3, 3⟩, ⟨28547, 5, 7⟩, ⟨28579, 37, 73⟩, ⟨28607, 3, 3⟩, ⟨28627, 5, 73⟩, ⟨28649, 241,
   5⟩, ⟨28711, 3, 3⟩, ⟨28771, 7001, 73⟩, ⟨28789, 3, 3⟩, ⟨28793, 241, 212633⟩, ⟨28817, 97, 929⟩,
   ⟨28837, 3, 3⟩, ⟨28843, 778391, 73⟩, ⟨28901, 3, 3⟩, ⟨28921, 433, 23⟩, ⟨28949, 3, 3⟩, ⟨28961,
   193, 2381⟩, ⟨29027, 5, 7⟩, ⟨29129, 241, 5⟩, ⟨29147, 5, 7⟩, ⟨29153, 193, 59⟩, ⟨29179, 0,
   262657⟩, ⟨29209, 433, 5⟩, ⟨29333, 3, 3⟩, ⟨29383, 3, 3⟩]

private theorem midPage08_checked : midPage08.all midRowCheck = true := by decide +kernel

private def midPage09 : List ChainRow :=
  [⟨29387, 5, 7⟩, ⟨29663, 3, 3⟩, ⟨29671, 3, 3⟩, ⟨29921, 193, 991⟩, ⟨29983, 3, 3⟩, ⟨30047, 3, 3⟩,
   ⟨30071, 3, 3⟩, ⟨30097, 17515873, 1907⟩, ⟨30137, 241, 4423⟩, ⟨30319, 3, 3⟩, ⟨30469, 3, 3⟩,
   ⟨30493, 3, 3⟩, ⟨30497, 193, 23⟩, ⟨30593, 769, 23⟩, ⟨30643, 67, 73⟩, ⟨30661, 3, 3⟩, ⟨30713,
   241, 10343⟩, ⟨30773, 3, 3⟩, ⟨30859, 0, 73⟩, ⟨30881, 193, 157⟩, ⟨30911, 3, 3⟩, ⟨30931, 82031,
   73⟩, ⟨30971, 463, 7⟩, ⟨30977, 9850369, 59239⟩, ⟨31063, 3, 3⟩]

private theorem midPage09_checked : midPage09.all midRowCheck = true := by decide +kernel

private def midPage10 : List ChainRow :=
  [⟨31079, 3, 3⟩, ⟨31153, 577, 59⟩, ⟨31159, 3, 3⟩, ⟨31193, 241, 103⟩, ⟨31231, 3, 3⟩, ⟨31267, 5,
   487⟩, ⟨31321, 1297, 0⟩, ⟨31327, 3, 3⟩, ⟨31337, 241, 0⟩, ⟨31391, 3, 3⟩, ⟨31393, 0, 0⟩, ⟨31469,
   3, 3⟩, ⟨31511, 3, 3⟩, ⟨31513, 433, 8677⟩, ⟨31573, 3, 3⟩, ⟨31601, 97, 103⟩, ⟨31607, 3, 3⟩,
   ⟨31627, 5, 262657⟩, ⟨31667, 5, 7⟩, ⟨31721, 241, 0⟩, ⟨31729, 577, 5⟩, ⟨31799, 3, 3⟩, ⟨32003,
   1907, 7⟩, ⟨32029, 3, 3⟩, ⟨32057, 241, 661⟩]

private theorem midPage10_checked : midPage10.all midRowCheck = true := by decide +kernel

private def midPage11 : List ChainRow :=
  [⟨32063, 3, 3⟩, ⟨32089, 433, 5⟩, ⟨32141, 3, 3⟩, ⟨32191, 3, 3⟩, ⟨32251, 37, 73⟩, ⟨32303, 3, 3⟩,
   ⟨32359, 3, 3⟩, ⟨32363, 10253, 7⟩, ⟨32423, 3, 3⟩, ⟨32467, 5, 73⟩, ⟨32497, 577, 496343⟩,
   ⟨32533, 3, 3⟩, ⟨32561, 97, 0⟩, ⟨32603, 37, 7⟩, ⟨32611, 37, 73⟩, ⟨32713, 433, 0⟩, ⟨32797, 3,
   3⟩, ⟨32843, 0, 7⟩, ⟨32933, 3, 3⟩, ⟨32957, 3, 3⟩, ⟨32987, 5, 7⟩, ⟨33013, 3, 3⟩, ⟨33049,
   139969, 5⟩, ⟨33071, 3, 3⟩, ⟨33161, 241, 0⟩]

private theorem midPage11_checked : midPage11.all midRowCheck = true := by decide +kernel

private def midPage12 : List ChainRow :=
  [⟨33329, 97, 5⟩, ⟨33391, 3, 3⟩, ⟨33457, 577, 929⟩, ⟨33529, 433, 5⟩, ⟨33547, 5, 73⟩, ⟨33587, 5,
   7⟩, ⟨33599, 3, 3⟩, ⟨33601, 3457, 2377⟩, ⟨33613, 3, 3⟩, ⟨33623, 3, 3⟩, ⟨33637, 3, 3⟩, ⟨33641,
   241, 103⟩, ⟨33739, 4337, 73⟩, ⟨33751, 3, 3⟩, ⟨33791, 3, 3⟩, ⟨33827, 5, 7⟩, ⟨33851, 59, 7⟩,
   ⟨33889, 1153, 5⟩, ⟨33923, 317, 7⟩, ⟨33937, 577, 23⟩, ⟨33941, 3, 3⟩, ⟨34019, 5479, 7⟩, ⟨34031,
   3, 3⟩, ⟨34123, 37, 73⟩, ⟨34127, 3, 3⟩]

private theorem midPage12_checked : midPage12.all midRowCheck = true := by decide +kernel

private def midPage13 : List ChainRow :=
  [⟨34157, 3, 3⟩, ⟨34159, 3, 3⟩, ⟨34171, 0, 73⟩, ⟨34231, 3, 3⟩, ⟨34267, 5, 73⟩, ⟨34273, 12097,
   67⟩, ⟨34429, 3, 3⟩, ⟨34511, 3, 3⟩, ⟨34589, 3, 3⟩, ⟨34631, 3, 3⟩, ⟨34651, 126041, 271⟩,
   ⟨34739, 71, 7⟩, ⟨34757, 3, 3⟩, ⟨34759, 3, 3⟩, ⟨34763, 37, 7⟩, ⟨34807, 3, 3⟩, ⟨34819, 0, 73⟩,
   ⟨34883, 163, 7⟩, ⟨34939, 0, 2593⟩, ⟨34961, 97, 2161⟩, ⟨35023, 3, 3⟩, ⟨35069, 3, 3⟩, ⟨35111,
   3, 3⟩, ⟨35149, 3, 3⟩, ⟨35171, 3677, 7⟩]

private theorem midPage13_checked : midPage13.all midRowCheck = true := by decide +kernel

private def midPage14 : List ChainRow :=
  [⟨35221, 3, 3⟩, ⟨35323, 5119, 73⟩, ⟨35381, 3, 3⟩, ⟨35393, 8645761, 587⟩, ⟨35423, 3, 3⟩,
   ⟨35531, 163, 7⟩, ⟨35533, 3, 3⟩, ⟨35573, 3, 3⟩, ⟨35591, 3, 3⟩, ⟨35603, 0, 7⟩, ⟨35753, 241,
   563447⟩, ⟨35771, 37, 7⟩, ⟨35797, 3, 3⟩, ⟨35879, 3, 3⟩, ⟨35911, 3, 3⟩, ⟨36011, 1367, 7⟩,
   ⟨36013, 3, 3⟩, ⟨36097, 18433, 21319⟩, ⟨36109, 3, 3⟩, ⟨36137, 241, 23⟩, ⟨36191, 3, 3⟩, ⟨36217,
   0, 23⟩, ⟨36263, 3, 3⟩, ⟨36293, 3, 3⟩, ⟨36307, 5, 262657⟩]

private theorem midPage14_checked : midPage14.all midRowCheck = true := by decide +kernel

private def midPage15 : List ChainRow :=
  [⟨36353, 0, 5801⟩, ⟨36451, 67, 21871⟩, ⟨36493, 3, 3⟩, ⟨36527, 3, 3⟩, ⟨36551, 3, 3⟩, ⟨36563,
   37, 7⟩, ⟨36607, 3, 3⟩, ⟨36637, 3, 3⟩, ⟨36653, 3, 3⟩, ⟨36677, 3, 3⟩, ⟨36691, 169843, 73⟩,
   ⟨36781, 3, 3⟩, ⟨36791, 3, 3⟩, ⟨36793, 2081377, 797⟩, ⟨36857, 241, 906541⟩, ⟨36871, 3, 3⟩,
   ⟨36887, 3, 3⟩, ⟨36899, 2415689, 7⟩, ⟨36919, 3, 3⟩, ⟨36931, 37, 73⟩, ⟨36979, 67, 73⟩, ⟨36997,
   3, 3⟩, ⟨37013, 3, 3⟩, ⟨37049, 241, 5⟩, ⟨37097, 241, 23⟩]

private theorem midPage15_checked : midPage15.all midRowCheck = true := by decide +kernel

private def midPage16 : List ChainRow :=
  [⟨37159, 3, 3⟩, ⟨37217, 193, 3547⟩, ⟨37243, 59, 262657⟩, ⟨37253, 3, 3⟩, ⟨37309, 3, 3⟩, ⟨37337,
   241, 661⟩, ⟨37369, 1297, 5⟩, ⟨37379, 7573, 7⟩, ⟨37397, 3, 3⟩, ⟨37463, 3, 3⟩, ⟨37489, 577, 5⟩,
   ⟨37619, 0, 7⟩, ⟨37693, 3, 3⟩, ⟨37799, 3, 3⟩, ⟨37811, 5826533, 7⟩, ⟨37831, 3, 3⟩, ⟨37847, 3,
   3⟩, ⟨37853, 3, 3⟩, ⟨37861, 3, 3⟩, ⟨37951, 3, 3⟩, ⟨37957, 3, 3⟩, ⟨37987, 5, 73⟩, ⟨37993, 433,
   0⟩, ⟨37997, 3, 3⟩, ⟨38201, 241, 59⟩]

private theorem midPage16_checked : midPage16.all midRowCheck = true := by decide +kernel

private def midPage17 : List ChainRow :=
  [⟨38261, 3, 3⟩, ⟨38333, 3, 3⟩, ⟨38371, 37, 73⟩, ⟨38393, 241, 311⟩, ⟨38449, 10369, 5⟩, ⟨38461,
   3, 3⟩, ⟨38629, 3, 3⟩, ⟨38699, 4651, 7⟩, ⟨38723, 37, 7⟩, ⟨38737, 0, 0⟩, ⟨38867, 5, 7⟩, ⟨38921,
   241, 1650331⟩, ⟨38933, 3, 3⟩, ⟨38953, 0, 23⟩, ⟨38971, 881, 271⟩, ⟨38977, 3457, 6805159⟩,
   ⟨38993, 97, 157⟩, ⟨39019, 37, 73⟩, ⟨39023, 3, 3⟩, ⟨39047, 3, 3⟩, ⟨39097, 1297, 157⟩, ⟨39163,
   37, 73⟩, ⟨39191, 3, 3⟩, ⟨39227, 5, 7⟩, ⟨39229, 3, 3⟩]

private theorem midPage17_checked : midPage17.all midRowCheck = true := by decide +kernel

private def midPage18 : List ChainRow :=
  [⟨39239, 3, 3⟩, ⟨39241, 2161, 0⟩, ⟨39317, 3, 3⟩, ⟨39323, 1153, 7⟩, ⟨39371, 37, 7⟩, ⟨39383, 3,
   3⟩, ⟨39419, 59, 7⟩, ⟨39461, 3, 3⟩, ⟨39499, 71, 73⟩, ⟨39509, 3, 3⟩, ⟨39511, 3, 3⟩, ⟨39667, 5,
   73⟩, ⟨39671, 3, 3⟩, ⟨39679, 3, 3⟩, ⟨39761, 97, 103⟩, ⟨39791, 3, 3⟩, ⟨39827, 5, 7⟩, ⟨39829, 3,
   3⟩, ⟨39869, 3, 3⟩, ⟨39883, 37, 73⟩, ⟨39979, 266447, 262657⟩]

private theorem midPage18_checked : midPage18.all midRowCheck = true := by decide +kernel

def midCheckedRows : List ChainRow :=
  midPage00 ++ midPage01 ++ midPage02 ++ midPage03 ++ midPage04 ++ midPage05 ++ midPage06 ++
    midPage07 ++ midPage08 ++ midPage09 ++ midPage10 ++ midPage11 ++ midPage12 ++ midPage13 ++
    midPage14 ++ midPage15 ++ midPage16 ++ midPage17 ++ midPage18

private theorem mid_rows_checked : midCheckedRows.all midRowCheck = true := by
  simp only [midCheckedRows, List.all_append,
    midPage00_checked, midPage01_checked, midPage02_checked, midPage03_checked,
    midPage04_checked, midPage05_checked, midPage06_checked, midPage07_checked,
    midPage08_checked, midPage09_checked, midPage10_checked, midPage11_checked,
    midPage12_checked, midPage13_checked, midPage14_checked, midPage15_checked,
    midPage16_checked, midPage17_checked, midPage18_checked, Bool.and_self]

theorem mid_window_row_check {row : ChainRow} (hr : row ∈ midCheckedRows) (sign : Bool) :
    midBlockCheck row.index sign (if sign then row.positiveDivisor else row.negativeDivisor) = true := by
  have hCheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp mid_rows_checked row hr)
  cases sign
  · exact hCheck.1
  · exact hCheck.2

#print axioms mid_window_row_check

end OMA.Erdos1052Z11NineSophieMidWindowBlockData
