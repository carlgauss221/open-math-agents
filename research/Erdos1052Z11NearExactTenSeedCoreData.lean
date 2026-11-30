import Erdos1052Z11NearExactTenSeedCoreFirstNearData
import Erdos1052Z11NearExactTenSeedCoreFirstFartherData
import Erdos1052Z11NearExactTenSeedCoreSecondNearData
import Erdos1052Z11NearExactTenSeedCoreSecondFartherData

namespace OMA.Erdos1052Z11NearExactTenSeedCore

def nearSeedCoreTree (b c : ℕ) : CoreTree :=
  if b = 57541523965341613 ∧ c = 25364273089539473407 then firstNearTree
  else if b = 57541523965341613 ∧ c = 40509232342592651263 then firstFartherTree
  else if b = 57541523968855453 ∧ c = 25364273089539473407 then secondNearTree
  else if b = 57541523968855453 ∧ c = 40509232342592651263 then secondFartherTree
  else .leaf []

def nearSeedCoreSize (b c : ℕ) : ℕ := (nearSeedCoreTree b c).size

def nearSeedCoreAt (b c i : ℕ) : Option ℕ := (nearSeedCoreTree b c).atIndex i

def nearSeedCoreGapOK (b c i lo hi : ℕ) : Bool := (nearSeedCoreTree b c).gapOK i lo hi

theorem near_seed_core_tree_valid (b c : ℕ) : (nearSeedCoreTree b c).valid coreFloor coreUpper = true := by
  unfold nearSeedCoreTree
  split
  · exact firstNear_tree_valid
  split
  · exact firstFarther_tree_valid
  split
  · exact secondNear_tree_valid
  split
  · exact secondFarther_tree_valid
  · rfl

end OMA.Erdos1052Z11NearExactTenSeedCore
