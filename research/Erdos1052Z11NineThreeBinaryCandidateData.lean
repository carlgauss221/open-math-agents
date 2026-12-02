import Erdos1052Z11NineThreeBinaryOldSophieKeyData
import Erdos1052Z11NineThreeBinarySophiePairData
import Erdos1052Z11NineThreeBinaryExtraSophiePairs

namespace OMA.Erdos1052Z11NineThreeBinaryCandidateData

open OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys (oldSophieWitnessKeys)
open OMA.Erdos1052Z11NineThreeBinarySophiePairData (pairedSophieRows pairedSophieIndices)
open OMA.Erdos1052Z11NineThreeBinaryExtraSophiePairs (extraPairedSophieRows)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

private def remainingThreeBinaryIndexList : List ℕ :=
  [2657, 3323, 3433, 4339, 5393, 5689, 5939, 6163, 6211, 6353, 7219, 7489,
   7499, 8929, 8971, 9091, 9257, 9473, 10729, 11617, 12611, 12763, 13033, 13331,
   13339, 13441, 13537, 14401, 14561, 14657, 14699, 15497, 15601, 15641, 15739, 15803,
   16033, 16193, 17683, 18793, 20089, 20123, 20563, 20809, 21577, 21601, 21713, 21817,
   21841, 22153, 22291, 22643, 23297, 23561, 24049, 25097, 25321, 25793, 25801, 25873,
   26041, 26177, 26731, 26993, 27017, 27299, 27793, 29131, 29179, 29611, 30859, 31177,
   31321, 31337, 31393, 31721, 32561, 32713, 32843, 33161, 33203, 34171, 34361, 34819,
   34939, 35281, 35603, 35803, 35963, 36161, 36217, 36353, 37339, 37441, 37619, 37993,
   38737, 38953, 39233, 39241, 40283, 40609, 41113, 41131, 41729, 42257, 42337, 42379,
   42499, 42793, 42961, 43003, 43283, 44257, 44273, 44641, 45433, 46051, 46099, 47017,
   47819, 48073, 48337, 48563, 49193, 49433, 50123, 50131, 50833, 50923, 50993, 51769,
   52361, 52363, 52673, 53161, 53891, 54091, 54193, 54217, 54377, 54539, 54577, 54721,
   55201, 55681, 56401, 56681, 56857, 57059, 57793, 57923, 58049, 58411, 58897, 59113,
   59779, 60337, 60793, 60923, 61001, 61153, 62401, 62873, 62921, 63809, 65497, 65633,
   65777, 65963, 65993, 66169, 66499, 66601, 66923, 67217, 68483, 69001, 69019, 69193,
   69737, 69859, 69931, 70001, 70393, 70451, 70753, 70891, 70913, 73553, 74017, 74891,
   75211, 75793, 76673, 77377, 78643, 78697, 79537, 79561, 79777, 79801, 79811, 79841,
   80713, 80897, 81001, 81883, 81971, 83563, 83737, 84313, 84457, 84737, 85121, 85193,
   85313, 85363, 86011, 86017, 87041, 87473, 87481, 88523, 88681, 88793, 88993, 89417,
   89561, 90481, 90641, 91297, 91411, 91873, 92857, 92921, 93377, 93491, 93889, 94057,
   94273, 94291, 94483, 94961, 95203, 95233, 95339, 95393, 95723, 95803, 96353, 96419,
   96553, 96601, 97379, 97571, 97579, 97777, 99017, 99961, 100297, 100483, 101051, 101449,
   102161, 102563, 102673, 103177, 103553, 103681, 103699, 103969, 104297, 104473, 104513, 104723,
   104779, 105097, 105491, 105601, 106019, 106033, 106129, 106219, 106243, 106417, 106433, 106721]

/-- Half-indices left after both sets of paired Sophie successor exclusions. -/
def remainingThreeBinaryIndices : Finset ℕ := remainingThreeBinaryIndexList.toFinset

private theorem remaining_indices_nodup : remainingThreeBinaryIndexList.Nodup := by
  decide +kernel

private theorem remaining_indices_length : remainingThreeBinaryIndexList.length = 288 := by
  decide +kernel

theorem remaining_three_binary_indices_card : remainingThreeBinaryIndices.card = 288 :=
  (List.toFinset_card_of_nodup remaining_indices_nodup).trans remaining_indices_length

private theorem remaining_indices_bounds_checked :
    remainingThreeBinaryIndexList.all (fun s => decide (2657 ≤ s ∧ s ≤ 106721)) = true := by
  decide +kernel

theorem remaining_three_binary_index_bounds {s : ℕ} (hs : s ∈ remainingThreeBinaryIndices) :
    2657 ≤ s ∧ s ≤ 106721 :=
  of_decide_eq_true (List.all_eq_true.mp remaining_indices_bounds_checked s
    ((List.mem_toFinset (l := remainingThreeBinaryIndexList)).mp hs))

/-- Consume each old key from the head of one of the three sorted lists. -/
private def checkWitnessPartition (old paired extra remaining : List ℕ) : Bool :=
  match old with
  | [] => paired.isEmpty && extra.isEmpty && remaining.isEmpty
  | key :: rest =>
    if paired.head? == some key then checkWitnessPartition rest paired.tail extra remaining
    else if extra.head? == some key then checkWitnessPartition rest paired extra.tail remaining
    else if remaining.head? == some key then checkWitnessPartition rest paired extra remaining.tail
    else false
termination_by structural old

private theorem witness_keys_partition_checked :
    checkWitnessPartition oldSophieWitnessKeys (pairedSophieRows.rows.map Prod.fst)
      (extraPairedSophieRows.map Prod.fst) remainingThreeBinaryIndexList = true := by
  decide +kernel

private theorem mem_of_checked_partition {old paired extra remaining : List ℕ} {s : ℕ}
    (hCheck : checkWitnessPartition old paired extra remaining = true) (hs : s ∈ old) :
    s ∈ paired ∨ s ∈ extra ∨ s ∈ remaining := by
  induction old generalizing paired extra remaining with
  | nil => exact (List.not_mem_nil hs).elim
  | cons key rest ih =>
    simp only [checkWitnessPartition] at hCheck
    split at hCheck
    · rename_i hHead
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inl (List.mem_of_head? (eq_of_beq hHead))
      · exact Or.imp List.mem_of_mem_tail id (ih hCheck hs)
    · split at hCheck
      · rename_i hHead
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Or.inr (Or.inl (List.mem_of_head? (eq_of_beq hHead)))
        · exact Or.imp id (Or.imp List.mem_of_mem_tail id) (ih hCheck hs)
      · split at hCheck
        · rename_i hHead
          rcases List.mem_cons.mp hs with rfl | hs
          · exact Or.inr (Or.inr (List.mem_of_head? (eq_of_beq hHead)))
          · exact Or.imp id (Or.imp id List.mem_of_mem_tail) (ih hCheck hs)
        · contradiction

private theorem partition_of_key_check {s : ℕ} {old remaining : List ℕ}
    {paired extra : List (ℕ × ℕ × ℕ)} {pairedIndices remainingIndices : Finset ℕ}
    (hPaired : pairedIndices = (paired.map Prod.fst).toFinset)
    (hRemaining : remainingIndices = remaining.toFinset)
    (hCheck : checkWitnessPartition old (paired.map Prod.fst) (extra.map Prod.fst) remaining = true)
    (h : s ∈ old) :
    s ∈ pairedIndices ∨ (∃ rMinus rPlus, (s, rMinus, rPlus) ∈ extra) ∨ s ∈ remainingIndices := by
  subst pairedIndices
  subst remainingIndices
  rcases mem_of_checked_partition hCheck h with hPair | hExtra | hRest
  · exact Or.inl (List.mem_toFinset.mpr hPair)
  · obtain ⟨⟨i, rMinus, rPlus⟩, hRow, rfl⟩ := List.mem_map.mp hExtra
    exact Or.inr (Or.inl ⟨rMinus, rPlus, hRow⟩)
  · exact Or.inr (Or.inr (List.mem_toFinset.mpr hRest))

/-- Every previously covered witness key lies in one of the three checked lists. -/
theorem old_sophie_witness_index_partition {s : ℕ} (h : s ∈ oldSophieWitnessKeys) :
    s ∈ pairedSophieIndices ∨ (∃ rMinus rPlus, (s, rMinus, rPlus) ∈ extraPairedSophieRows) ∨
      s ∈ remainingThreeBinaryIndices :=
  partition_of_key_check (old := oldSophieWitnessKeys) (paired := pairedSophieRows.rows)
    (extra := extraPairedSophieRows) (remaining := remainingThreeBinaryIndexList)
    (pairedIndices := pairedSophieIndices) (remainingIndices := remainingThreeBinaryIndices)
    rfl rfl witness_keys_partition_checked h

#print axioms remaining_three_binary_indices_card
#print axioms remaining_three_binary_index_bounds
#print axioms old_sophie_witness_index_partition

end OMA.Erdos1052Z11NineThreeBinaryCandidateData
