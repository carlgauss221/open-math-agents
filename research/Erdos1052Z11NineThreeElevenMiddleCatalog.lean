import Erdos1052Z11NineThreeElevenMiddleRows
import Erdos1052Z11NineExtendedBinaryRemainingWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeElevenMiddleRows

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexRange mem_near_binary_prime_index_range)
open OMA.Erdos1052Z11NearNineBinarySmallDivisorExclusions (excludedNearBinaryHalfIndices)
open OMA.Erdos1052Z11NineExtendedBinaryDivisorData (extendedBinaryIndices extendedBinaryRows
  extendedBinaryRowsPart00)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (extendedBinaryCandidates)
open OMA.Erdos1052Z11NearBinarySmallDivisorData
  (nearBinarySmallDivisorRows divisorRowsPart00 divisorRowsPart01)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open private nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsLeftLeft
  nearBinarySmallDivisorRowsLeftLeftRight from Erdos1052Z11NearBinarySmallDivisorData
open private block_2503_40939 from Erdos1052Z11NineExtendedBinaryDivisorData

set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 28000000

private def inMiddleBand (u : ℕ) : Bool := decide (5136 ≤ u ∧ u ≤ 9822)

private def oldMiddle : List ℕ :=
  [5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5273, 5281, 5297, 5309, 5347, 5351,
   5387, 5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531, 5557,
   5563, 5569, 5573, 5581, 5591, 5639, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5693, 5701, 5711,
   5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843, 5849, 5851, 5857, 5861, 5867,
   5869, 5879, 5881, 5897, 5923, 5927, 5953, 6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089,
   6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6173, 6197, 6203, 6229, 6247, 6257, 6271, 6277,
   6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6397, 6427, 6449, 6451, 6473, 6481, 6491,
   6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709, 6761, 6763,
   6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6911, 6917, 6947,
   6971, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7159,
   7177, 7187, 7193, 7207, 7213, 7237, 7247, 7283, 7297, 7307, 7331, 7333, 7351, 7369, 7393, 7411,
   7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7573, 7577,
   7583, 7589, 7603, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741,
   7753, 7789, 7793, 7823, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951,
   7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161,
   8167, 8179, 8209, 8219, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329,
   8353, 8369, 8387, 8389, 8419, 8423, 8429, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8537, 8539,
   8563, 8573, 8597, 8609, 8623, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731,
   8737, 8741, 8747, 8753, 8779, 8807, 8819, 8849, 8863, 8867, 8887, 8893, 8941, 8963, 8969, 8999,
   9001, 9007, 9011, 9013, 9043, 9059, 9067, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181,
   9187, 9203, 9209, 9241, 9281, 9283, 9293, 9311, 9319, 9323, 9341, 9349, 9371, 9377, 9391, 9397,
   9421, 9431, 9433, 9461, 9463, 9467, 9479, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9623, 9629,
   9643, 9649, 9679, 9689, 9719, 9721, 9733, 9739, 9749, 9767, 9787, 9791, 9803, 9811]

private def extraMiddle : List ℕ :=
  [5303, 5393, 5413, 5437, 5519, 5641, 5689, 5741, 5903, 5987, 6211, 6217, 6221, 6269, 6353, 6373,
   6469, 6551, 6581, 6659, 6737, 6779, 6949, 7013, 7019, 7253, 7489, 7757, 7759, 7877, 7949, 8123,
   8291, 8363, 8599, 8629, 8663, 8761, 8783, 8861, 8971, 9029, 9091, 9257, 9413, 9491, 9619, 9743]

private theorem old_middle_checked :
    (divisorRowsPart00.indices ++ divisorRowsPart01.indices).filter inMiddleBand = oldMiddle := by
  decide +kernel

private theorem extra_middle_checked :
    extendedBinaryRowsPart00.indices.filter inMiddleBand = extraMiddle := by
  decide +kernel

private theorem indices_append {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (A : DivisorBlock lo mid m check) (B : DivisorBlock mid hi n check)
    (hLo : lo ≤ mid) (hHi : mid ≤ hi) :
    (A.append B hLo hHi).indices = A.indices ++ B.indices := by
  simp only [DivisorBlock.indices, DivisorBlock.append, List.map_append]

private theorem mem_old_of_middle {u : ℕ} (h : u ∈ oldMiddle) :
    u ∈ excludedNearBinaryHalfIndices := by
  have hLocal := (List.mem_filter.mp (old_middle_checked.symm ▸ h)).1
  unfold excludedNearBinaryHalfIndices nearBinarySmallDivisorRows nearBinarySmallDivisorRowsLeft
    nearBinarySmallDivisorRowsLeftLeft nearBinarySmallDivisorRowsLeftLeftRight
  simp only [indices_append, List.mem_append]
  rcases List.mem_append.mp hLocal with h0 | h1
  · exact Or.inl (Or.inl (Or.inl h0))
  · exact Or.inl (Or.inl (Or.inr (Or.inl h1)))

private theorem mem_extra_of_middle {u : ℕ} (h : u ∈ extraMiddle) :
    u ∈ extendedBinaryIndices := by
  have hLocal := (List.mem_filter.mp (extra_middle_checked.symm ▸ h)).1
  unfold extendedBinaryIndices
  apply List.mem_toFinset.mpr
  unfold extendedBinaryRows block_2503_40939
  simp only [indices_append, List.mem_append]
  exact Or.inl (Or.inl hLocal)

private def middleAllowed (u : ℕ) : Bool :=
  decide (u % 8 = 1 ∨ u % 8 = 3) && !(oldMiddle ++ extraMiddle).contains u

private theorem middle_band_chunk_00 :
    ((nearBinaryPrimeIndexRange 5136 512).filter middleAllowed).all
      (fun u => middleSophieIndices.contains u) = true := by
  decide +kernel

private theorem middle_band_chunk_01 :
    ((nearBinaryPrimeIndexRange 5648 512).filter middleAllowed).all
      (fun u => middleSophieIndices.contains u) = true := by
  decide +kernel

private theorem middle_band_chunk_02 :
    ((nearBinaryPrimeIndexRange 6160 512).filter middleAllowed).all
      (fun u => middleSophieIndices.contains u) = true := by
  decide +kernel

private theorem middle_band_chunk_03 :
    ((nearBinaryPrimeIndexRange 6672 512).filter middleAllowed).all
      (fun u => middleSophieIndices.contains u) = true := by
  decide +kernel

private theorem middle_band_chunk_04 :
    ((nearBinaryPrimeIndexRange 7184 512).filter middleAllowed).all
      (fun u => middleSophieIndices.contains u) = true := by
  decide +kernel

private theorem middle_band_chunk_05 :
    ((nearBinaryPrimeIndexRange 7696 512).filter middleAllowed).all
      (fun u => middleSophieIndices.contains u) = true := by
  decide +kernel

private theorem middle_band_chunk_06 :
    ((nearBinaryPrimeIndexRange 8208 512).filter middleAllowed).all
      (fun u => middleSophieIndices.contains u) = true := by
  decide +kernel

private theorem middle_band_chunk_07 :
    ((nearBinaryPrimeIndexRange 8720 512).filter middleAllowed).all
      (fun u => middleSophieIndices.contains u) = true := by
  decide +kernel

private theorem middle_band_chunk_08 :
    ((nearBinaryPrimeIndexRange 9232 512).filter middleAllowed).all
      (fun u => middleSophieIndices.contains u) = true := by
  decide +kernel

private theorem middle_band_chunk_09 :
    ((nearBinaryPrimeIndexRange 9744 79).filter middleAllowed).all
      (fun u => middleSophieIndices.contains u) = true := by
  decide +kernel

/-- The extended binary catalog in the middle band and its two residues
is covered by the 52 checked rows. -/
theorem middle_sophie_index_mem {u : ℕ} (hIndex : u ∈ extendedBinaryCandidates)
    (huPrime : u.Prime) (hLo : 5136 ≤ u) (hHi : u ≤ 9822)
    (hMod : u % 8 = 1 ∨ u % 8 = 3) : u ∈ middleSophieIndices := by
  have hParts := Finset.mem_sdiff.mp hIndex
  have hNoOld : u ∉ oldMiddle := fun h =>
    (Finset.mem_sdiff.mp hParts.1).2 (List.mem_toFinset.mpr (mem_old_of_middle h))
  have hNoExtra : u ∉ extraMiddle := fun h => hParts.2 (mem_extra_of_middle h)
  have hPass : middleAllowed u = true := by
    simp [middleAllowed, hMod, List.mem_append, hNoOld, hNoExtra]
  have ofChunk {start length : ℕ}
      (hCheck : ((nearBinaryPrimeIndexRange start length).filter middleAllowed).all
        (fun v => middleSophieIndices.contains v) = true)
      (hLower : start ≤ u) (hUpper : u < start + length) : u ∈ middleSophieIndices := by
    have hInRange := (mem_near_binary_prime_index_range (s := u)
      (start := start) (length := length) (by omega)).mpr ⟨hLower, hUpper, huPrime⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hCheck u
      (List.mem_filter.mpr ⟨hInRange, hPass⟩))
  have hIntervals :
    (5136 ≤ u ∧ u < 5648)
    ∨ (5648 ≤ u ∧ u < 6160)
    ∨ (6160 ≤ u ∧ u < 6672)
    ∨ (6672 ≤ u ∧ u < 7184)
    ∨ (7184 ≤ u ∧ u < 7696)
    ∨ (7696 ≤ u ∧ u < 8208)
    ∨ (8208 ≤ u ∧ u < 8720)
    ∨ (8720 ≤ u ∧ u < 9232)
    ∨ (9232 ≤ u ∧ u < 9744)
    ∨ (9744 ≤ u ∧ u < 9823) := by omega
  rcases hIntervals with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact ofChunk middle_band_chunk_00 h0.1 h0.2
  · exact ofChunk middle_band_chunk_01 h1.1 h1.2
  · exact ofChunk middle_band_chunk_02 h2.1 h2.2
  · exact ofChunk middle_band_chunk_03 h3.1 h3.2
  · exact ofChunk middle_band_chunk_04 h4.1 h4.2
  · exact ofChunk middle_band_chunk_05 h5.1 h5.2
  · exact ofChunk middle_band_chunk_06 h6.1 h6.2
  · exact ofChunk middle_band_chunk_07 h7.1 h7.2
  · exact ofChunk middle_band_chunk_08 h8.1 h8.2
  · exact ofChunk middle_band_chunk_09 h9.1 h9.2

#print axioms middle_sophie_index_mem

end OMA.Erdos1052Z11NineThreeElevenMiddleRows
