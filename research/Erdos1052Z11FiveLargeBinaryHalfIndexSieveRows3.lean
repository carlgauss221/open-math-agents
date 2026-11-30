import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel

namespace OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem binary_slice_14_checked : ∃ rows, binarySliceCheck 6217 rows = true := by
  refine ⟨[
    (6217, 69157909), (6221, 151667981), (6229, 24917),
    (6247, 24989), (6257, 125141), (6263, 2707695317),
    (6269, 835106029), (6271, 1956553), (6277, 175757),
    (6317, 126341), (6329, 1949333), (6337, 25349),
    (6343, 25373)], ?_⟩
  decide +kernel

theorem binary_slice_15_checked : ∃ rows, binarySliceCheck 6345 rows = true := by
  refine ⟨[
    (6353, 80403569), (6359, 50873), (6361, 76333),
    (6367, 25469), (6373, 92943833), (6379, 178613),
    (6389, 8637929), (6397, 25589), (6427, 6272753),
    (6449, 1986293), (6451, 490277), (6469, 653420753)], ?_⟩
  decide +kernel

theorem binary_slice_16_checked : ∃ rows, binarySliceCheck 6473 rows = true := by
  refine ⟨[
    (6473, 129461), (6481, 648101), (6491, 51929),
    (6521, 599933), (6547, 26189), (6551, 202347289),
    (6571, 78853), (6577, 26309), (6581, 964485037),
    (6599, 527921)], ?_⟩
  decide +kernel

theorem binary_slice_17_checked : ∃ rows, binarySliceCheck 6601 rows = true := by
  refine ⟨[
    (6607, 1823533), (6637, 3822913), (6653, 638689),
    (6659, 788425601), (6661, 479593), (6673, 26693),
    (6679, 26717), (6689, 4410004189), (6701, 53609),
    (6703, 26813), (6709, 724573)], ?_⟩
  decide +kernel

theorem binary_slice_18_checked : ∃ rows, binarySliceCheck 6729 rows = true := by
  refine ⟨[
    (6737, 93940729), (6761, 24582997), (6763, 81157),
    (6779, 89076061), (6791, 4944119641), (6793, 1086881),
    (6803, 13061761), (6823, 109169), (6827, 54617),
    (6829, 7867009), (6833, 163993), (6841, 820921)], ?_⟩
  decide +kernel

theorem binary_slice_19_checked : ∃ rows, binarySliceCheck 6857 rows = true := by
  refine ⟨[
    (6857, 411421), (6863, 713753), (6869, 30251077),
    (6871, 20695453), (6883, 110129), (6899, 634709),
    (6907, 18423980453), (6911, 21120017), (6917, 747037),
    (6947, 3473501), (6949, 201715573), (6959, 2599604041),
    (6967, 16739304353), (6971, 83653), (6977, 55817),
    (6983, 139661)], ?_⟩
  decide +kernel

theorem binary_slice_20_checked : ∃ rows, binarySliceCheck 6985 rows = true := by
  refine ⟨[
    (6991, 782993), (6997, 335857), (7001, 56009),
    (7013, 392671897), (7019, 148718573), (7027, 28109),
    (7043, 394409), (7057, 28229), (7069, 28277),
    (7079, 481373), (7109, 56873)], ?_⟩
  decide +kernel


end OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
