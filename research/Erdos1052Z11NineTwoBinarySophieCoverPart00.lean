import Erdos1052Z11NearBinarySmallDivisorDataPart00
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 5507
    (.branch 256 3931
      (.branch 128 3209
        (.branch 64 2857
          (.branch 32 2689
            (.branch 16 2617
              (.leaf [2503, 2531, 2539, 2549, 2551, 2579, 2593, 2609])
              (.leaf [2617, 2633, 2647, 2663, 2671, 2677, 2683, 2687]))
            (.branch 16 2767
              (.leaf [2689, 2707, 2711, 2713, 2729, 2731, 2741, 2753])
              (.leaf [2767, 2777, 2791, 2801, 2803, 2819, 2833, 2851])))
          (.branch 32 3037
            (.branch 16 2939
              (.leaf [2857, 2861, 2879, 2887, 2903, 2909, 2917, 2927])
              (.leaf [2939, 2953, 2957, 2963, 2969, 2999, 3001, 3023]))
            (.branch 16 3121
              (.leaf [3037, 3049, 3061, 3067, 3079, 3089, 3109, 3119])
              (.leaf [3121, 3137, 3163, 3167, 3169, 3187, 3191, 3203]))))
        (.branch 64 3547
          (.branch 32 3391
            (.branch 16 3313
              (.leaf [3209, 3221, 3229, 3253, 3259, 3299, 3301, 3307])
              (.leaf [3313, 3319, 3329, 3331, 3343, 3347, 3359, 3371]))
            (.branch 16 3469
              (.leaf [3391, 3407, 3413, 3449, 3457, 3461, 3463, 3467])
              (.leaf [3469, 3491, 3499, 3517, 3527, 3529, 3539, 3541])))
          (.branch 32 3767
            (.branch 16 3637
              (.leaf [3547, 3559, 3581, 3583, 3593, 3607, 3623, 3631])
              (.leaf [3637, 3643, 3659, 3691, 3697, 3709, 3719, 3739]))
            (.branch 16 3851
              (.leaf [3767, 3769, 3779, 3793, 3803, 3821, 3833, 3847])
              (.leaf [3851, 3853, 3877, 3881, 3889, 3907, 3911, 3923])))))
      (.branch 128 4703
        (.branch 64 4297
          (.branch 32 4129
            (.branch 16 4049
              (.leaf [3931, 3943, 3967, 4001, 4003, 4007, 4013, 4027])
              (.leaf [4049, 4051, 4057, 4073, 4079, 4091, 4111, 4127]))
            (.branch 16 4231
              (.leaf [4129, 4133, 4139, 4157, 4159, 4201, 4217, 4219])
              (.leaf [4231, 4253, 4259, 4261, 4271, 4273, 4283, 4289])))
          (.branch 32 4513
            (.branch 16 4423
              (.leaf [4297, 4327, 4337, 4349, 4363, 4391, 4397, 4409])
              (.leaf [4423, 4441, 4447, 4457, 4481, 4483, 4493, 4507]))
            (.branch 16 4621
              (.leaf [4513, 4519, 4523, 4549, 4567, 4583, 4591, 4603])
              (.leaf [4621, 4637, 4639, 4643, 4649, 4673, 4679, 4691]))))
        (.branch 64 5059
          (.branch 32 4919
            (.branch 16 4789
              (.leaf [4703, 4721, 4723, 4729, 4751, 4759, 4783, 4787])
              (.leaf [4789, 4799, 4801, 4817, 4831, 4877, 4889, 4909]))
            (.branch 16 4987
              (.leaf [4919, 4931, 4933, 4937, 4943, 4951, 4969, 4973])
              (.leaf [4987, 4993, 4999, 5003, 5009, 5011, 5039, 5051])))
          (.branch 32 5281
            (.branch 16 5179
              (.leaf [5059, 5087, 5107, 5113, 5119, 5153, 5167, 5171])
              (.leaf [5179, 5189, 5197, 5209, 5231, 5233, 5237, 5273]))
            (.branch 16 5431
              (.leaf [5281, 5297, 5309, 5347, 5351, 5387, 5407, 5417])
              (.leaf [5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503]))))))
    (.branch 256 7109
      (.branch 128 6229
        (.branch 64 5849
          (.branch 32 5669
            (.branch 16 5581
              (.leaf [5507, 5521, 5527, 5531, 5557, 5563, 5569, 5573])
              (.leaf [5581, 5591, 5639, 5647, 5651, 5653, 5657, 5659]))
            (.branch 16 5749
              (.leaf [5669, 5683, 5693, 5701, 5711, 5717, 5737, 5743])
              (.leaf [5749, 5779, 5783, 5791, 5807, 5821, 5839, 5843])))
          (.branch 32 6047
            (.branch 16 5897
              (.leaf [5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881])
              (.leaf [5897, 5923, 5927, 5953, 6007, 6029, 6037, 6043]))
            (.branch 16 6121
              (.leaf [6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113])
              (.leaf [6121, 6131, 6133, 6143, 6151, 6173, 6197, 6203]))))
        (.branch 64 6701
          (.branch 32 6449
            (.branch 16 6343
              (.leaf [6229, 6247, 6257, 6271, 6277, 6317, 6329, 6337])
              (.leaf [6343, 6359, 6361, 6367, 6379, 6389, 6397, 6427]))
            (.branch 16 6577
              (.leaf [6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571])
              (.leaf [6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679])))
          (.branch 32 6883
            (.branch 16 6827
              (.leaf [6701, 6703, 6709, 6761, 6763, 6793, 6803, 6823])
              (.leaf [6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871]))
            (.branch 16 6991
              (.leaf [6883, 6899, 6911, 6917, 6947, 6971, 6977, 6983])
              (.leaf [6991, 6997, 7001, 7027, 7043, 7057, 7069, 7079])))))
      (.branch 128 7919
        (.branch 64 7547
          (.branch 32 7333
            (.branch 16 7207
              (.leaf [7109, 7121, 7127, 7129, 7159, 7177, 7187, 7193])
              (.leaf [7207, 7213, 7237, 7247, 7283, 7297, 7307, 7331]))
            (.branch 16 7459
              (.leaf [7333, 7351, 7369, 7393, 7411, 7417, 7451, 7457])
              (.leaf [7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541])))
          (.branch 32 7703
            (.branch 16 7621
              (.leaf [7547, 7549, 7559, 7573, 7577, 7583, 7589, 7603])
              (.leaf [7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687]))
            (.branch 16 7823
              (.leaf [7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793])
              (.leaf [7823, 7829, 7841, 7853, 7867, 7879, 7883, 7907]))))
        (.branch 64 8293
          (.branch 32 8101
            (.branch 16 8011
              (.leaf [7919, 7927, 7933, 7937, 7951, 7963, 7993, 8009])
              (.leaf [8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093]))
            (.branch 16 8219
              (.leaf [8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209])
              (.leaf [8219, 8233, 8237, 8243, 8263, 8269, 8273, 8287])))
          (.branch 32 8501
            (.branch 16 8389
              (.leaf [8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387])
              (.leaf [8389, 8419, 8423, 8429, 8443, 8447, 8461, 8467]))
            (.branch 16 8609
              (.leaf [8501, 8513, 8521, 8537, 8539, 8563, 8573, 8597])
              (.leaf [8609, 8623, 8627, 8641, 8647, 8669, 8681, 8689]))))))

private def sophie : CoreTree :=
  .branch 90 5689
    (.branch 45 3947
      (.branch 22 3217
        (.branch 11 2897
          (.leaf [2521, 2657, 2659, 2699, 2843])
          (.leaf [2897, 2971, 3011, 3019, 3041, 3083]))
        (.branch 11 3433
          (.leaf [3217, 3251, 3257, 3323, 3361])
          (.leaf [3433, 3571, 3617, 3673, 3761, 3929])))
      (.branch 23 4561
        (.branch 11 4211
          (.leaf [3947, 4019, 4099, 4153, 4177])
          (.leaf [4211, 4241, 4243, 4339, 4451, 4547]))
        (.branch 12 5147
          (.leaf [4561, 4651, 4657, 4793, 5081, 5099])
          (.leaf [5147, 5227, 5323, 5393, 5419, 5641]))))
    (.branch 45 6779
      (.branch 22 6323
        (.branch 11 6011
          (.leaf [5689, 5801, 5827, 5939, 5987])
          (.leaf [6011, 6067, 6163, 6211, 6217, 6299]))
        (.branch 11 6569
          (.leaf [6323, 6353, 6529, 6553, 6563])
          (.leaf [6569, 6619, 6659, 6689, 6691, 6737])))
      (.branch 23 7529
        (.branch 11 7219
          (.leaf [6779, 6907, 6961, 7019, 7211])
          (.leaf [7219, 7243, 7321, 7433, 7489, 7499]))
        (.branch 12 8089
          (.leaf [7529, 7561, 7691, 7699, 7817, 7873])
          (.leaf [8089, 8123, 8171, 8291, 8363, 8377]))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(2521, true, 23), (2657, false, 193), (2659, false, 37), (2699, true, 7),
   (2843, true, 7), (2897, false, 97), (2971, false, 449), (3011, true, 7),
   (3019, false, 37), (3041, true, 23), (3083, true, 7), (3217, true, 23),
   (3251, true, 7), (3257, false, 241), (3323, true, 7), (3361, true, 797),
   (3433, false, 433), (3571, true, 73), (3617, true, 163), (3673, true, 311),
   (3761, false, 97), (3929, true, 5), (3947, false, 5), (4019, true, 7)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(4099, false, 37), (4153, true, 157), (4177, true, 67), (4211, true, 7),
   (4241, true, 59), (4243, false, 37), (4339, true, 262657), (4451, true, 7),
   (4547, false, 5), (4561, true, 59), (4651, true, 73), (4657, false, 577),
   (4793, true, 59), (5081, true, 103), (5099, true, 7), (5147, false, 5),
   (5227, false, 5), (5323, false, 37), (5393, false, 97), (5419, true, 6967),
   (5641, true, 269), (5689, true, 5), (5801, false, 241), (5827, false, 5)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(5939, true, 7), (5987, false, 5), (6011, true, 7), (6067, false, 5),
   (6163, true, 73), (6211, true, 2593), (6217, true, 23), (6299, true, 7),
   (6323, true, 7), (6353, false, 97), (6529, true, 5), (6553, true, 67),
   (6563, true, 7), (6569, true, 5), (6619, false, 37), (6659, true, 7),
   (6689, true, 5), (6691, false, 37), (6737, true, 23), (6779, true, 7),
   (6907, false, 5), (6961, true, 157), (7019, true, 7), (7211, true, 7)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(7219, true, 262657), (7243, true, 73), (7321, false, 433), (7433, false, 241),
   (7489, true, 5), (7499, true, 7), (7529, true, 5), (7561, false, 1297),
   (7691, true, 7), (7699, false, 37), (7817, false, 241), (7873, true, 67),
   (8089, true, 5), (8123, true, 7), (8171, true, 7), (8291, true, 7),
   (8363, true, 7), (8377, true, 379)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private theorem witnessThrough1_checked :
    (witnessRows0 ++ witnessRows1).all sophieWitnessCheck = true :=
  sophie_witnesses_append (left := witnessRows0) (right := witnessRows1)
    witnessRows0_checked witnessRows1_checked

private theorem witnessThrough2_checked :
    (witnessRows0 ++ witnessRows1 ++ witnessRows2).all sophieWitnessCheck = true :=
  sophie_witnesses_append (left := witnessRows0 ++ witnessRows1) (right := witnessRows2)
    witnessThrough1_checked witnessRows2_checked

private theorem witnessThrough3_checked :
    (witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3).all sophieWitnessCheck = true :=
  sophie_witnesses_append (left := witnessRows0 ++ witnessRows1 ++ witnessRows2) (right := witnessRows3)
    witnessThrough2_checked witnessRows3_checked

private def witnesses : List (ℕ × Bool × ℕ) :=
  witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3

private theorem witnesses_checked : witnesses.all sophieWitnessCheck = true :=
  witnessThrough3_checked

private theorem direct_matches : direct.toList = divisorRowsPart00.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart00.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 2503 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 3503 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 4503 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 5503 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 6503 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 7503 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 8503 190 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 2503 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 3503) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 2503 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 4503) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 2503 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 5503) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 2503 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 6503) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 2503 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 7503) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 2503 6190 direct sophie = true :=
  sophie_window_cover_join (middle := 8503) (left := 6000) (right := 190)
    rfl rfl coverThrough5 cover6

theorem sophie_index_case_part00 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 2503 ≤ s) (hHi : s < 8693) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart00) direct_matches sophie_matches
    witnesses_checked coverThrough6 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part00

end OMA.Erdos1052Z11NineTwoBinarySophieCover
