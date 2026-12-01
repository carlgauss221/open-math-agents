import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageData
import Erdos1052Z11FastPrimeCheck20538

namespace OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck)

set_option maxRecDepth 26000
set_option maxHeartbeats 0

private def covered (t : ℕ) : Bool := witnessTree.contains t || survivorTree.contains t

private def excludedUpperTree : CoreTree :=
  .branch 1210 9419
  (
    .branch 605 4987
    (
      .branch 302 3137
      (
        .branch 151 2243
        (
          .branch 75 1787
          (
            .branch 37 1567
            (
              .branch 18 1481
              (
                .leaf [1399, 1409, 1423, 1427, 1429, 1433, 1439, 1451, 1453]
              )
              (
                .leaf [1481, 1483, 1489, 1493, 1523, 1531, 1543, 1549, 1553]
              )
            )
            (
              .branch 19 1667
              (
                .leaf [1567, 1571, 1579, 1609, 1619, 1627, 1637, 1657, 1663]
              )
              (
                .leaf [1667, 1693, 1697, 1721, 1723, 1741, 1753, 1759, 1777, 1783]
              )
            )
          )
          (
            .branch 38 2017
            (
              .branch 19 1907
              (
                .leaf [1787, 1789, 1811, 1823, 1831, 1847, 1871, 1877, 1879]
              )
              (
                .leaf [1907, 1913, 1933, 1973, 1979, 1987, 1993, 1999, 2003, 2011]
              )
            )
            (
              .branch 19 2111
              (
                .leaf [2017, 2027, 2029, 2063, 2069, 2081, 2083, 2087, 2099]
              )
              (
                .leaf [2111, 2113, 2129, 2131, 2143, 2153, 2213, 2221, 2237, 2239]
              )
            )
          )
        )
        (
          .branch 76 2689
          (
            .branch 38 2411
            (
              .branch 19 2339
              (
                .leaf [2243, 2251, 2267, 2273, 2281, 2287, 2293, 2309, 2311]
              )
              (
                .leaf [2339, 2341, 2347, 2351, 2357, 2377, 2381, 2383, 2393, 2399]
              )
            )
            (
              .branch 19 2551
              (
                .leaf [2411, 2423, 2437, 2441, 2447, 2459, 2467, 2531, 2543]
              )
              (
                .leaf [2551, 2579, 2591, 2593, 2647, 2659, 2663, 2677, 2683, 2687]
              )
            )
          )
          (
            .branch 38 2903
            (
              .branch 19 2749
              (
                .leaf [2689, 2693, 2699, 2711, 2713, 2719, 2729, 2731, 2741]
              )
              (
                .leaf [2749, 2753, 2777, 2789, 2791, 2801, 2819, 2833, 2861, 2887]
              )
            )
            (
              .branch 19 3019
              (
                .leaf [2903, 2909, 2927, 2953, 2957, 2963, 2969, 3001, 3011]
              )
              (
                .leaf [3019, 3023, 3037, 3041, 3067, 3083, 3089, 3109, 3119, 3121]
              )
            )
          )
        )
      )
      (
        .branch 151 4021
        (
          .branch 75 3617
          (
            .branch 37 3371
            (
              .branch 18 3259
              (
                .leaf [3137, 3167, 3187, 3203, 3209, 3217, 3229, 3251, 3257]
              )
              (
                .leaf [3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3361]
              )
            )
            (
              .branch 19 3511
              (
                .leaf [3371, 3389, 3407, 3413, 3457, 3467, 3469, 3491, 3499]
              )
              (
                .leaf [3511, 3533, 3539, 3541, 3547, 3559, 3581, 3583, 3607, 3613]
              )
            )
          )
          (
            .branch 38 3847
            (
              .branch 19 3709
              (
                .leaf [3617, 3623, 3631, 3637, 3643, 3677, 3691, 3697, 3701]
              )
              (
                .leaf [3709, 3719, 3733, 3739, 3769, 3793, 3797, 3803, 3821, 3823]
              )
            )
            (
              .branch 19 3917
              (
                .leaf [3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911]
              )
              (
                .leaf [3917, 3929, 3943, 3967, 3989, 4001, 4003, 4007, 4013, 4019]
              )
            )
          )
        )
        (
          .branch 76 4583
          (
            .branch 38 4283
            (
              .branch 19 4133
              (
                .leaf [4021, 4027, 4049, 4051, 4057, 4073, 4091, 4099, 4127]
              )
              (
                .leaf [4133, 4139, 4153, 4211, 4241, 4243, 4259, 4261, 4271, 4273]
              )
            )
            (
              .branch 19 4463
              (
                .leaf [4283, 4297, 4349, 4373, 4397, 4409, 4423, 4447, 4457]
              )
              (
                .leaf [4463, 4493, 4507, 4513, 4517, 4523, 4547, 4549, 4561, 4567]
              )
            )
          )
          (
            .branch 38 4799
            (
              .branch 19 4673
              (
                .leaf [4583, 4591, 4597, 4603, 4621, 4643, 4649, 4651, 4663]
              )
              (
                .leaf [4673, 4679, 4691, 4703, 4721, 4729, 4733, 4759, 4783, 4789]
              )
            )
            (
              .branch 19 4909
              (
                .leaf [4799, 4801, 4813, 4817, 4861, 4871, 4877, 4889, 4903]
              )
              (
                .leaf [4909, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4969, 4973]
              )
            )
          )
        )
      )
    )
    (
      .branch 303 7211
      (
        .branch 151 5981
        (
          .branch 75 5501
          (
            .branch 37 5273
            (
              .branch 18 5107
              (
                .leaf [4987, 4993, 4999, 5003, 5011, 5023, 5039, 5051, 5087]
              )
              (
                .leaf [5107, 5113, 5119, 5147, 5167, 5197, 5231, 5237, 5261]
              )
            )
            (
              .branch 19 5417
              (
                .leaf [5273, 5281, 5323, 5347, 5351, 5381, 5387, 5407, 5413]
              )
              (
                .leaf [5417, 5419, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483]
              )
            )
          )
          (
            .branch 38 5741
            (
              .branch 19 5591
              (
                .leaf [5501, 5503, 5507, 5527, 5531, 5563, 5569, 5573, 5581]
              )
              (
                .leaf [5591, 5623, 5647, 5653, 5659, 5669, 5683, 5689, 5693, 5717]
              )
            )
            (
              .branch 19 5849
              (
                .leaf [5741, 5743, 5749, 5779, 5783, 5791, 5813, 5827, 5843]
              )
              (
                .leaf [5849, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953]
              )
            )
          )
        )
        (
          .branch 76 6577
          (
            .branch 38 6257
            (
              .branch 19 6113
              (
                .leaf [5981, 5987, 6007, 6037, 6047, 6053, 6079, 6089, 6101]
              )
              (
                .leaf [6113, 6121, 6131, 6143, 6197, 6211, 6217, 6221, 6229, 6247]
              )
            )
            (
              .branch 19 6359
              (
                .leaf [6257, 6269, 6277, 6299, 6317, 6323, 6329, 6343, 6353]
              )
              (
                .leaf [6359, 6367, 6373, 6421, 6449, 6469, 6473, 6521, 6569, 6571]
              )
            )
          )
          (
            .branch 38 6871
            (
              .branch 19 6719
              (
                .leaf [6577, 6619, 6653, 6659, 6661, 6673, 6679, 6701, 6703]
              )
              (
                .leaf [6719, 6737, 6761, 6779, 6781, 6829, 6833, 6841, 6857, 6863]
              )
            )
            (
              .branch 19 7057
              (
                .leaf [6871, 6899, 6949, 6959, 6961, 6977, 6997, 7013, 7027]
              )
              (
                .leaf [7057, 7069, 7079, 7103, 7109, 7121, 7129, 7151, 7177, 7193]
              )
            )
          )
        )
      )
      (
        .branch 152 8311
        (
          .branch 76 7691
          (
            .branch 38 7523
            (
              .branch 19 7333
              (
                .leaf [7211, 7219, 7229, 7237, 7243, 7253, 7297, 7307, 7331]
              )
              (
                .leaf [7333, 7417, 7433, 7457, 7459, 7477, 7481, 7489, 7507, 7517]
              )
            )
            (
              .branch 19 7591
              (
                .leaf [7523, 7529, 7537, 7547, 7549, 7561, 7573, 7577, 7589]
              )
              (
                .leaf [7591, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687]
              )
            )
          )
          (
            .branch 38 8011
            (
              .branch 19 7853
              (
                .leaf [7691, 7699, 7703, 7717, 7753, 7757, 7817, 7823, 7829]
              )
              (
                .leaf [7853, 7867, 7873, 7879, 7927, 7933, 7937, 7951, 7993, 8009]
              )
            )
            (
              .branch 19 8167
              (
                .leaf [8011, 8017, 8059, 8069, 8081, 8087, 8101, 8117, 8161]
              )
              (
                .leaf [8167, 8171, 8191, 8209, 8233, 8243, 8263, 8273, 8287, 8297]
              )
            )
          )
        )
        (
          .branch 76 8867
          (
            .branch 38 8641
            (
              .branch 19 8527
              (
                .leaf [8311, 8353, 8363, 8423, 8429, 8431, 8443, 8467, 8501]
              )
              (
                .leaf [8527, 8537, 8539, 8563, 8573, 8581, 8599, 8609, 8623, 8627]
              )
            )
            (
              .branch 19 8731
              (
                .leaf [8641, 8647, 8663, 8669, 8677, 8681, 8689, 8713, 8719]
              )
              (
                .leaf [8731, 8737, 8741, 8761, 8803, 8807, 8819, 8837, 8839, 8849]
              )
            )
          )
          (
            .branch 38 9157
            (
              .branch 19 9007
              (
                .leaf [8867, 8893, 8929, 8933, 8941, 8963, 8971, 8999, 9001]
              )
              (
                .leaf [9007, 9011, 9013, 9029, 9041, 9043, 9067, 9091, 9109, 9151]
              )
            )
            (
              .branch 19 9277
              (
                .leaf [9157, 9173, 9187, 9199, 9209, 9221, 9227, 9239, 9257]
              )
              (
                .leaf [9277, 9283, 9293, 9319, 9323, 9337, 9349, 9371, 9397, 9413]
              )
            )
          )
        )
      )
    )
  )
  (
    .branch 605 14057
    (
      .branch 302 11519
      (
        .branch 151 10463
        (
          .branch 75 9883
          (
            .branch 37 9613
            (
              .branch 18 9491
              (
                .leaf [9419, 9421, 9433, 9437, 9439, 9461, 9463, 9467, 9473]
              )
              (
                .leaf [9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587]
              )
            )
            (
              .branch 19 9749
              (
                .leaf [9613, 9619, 9623, 9631, 9649, 9689, 9733, 9739, 9743]
              )
              (
                .leaf [9749, 9767, 9769, 9803, 9811, 9817, 9839, 9851, 9859, 9871]
              )
            )
          )
          (
            .branch 38 10193
            (
              .branch 19 10069
              (
                .leaf [9883, 9887, 9907, 9941, 9949, 9967, 9973, 10007, 10009]
              )
              (
                .leaf [10069, 10091, 10099, 10103, 10111, 10139, 10159, 10169, 10177, 10181]
              )
            )
            (
              .branch 19 10333
              (
                .leaf [10193, 10211, 10253, 10259, 10289, 10301, 10303, 10313, 10321]
              )
              (
                .leaf [10333, 10337, 10357, 10369, 10399, 10429, 10433, 10453, 10457, 10459]
              )
            )
          )
        )
        (
          .branch 76 11047
          (
            .branch 38 10729
            (
              .branch 19 10601
              (
                .leaf [10463, 10487, 10499, 10501, 10513, 10529, 10531, 10567, 10597]
              )
              (
                .leaf [10601, 10607, 10613, 10627, 10631, 10639, 10663, 10687, 10691, 10709]
              )
            )
            (
              .branch 19 10861
              (
                .leaf [10729, 10733, 10753, 10771, 10789, 10799, 10837, 10847, 10853]
              )
              (
                .leaf [10861, 10867, 10889, 10891, 10909, 10939, 10973, 10979, 10993, 11003]
              )
            )
          )
          (
            .branch 38 11273
            (
              .branch 19 11149
              (
                .leaf [11047, 11057, 11059, 11069, 11071, 11083, 11087, 11113, 11119]
              )
              (
                .leaf [11149, 11159, 11161, 11171, 11177, 11197, 11239, 11243, 11251, 11257]
              )
            )
            (
              .branch 19 11393
              (
                .leaf [11273, 11287, 11299, 11311, 11317, 11329, 11351, 11353, 11383]
              )
              (
                .leaf [11393, 11399, 11411, 11437, 11443, 11467, 11471, 11489, 11497, 11503]
              )
            )
          )
        )
      )
      (
        .branch 151 12659
        (
          .branch 75 12101
          (
            .branch 37 11807
            (
              .branch 18 11689
              (
                .leaf [11519, 11527, 11551, 11579, 11587, 11617, 11633, 11677, 11681]
              )
              (
                .leaf [11689, 11699, 11701, 11717, 11719, 11777, 11779, 11789, 11801]
              )
            )
            (
              .branch 19 11939
              (
                .leaf [11807, 11831, 11833, 11863, 11867, 11887, 11923, 11927, 11933]
              )
              (
                .leaf [11939, 11959, 11971, 11981, 12007, 12011, 12037, 12041, 12049, 12073]
              )
            )
          )
          (
            .branch 38 12377
            (
              .branch 19 12227
              (
                .leaf [12101, 12109, 12113, 12119, 12149, 12157, 12161, 12197, 12203]
              )
              (
                .leaf [12227, 12241, 12251, 12253, 12263, 12281, 12289, 12329, 12343, 12373]
              )
            )
            (
              .branch 19 12517
              (
                .leaf [12377, 12379, 12391, 12409, 12433, 12437, 12457, 12491, 12511]
              )
              (
                .leaf [12517, 12541, 12553, 12577, 12583, 12601, 12613, 12619, 12637, 12653]
              )
            )
          )
        )
        (
          .branch 76 13331
          (
            .branch 38 12983
            (
              .branch 19 12829
              (
                .leaf [12659, 12671, 12689, 12697, 12739, 12743, 12799, 12821, 12823]
              )
              (
                .leaf [12829, 12853, 12893, 12907, 12917, 12919, 12941, 12959, 12973, 12979]
              )
            )
            (
              .branch 19 13127
              (
                .leaf [12983, 13001, 13003, 13007, 13009, 13033, 13037, 13049, 13103]
              )
              (
                .leaf [13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13219, 13229]
              )
            )
          )
          (
            .branch 38 13721
            (
              .branch 19 13513
              (
                .leaf [13331, 13367, 13381, 13399, 13411, 13421, 13477, 13487, 13499]
              )
              (
                .leaf [13513, 13523, 13537, 13567, 13591, 13679, 13687, 13691, 13697, 13711]
              )
            )
            (
              .branch 19 13841
              (
                .leaf [13721, 13723, 13729, 13751, 13759, 13763, 13799, 13829, 13831]
              )
              (
                .leaf [13841, 13873, 13879, 13901, 13903, 13907, 13933, 13997, 13999, 14011]
              )
            )
          )
        )
      )
    )
    (
      .branch 303 16657
      (
        .branch 151 15331
        (
          .branch 75 14699
          (
            .branch 37 14419
            (
              .branch 18 14249
              (
                .leaf [14057, 14071, 14081, 14083, 14087, 14149, 14153, 14207, 14221]
              )
              (
                .leaf [14249, 14251, 14293, 14303, 14323, 14341, 14347, 14387, 14411]
              )
            )
            (
              .branch 19 14557
              (
                .leaf [14419, 14423, 14437, 14479, 14503, 14519, 14533, 14549, 14551]
              )
              (
                .leaf [14557, 14563, 14593, 14627, 14629, 14633, 14639, 14653, 14657, 14669]
              )
            )
          )
          (
            .branch 38 15061
            (
              .branch 19 14831
              (
                .leaf [14699, 14723, 14731, 14737, 14741, 14747, 14767, 14771, 14821]
              )
              (
                .leaf [14831, 14851, 14879, 14891, 14923, 14929, 14939, 14951, 15017, 15053]
              )
            )
            (
              .branch 19 15193
              (
                .leaf [15061, 15073, 15077, 15083, 15091, 15107, 15131, 15161, 15187]
              )
              (
                .leaf [15193, 15217, 15227, 15241, 15259, 15263, 15269, 15271, 15313, 15329]
              )
            )
          )
        )
        (
          .branch 76 15919
          (
            .branch 38 15641
            (
              .branch 19 15467
              (
                .leaf [15331, 15359, 15361, 15373, 15383, 15413, 15439, 15451, 15461]
              )
              (
                .leaf [15467, 15473, 15493, 15497, 15511, 15581, 15583, 15601, 15619, 15629]
              )
            )
            (
              .branch 19 15749
              (
                .leaf [15641, 15643, 15647, 15649, 15667, 15671, 15683, 15727, 15737]
              )
              (
                .leaf [15749, 15773, 15787, 15791, 15797, 15823, 15877, 15881, 15907, 15913]
              )
            )
          )
          (
            .branch 38 16273
            (
              .branch 19 16063
              (
                .leaf [15919, 15923, 15959, 15971, 15973, 16001, 16033, 16057, 16061]
              )
              (
                .leaf [16063, 16073, 16091, 16097, 16103, 16111, 16187, 16189, 16217, 16229]
              )
            )
            (
              .branch 19 16447
              (
                .leaf [16273, 16301, 16319, 16339, 16363, 16369, 16381, 16421, 16433]
              )
              (
                .leaf [16447, 16453, 16477, 16519, 16567, 16573, 16603, 16607, 16631, 16651]
              )
            )
          )
        )
      )
      (
        .branch 152 18049
        (
          .branch 76 17431
          (
            .branch 38 17099
            (
              .branch 19 16883
              (
                .leaf [16657, 16673, 16691, 16693, 16699, 16703, 16747, 16823, 16871]
              )
              (
                .leaf [16883, 16921, 16937, 16979, 16987, 17011, 17027, 17029, 17033, 17053]
              )
            )
            (
              .branch 19 17231
              (
                .leaf [17099, 17117, 17123, 17137, 17167, 17183, 17189, 17191, 17203]
              )
              (
                .leaf [17231, 17257, 17291, 17293, 17299, 17317, 17333, 17359, 17377, 17387]
              )
            )
          )
          (
            .branch 38 17783
            (
              .branch 19 17599
              (
                .leaf [17431, 17477, 17491, 17497, 17509, 17519, 17539, 17569, 17597]
              )
              (
                .leaf [17599, 17609, 17657, 17659, 17669, 17683, 17707, 17713, 17737, 17747]
              )
            )
            (
              .branch 19 17911
              (
                .leaf [17783, 17789, 17791, 17807, 17851, 17863, 17881, 17891, 17909]
              )
              (
                .leaf [17911, 17923, 17957, 17959, 17977, 17981, 18013, 18041, 18043, 18047]
              )
            )
          )
        )
        (
          .branch 76 18731
          (
            .branch 38 18307
            (
              .branch 19 18149
              (
                .leaf [18049, 18061, 18089, 18119, 18121, 18127, 18131, 18133, 18143]
              )
              (
                .leaf [18149, 18169, 18181, 18199, 18211, 18217, 18223, 18253, 18269, 18289]
              )
            )
            (
              .branch 19 18521
              (
                .leaf [18307, 18313, 18341, 18367, 18397, 18433, 18439, 18443, 18457]
              )
              (
                .leaf [18521, 18523, 18541, 18553, 18593, 18671, 18679, 18701, 18713, 18719]
              )
            )
          )
          (
            .branch 38 19141
            (
              .branch 19 18899
              (
                .leaf [18731, 18743, 18749, 18757, 18773, 18787, 18803, 18859, 18869]
              )
              (
                .leaf [18899, 18913, 18917, 18959, 19037, 19073, 19079, 19087, 19121, 19139]
              )
            )
            (
              .branch 19 19259
              (
                .leaf [19141, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19237]
              )
              (
                .leaf [19259, 19309, 19319, 19379, 19381, 19387, 19421, 19427, 19429, 19433]
              )
            )
          )
        )
      )
    )
  )

private def upperCoverageCheck (t : ℕ) : Bool :=
  !fastPrimeCheck t || (covered t || excludedUpperTree.contains t)

private theorem upper_coverage_1382_2406 :
    (List.range' 1382 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_2406_3430 :
    (List.range' 2406 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_3430_4454 :
    (List.range' 3430 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_4454_5478 :
    (List.range' 4454 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_5478_6502 :
    (List.range' 5478 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_6502_7526 :
    (List.range' 6502 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_7526_8550 :
    (List.range' 7526 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_8550_9574 :
    (List.range' 8550 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_9574_10598 :
    (List.range' 9574 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_10598_11622 :
    (List.range' 10598 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_11622_12646 :
    (List.range' 11622 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_12646_13670 :
    (List.range' 12646 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_13670_14694 :
    (List.range' 13670 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_14694_15718 :
    (List.range' 14694 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_15718_16742 :
    (List.range' 15718 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_16742_17766 :
    (List.range' 16742 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_17766_18790 :
    (List.range' 17766 1024).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_18790_19445 :
    (List.range' 18790 655).all upperCoverageCheck = true := by
  decide +kernel

private theorem upper_coverage_checked {t : ℕ} (hLo : 1382 ≤ t) (hHi : t < 19445) :
    upperCoverageCheck t = true := by
  by_cases hCut2406 : t < 2406
  · exact List.all_eq_true.mp upper_coverage_1382_2406 t
      (List.mem_range'_1.mpr ⟨hLo, by omega⟩)
  by_cases hCut3430 : t < 3430
  · exact List.all_eq_true.mp upper_coverage_2406_3430 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut2406, by omega⟩)
  by_cases hCut4454 : t < 4454
  · exact List.all_eq_true.mp upper_coverage_3430_4454 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut3430, by omega⟩)
  by_cases hCut5478 : t < 5478
  · exact List.all_eq_true.mp upper_coverage_4454_5478 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut4454, by omega⟩)
  by_cases hCut6502 : t < 6502
  · exact List.all_eq_true.mp upper_coverage_5478_6502 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut5478, by omega⟩)
  by_cases hCut7526 : t < 7526
  · exact List.all_eq_true.mp upper_coverage_6502_7526 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut6502, by omega⟩)
  by_cases hCut8550 : t < 8550
  · exact List.all_eq_true.mp upper_coverage_7526_8550 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut7526, by omega⟩)
  by_cases hCut9574 : t < 9574
  · exact List.all_eq_true.mp upper_coverage_8550_9574 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut8550, by omega⟩)
  by_cases hCut10598 : t < 10598
  · exact List.all_eq_true.mp upper_coverage_9574_10598 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut9574, by omega⟩)
  by_cases hCut11622 : t < 11622
  · exact List.all_eq_true.mp upper_coverage_10598_11622 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut10598, by omega⟩)
  by_cases hCut12646 : t < 12646
  · exact List.all_eq_true.mp upper_coverage_11622_12646 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut11622, by omega⟩)
  by_cases hCut13670 : t < 13670
  · exact List.all_eq_true.mp upper_coverage_12646_13670 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut12646, by omega⟩)
  by_cases hCut14694 : t < 14694
  · exact List.all_eq_true.mp upper_coverage_13670_14694 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut13670, by omega⟩)
  by_cases hCut15718 : t < 15718
  · exact List.all_eq_true.mp upper_coverage_14694_15718 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut14694, by omega⟩)
  by_cases hCut16742 : t < 16742
  · exact List.all_eq_true.mp upper_coverage_15718_16742 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut15718, by omega⟩)
  by_cases hCut17766 : t < 17766
  · exact List.all_eq_true.mp upper_coverage_16742_17766 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut16742, by omega⟩)
  by_cases hCut18790 : t < 18790
  · exact List.all_eq_true.mp upper_coverage_17766_18790 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut17766, by omega⟩)
  exact List.all_eq_true.mp upper_coverage_18790_19445 t
      (List.mem_range'_1.mpr ⟨Nat.le_of_not_gt hCut18790, by omega⟩)

end OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage
