import Erdos1052Z11ElevenSeedCompositenessThrough10179Data

namespace OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179

set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 33000

theorem eleven_seed_fermat_1997 : elevenSeedFermatCheck 1997 := by decide +kernel
theorem eleven_seed_fermat_2207 : elevenSeedFermatCheck 2207 := by decide +kernel
theorem eleven_seed_fermat_2269 : elevenSeedFermatCheck 2269 := by decide +kernel
theorem eleven_seed_fermat_2657 : elevenSeedFermatCheck 2657 := by decide +kernel

end OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179
