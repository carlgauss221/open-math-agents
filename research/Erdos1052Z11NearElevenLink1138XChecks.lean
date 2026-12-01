import Erdos1052Z11NearElevenLink1138Products

namespace OMA.Erdos1052Z11NearElevenLink1138

set_option maxRecDepth 19000
set_option maxHeartbeats 14000000

theorem first_eleven_x_checked : elevenXCheck 57541523965341613 = true := by decide +kernel
theorem second_eleven_x_checked : elevenXCheck 57541523968855453 = true := by decide +kernel

#print axioms first_eleven_x_checked
#print axioms second_eleven_x_checked

end OMA.Erdos1052Z11NearElevenLink1138
