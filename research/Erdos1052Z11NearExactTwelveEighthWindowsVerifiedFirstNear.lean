import Erdos1052Z11NearExactTwelveEighthWindowChecks
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear000
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear004
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear008
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear012
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear016
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear020
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear024
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear028
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear032
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear036
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear040
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear044
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear048
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear052
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear056
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear060
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear064
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear068
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear072
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear076
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear080
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear084
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear088
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear092
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear096
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear100
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear104
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear108
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear112
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear116
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear120
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear124
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear128
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstNear132

namespace OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks

open OMA.Erdos1052Z11NearExactTwelveEighthTraversal (firstNearWindowBlocks)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem firstNearWindowsVerified : EighthWindowsVerified 57541523965341613 25364273089539473407 firstNearWindowBlocks := by
  have hb : 57541523965341613 ∈ partners := by decide
  have hc : 25364273089539473407 ∈ closePrimes := by decide
  have hLen : firstNearWindowBlocks.length = 411 := by decide +kernel
  have last : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 411) := by
    rw [← hLen, List.drop_length]
    exact eighth_windows_verified_empty 57541523965341613 25364273089539473407
  have at400 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 400) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 400) (count := 11)
      hb hc checked_windowCertFirstNear132At400 last
  have at394 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 394) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 394) (count := 6)
      hb hc checked_windowCertFirstNear132At394 at400
  have at388 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 388) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 388) (count := 6)
      hb hc checked_windowCertFirstNear128At388 at394
  have at383 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 383) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 383) (count := 5)
      hb hc checked_windowCertFirstNear128At383 at388
  have at380 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 380) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 380) (count := 3)
      hb hc checked_windowCertFirstNear128At380 at383
  have at376 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 376) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 376) (count := 4)
      hb hc checked_windowCertFirstNear128At376 at380
  have at375 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 375) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 375) (count := 1)
      hb hc checked_windowCertFirstNear124At375 at376
  have at374 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 374) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 374) (count := 1)
      hb hc checked_windowCertFirstNear124At374 at375
  have at368 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 368) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 368) (count := 6)
      hb hc checked_windowCertFirstNear124At368 at374
  have at363 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 363) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 363) (count := 5)
      hb hc checked_windowCertFirstNear124At363 at368
  have at358 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 358) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 358) (count := 5)
      hb hc checked_windowCertFirstNear120At358 at363
  have at356 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 356) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 356) (count := 2)
      hb hc checked_windowCertFirstNear120At356 at358
  have at352 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 352) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 352) (count := 4)
      hb hc checked_windowCertFirstNear120At352 at356
  have at351 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 351) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 351) (count := 1)
      hb hc checked_windowCertFirstNear120At351 at352
  have at350 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 350) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 350) (count := 1)
      hb hc checked_windowCertFirstNear116At350 at351
  have at349 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 349) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 349) (count := 1)
      hb hc checked_windowCertFirstNear116At349 at350
  have at345 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 345) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 345) (count := 4)
      hb hc checked_windowCertFirstNear116At345 at349
  have at337 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 337) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 337) (count := 8)
      hb hc checked_windowCertFirstNear116At337 at345
  have at332 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 332) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 332) (count := 5)
      hb hc checked_windowCertFirstNear112At332 at337
  have at326 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 326) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 326) (count := 6)
      hb hc checked_windowCertFirstNear112At326 at332
  have at324 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 324) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 324) (count := 2)
      hb hc checked_windowCertFirstNear112At324 at326
  have at322 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 322) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 322) (count := 2)
      hb hc checked_windowCertFirstNear112At322 at324
  have at317 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 317) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 317) (count := 5)
      hb hc checked_windowCertFirstNear108At317 at322
  have at315 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 315) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 315) (count := 2)
      hb hc checked_windowCertFirstNear108At315 at317
  have at314 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 314) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 314) (count := 1)
      hb hc checked_windowCertFirstNear108At314 at315
  have at312 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 312) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 312) (count := 2)
      hb hc checked_windowCertFirstNear108At312 at314
  have at307 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 307) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 307) (count := 5)
      hb hc checked_windowCertFirstNear104At307 at312
  have at304 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 304) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 304) (count := 3)
      hb hc checked_windowCertFirstNear104At304 at307
  have at302 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 302) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 302) (count := 2)
      hb hc checked_windowCertFirstNear104At302 at304
  have at294 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 294) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 294) (count := 8)
      hb hc checked_windowCertFirstNear104At294 at302
  have at292 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 292) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 292) (count := 2)
      hb hc checked_windowCertFirstNear100At292 at294
  have at287 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 287) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 287) (count := 5)
      hb hc checked_windowCertFirstNear100At287 at292
  have at283 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 283) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 283) (count := 4)
      hb hc checked_windowCertFirstNear100At283 at287
  have at280 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 280) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 280) (count := 3)
      hb hc checked_windowCertFirstNear100At280 at283
  have at279 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 279) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 279) (count := 1)
      hb hc checked_windowCertFirstNear096At279 at280
  have at274 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 274) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 274) (count := 5)
      hb hc checked_windowCertFirstNear096At274 at279
  have at272 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 272) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 272) (count := 2)
      hb hc checked_windowCertFirstNear096At272 at274
  have at267 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 267) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 267) (count := 5)
      hb hc checked_windowCertFirstNear096At267 at272
  have at265 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 265) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 265) (count := 2)
      hb hc checked_windowCertFirstNear092At265 at267
  have at263 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 263) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 263) (count := 2)
      hb hc checked_windowCertFirstNear092At263 at265
  have at261 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 261) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 261) (count := 2)
      hb hc checked_windowCertFirstNear092At261 at263
  have at257 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 257) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 257) (count := 4)
      hb hc checked_windowCertFirstNear092At257 at261
  have at255 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 255) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 255) (count := 2)
      hb hc checked_windowCertFirstNear088At255 at257
  have at253 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 253) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 253) (count := 2)
      hb hc checked_windowCertFirstNear088At253 at255
  have at251 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 251) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 251) (count := 2)
      hb hc checked_windowCertFirstNear088At251 at253
  have at249 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 249) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 249) (count := 2)
      hb hc checked_windowCertFirstNear088At249 at251
  have at243 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 243) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 243) (count := 6)
      hb hc checked_windowCertFirstNear084At243 at249
  have at241 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 241) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 241) (count := 2)
      hb hc checked_windowCertFirstNear084At241 at243
  have at240 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 240) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 240) (count := 1)
      hb hc checked_windowCertFirstNear084At240 at241
  have at239 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 239) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 239) (count := 1)
      hb hc checked_windowCertFirstNear084At239 at240
  have at238 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 238) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 238) (count := 1)
      hb hc checked_windowCertFirstNear080At238 at239
  have at236 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 236) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 236) (count := 2)
      hb hc checked_windowCertFirstNear080At236 at238
  have at234 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 234) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 234) (count := 2)
      hb hc checked_windowCertFirstNear080At234 at236
  have at228 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 228) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 228) (count := 6)
      hb hc checked_windowCertFirstNear080At228 at234
  have at226 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 226) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 226) (count := 2)
      hb hc checked_windowCertFirstNear076At226 at228
  have at224 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 224) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 224) (count := 2)
      hb hc checked_windowCertFirstNear076At224 at226
  have at222 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 222) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 222) (count := 2)
      hb hc checked_windowCertFirstNear076At222 at224
  have at221 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 221) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 221) (count := 1)
      hb hc checked_windowCertFirstNear076At221 at222
  have at215 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 215) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 215) (count := 6)
      hb hc checked_windowCertFirstNear072At215 at221
  have at213 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 213) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 213) (count := 2)
      hb hc checked_windowCertFirstNear072At213 at215
  have at211 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 211) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 211) (count := 2)
      hb hc checked_windowCertFirstNear072At211 at213
  have at210 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 210) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 210) (count := 1)
      hb hc checked_windowCertFirstNear072At210 at211
  have at209 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 209) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 209) (count := 1)
      hb hc checked_windowCertFirstNear068At209 at210
  have at199 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 199) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 199) (count := 10)
      hb hc checked_windowCertFirstNear068At199 at209
  have at193 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 193) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 193) (count := 6)
      hb hc checked_windowCertFirstNear068At193 at199
  have at190 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 190) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 190) (count := 3)
      hb hc checked_windowCertFirstNear068At190 at193
  have at184 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 184) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 184) (count := 6)
      hb hc checked_windowCertFirstNear064At184 at190
  have at182 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 182) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 182) (count := 2)
      hb hc checked_windowCertFirstNear064At182 at184
  have at181 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 181) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 181) (count := 1)
      hb hc checked_windowCertFirstNear064At181 at182
  have at175 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 175) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 175) (count := 6)
      hb hc checked_windowCertFirstNear064At175 at181
  have at171 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 171) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 171) (count := 4)
      hb hc checked_windowCertFirstNear060At171 at175
  have at165 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 165) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 165) (count := 6)
      hb hc checked_windowCertFirstNear060At165 at171
  have at162 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 162) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 162) (count := 3)
      hb hc checked_windowCertFirstNear060At162 at165
  have at160 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 160) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 160) (count := 2)
      hb hc checked_windowCertFirstNear060At160 at162
  have at158 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 158) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 158) (count := 2)
      hb hc checked_windowCertFirstNear056At158 at160
  have at152 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 152) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 152) (count := 6)
      hb hc checked_windowCertFirstNear056At152 at158
  have at149 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 149) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 149) (count := 3)
      hb hc checked_windowCertFirstNear056At149 at152
  have at148 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 148) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 148) (count := 1)
      hb hc checked_windowCertFirstNear056At148 at149
  have at147 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 147) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 147) (count := 1)
      hb hc checked_windowCertFirstNear052At147 at148
  have at145 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 145) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 145) (count := 2)
      hb hc checked_windowCertFirstNear052At145 at147
  have at139 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 139) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 139) (count := 6)
      hb hc checked_windowCertFirstNear052At139 at145
  have at137 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 137) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 137) (count := 2)
      hb hc checked_windowCertFirstNear052At137 at139
  have at136 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 136) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 136) (count := 1)
      hb hc checked_windowCertFirstNear048At136 at137
  have at133 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 133) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 133) (count := 3)
      hb hc checked_windowCertFirstNear048At133 at136
  have at129 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 129) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 129) (count := 4)
      hb hc checked_windowCertFirstNear048At129 at133
  have at127 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 127) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 127) (count := 2)
      hb hc checked_windowCertFirstNear048At127 at129
  have at125 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 125) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 125) (count := 2)
      hb hc checked_windowCertFirstNear044At125 at127
  have at122 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 122) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 122) (count := 3)
      hb hc checked_windowCertFirstNear044At122 at125
  have at118 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 118) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 118) (count := 4)
      hb hc checked_windowCertFirstNear044At118 at122
  have at117 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 117) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 117) (count := 1)
      hb hc checked_windowCertFirstNear044At117 at118
  have at116 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 116) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 116) (count := 1)
      hb hc checked_windowCertFirstNear040At116 at117
  have at114 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 114) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 114) (count := 2)
      hb hc checked_windowCertFirstNear040At114 at116
  have at112 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 112) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 112) (count := 2)
      hb hc checked_windowCertFirstNear040At112 at114
  have at111 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 111) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 111) (count := 1)
      hb hc checked_windowCertFirstNear040At111 at112
  have at110 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 110) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 110) (count := 1)
      hb hc checked_windowCertFirstNear036At110 at111
  have at107 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 107) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 107) (count := 3)
      hb hc checked_windowCertFirstNear036At107 at110
  have at104 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 104) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 104) (count := 3)
      hb hc checked_windowCertFirstNear036At104 at107
  have at102 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 102) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 102) (count := 2)
      hb hc checked_windowCertFirstNear036At102 at104
  have at100 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 100) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 100) (count := 2)
      hb hc checked_windowCertFirstNear032At100 at102
  have at96 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 96) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 96) (count := 4)
      hb hc checked_windowCertFirstNear032At96 at100
  have at94 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 94) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 94) (count := 2)
      hb hc checked_windowCertFirstNear032At94 at96
  have at93 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 93) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 93) (count := 1)
      hb hc checked_windowCertFirstNear032At93 at94
  have at92 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 92) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 92) (count := 1)
      hb hc checked_windowCertFirstNear028At92 at93
  have at83 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 83) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 83) (count := 9)
      hb hc checked_windowCertFirstNear028At83 at92
  have at79 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 79) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 79) (count := 4)
      hb hc checked_windowCertFirstNear028At79 at83
  have at74 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 74) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 74) (count := 5)
      hb hc checked_windowCertFirstNear028At74 at79
  have at72 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 72) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 72) (count := 2)
      hb hc checked_windowCertFirstNear024At72 at74
  have at70 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 70) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 70) (count := 2)
      hb hc checked_windowCertFirstNear024At70 at72
  have at66 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 66) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 66) (count := 4)
      hb hc checked_windowCertFirstNear024At66 at70
  have at64 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 64) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 64) (count := 2)
      hb hc checked_windowCertFirstNear024At64 at66
  have at60 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 60) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 60) (count := 4)
      hb hc checked_windowCertFirstNear020At60 at64
  have at58 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 58) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 58) (count := 2)
      hb hc checked_windowCertFirstNear020At58 at60
  have at57 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 57) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 57) (count := 1)
      hb hc checked_windowCertFirstNear020At57 at58
  have at53 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 53) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 53) (count := 4)
      hb hc checked_windowCertFirstNear020At53 at57
  have at50 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 50) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 50) (count := 3)
      hb hc checked_windowCertFirstNear016At50 at53
  have at48 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 48) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 48) (count := 2)
      hb hc checked_windowCertFirstNear016At48 at50
  have at43 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 43) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 43) (count := 5)
      hb hc checked_windowCertFirstNear016At43 at48
  have at42 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 42) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 42) (count := 1)
      hb hc checked_windowCertFirstNear016At42 at43
  have at41 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 41) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 41) (count := 1)
      hb hc checked_windowCertFirstNear012At41 at42
  have at38 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 38) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 38) (count := 3)
      hb hc checked_windowCertFirstNear012At38 at41
  have at36 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 36) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 36) (count := 2)
      hb hc checked_windowCertFirstNear012At36 at38
  have at32 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 32) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 32) (count := 4)
      hb hc checked_windowCertFirstNear012At32 at36
  have at29 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 29) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 29) (count := 3)
      hb hc checked_windowCertFirstNear008At29 at32
  have at27 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 27) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 27) (count := 2)
      hb hc checked_windowCertFirstNear008At27 at29
  have at26 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 26) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 26) (count := 1)
      hb hc checked_windowCertFirstNear008At26 at27
  have at19 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 19) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 19) (count := 7)
      hb hc checked_windowCertFirstNear008At19 at26
  have at15 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 15) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 15) (count := 4)
      hb hc checked_windowCertFirstNear004At15 at19
  have at11 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 11) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 11) (count := 4)
      hb hc checked_windowCertFirstNear004At11 at15
  have at9 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 9) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 9) (count := 2)
      hb hc checked_windowCertFirstNear004At9 at11
  have at8 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 8) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 8) (count := 1)
      hb hc checked_windowCertFirstNear004At8 at9
  have at7 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 7) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 7) (count := 1)
      hb hc checked_windowCertFirstNear000At7 at8
  have at6 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 6) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 6) (count := 1)
      hb hc checked_windowCertFirstNear000At6 at7
  have at2 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 2) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 2) (count := 4)
      hb hc checked_windowCertFirstNear000At2 at6
  have at0 : EighthWindowsVerified 57541523965341613 25364273089539473407 (firstNearWindowBlocks.drop 0) :=
    eighth_windows_verified_prepend (blocks := firstNearWindowBlocks) (start := 0) (count := 2)
      hb hc checked_windowCertFirstNear000At0 at2
  simpa only [List.drop_zero] using at0

end OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks
