import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHeads squareFirstChoices squareSecondChoices squareThirdChoices)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def squareFirstNearHeadKeys : List ℕ :=
  [111400390403704158943, 117845041088275939327, 177917354031751407391, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863]

def squareFirstNearHeadBranch (p : ℕ) : List (ℕ × ℕ × ℕ) :=
  (squareSecondChoices 57541523965341613 25364273089539473407 p).flatMap fun q =>
    (squareThirdChoices 57541523965341613 25364273089539473407 p q).map fun r => (p,q,r)

def squareFirstNearHeadGroup0 : List (ℕ × ℕ × ℕ) :=
  squareFirstNearHeads0 ++ squareFirstNearHeads1 ++ squareFirstNearHeads2 ++ squareFirstNearHeads3 ++ squareFirstNearHeads4 ++ squareFirstNearHeads5 ++ squareFirstNearHeads6 ++ squareFirstNearHeads7 ++ squareFirstNearHeads8 ++ squareFirstNearHeads9 ++ squareFirstNearHeads10 ++ squareFirstNearHeads11 ++ squareFirstNearHeads12 ++ squareFirstNearHeads13 ++ squareFirstNearHeads14 ++ squareFirstNearHeads15 ++ squareFirstNearHeads16 ++ squareFirstNearHeads17

def squareFirstNearHeadGroup1 : List (ℕ × ℕ × ℕ) :=
  squareFirstNearHeads18 ++ squareFirstNearHeads19 ++ squareFirstNearHeads20 ++ squareFirstNearHeads21 ++ squareFirstNearHeads22 ++ squareFirstNearHeads23 ++ squareFirstNearHeads24 ++ squareFirstNearHeads25 ++ squareFirstNearHeads26 ++ squareFirstNearHeads27 ++ squareFirstNearHeads28 ++ squareFirstNearHeads29 ++ squareFirstNearHeads30 ++ squareFirstNearHeads31 ++ squareFirstNearHeads32 ++ squareFirstNearHeads33 ++ squareFirstNearHeads34 ++ squareFirstNearHeads35 ++ squareFirstNearHeads36 ++ squareFirstNearHeads37 ++ squareFirstNearHeads38 ++ squareFirstNearHeads39 ++ squareFirstNearHeads40 ++ squareFirstNearHeads41 ++ squareFirstNearHeads42 ++ squareFirstNearHeads43 ++ squareFirstNearHeads44 ++ squareFirstNearHeads45 ++ squareFirstNearHeads46 ++ squareFirstNearHeads47 ++ squareFirstNearHeads48 ++ squareFirstNearHeads49 ++ squareFirstNearHeads50 ++ squareFirstNearHeads51 ++ squareFirstNearHeads52 ++ squareFirstNearHeads53 ++ squareFirstNearHeads54 ++ squareFirstNearHeads55 ++ squareFirstNearHeads56 ++ squareFirstNearHeads57 ++ squareFirstNearHeads58 ++ squareFirstNearHeads59 ++ squareFirstNearHeads60 ++ squareFirstNearHeads61 ++ squareFirstNearHeads62 ++ squareFirstNearHeads63 ++ squareFirstNearHeads64 ++ squareFirstNearHeads65 ++ squareFirstNearHeads66 ++ squareFirstNearHeads67

def squareFirstNearHeadGroup2 : List (ℕ × ℕ × ℕ) :=
  squareFirstNearHeads68 ++ squareFirstNearHeads69 ++ squareFirstNearHeads70 ++ squareFirstNearHeads71 ++ squareFirstNearHeads72 ++ squareFirstNearHeads73 ++ squareFirstNearHeads74 ++ squareFirstNearHeads75 ++ squareFirstNearHeads76 ++ squareFirstNearHeads77 ++ squareFirstNearHeads78 ++ squareFirstNearHeads79 ++ squareFirstNearHeads80 ++ squareFirstNearHeads81 ++ squareFirstNearHeads82 ++ squareFirstNearHeads83 ++ squareFirstNearHeads84 ++ squareFirstNearHeads85 ++ squareFirstNearHeads86 ++ squareFirstNearHeads87 ++ squareFirstNearHeads88 ++ squareFirstNearHeads89 ++ squareFirstNearHeads90 ++ squareFirstNearHeads91 ++ squareFirstNearHeads92 ++ squareFirstNearHeads93 ++ squareFirstNearHeads94 ++ squareFirstNearHeads95 ++ squareFirstNearHeads96 ++ squareFirstNearHeads97 ++ squareFirstNearHeads98 ++ squareFirstNearHeads99 ++ squareFirstNearHeads100 ++ squareFirstNearHeads101 ++ squareFirstNearHeads102 ++ squareFirstNearHeads103 ++ squareFirstNearHeads104 ++ squareFirstNearHeads105 ++ squareFirstNearHeads106 ++ squareFirstNearHeads107 ++ squareFirstNearHeads108 ++ squareFirstNearHeads109 ++ squareFirstNearHeads110 ++ squareFirstNearHeads111 ++ squareFirstNearHeads112 ++ squareFirstNearHeads113 ++ squareFirstNearHeads114 ++ squareFirstNearHeads115 ++ squareFirstNearHeads116 ++ squareFirstNearHeads117 ++ squareFirstNearHeads118 ++ squareFirstNearHeads119 ++ squareFirstNearHeads120 ++ squareFirstNearHeads121 ++ squareFirstNearHeads122 ++ squareFirstNearHeads123 ++ squareFirstNearHeads124 ++ squareFirstNearHeads125 ++ squareFirstNearHeads126 ++ squareFirstNearHeads127 ++ squareFirstNearHeads128 ++ squareFirstNearHeads129 ++ squareFirstNearHeads130 ++ squareFirstNearHeads131 ++ squareFirstNearHeads132 ++ squareFirstNearHeads133 ++ squareFirstNearHeads134 ++ squareFirstNearHeads135 ++ squareFirstNearHeads136 ++ squareFirstNearHeads137 ++ squareFirstNearHeads138 ++ squareFirstNearHeads139 ++ squareFirstNearHeads140 ++ squareFirstNearHeads141 ++ squareFirstNearHeads142 ++ squareFirstNearHeads143 ++ squareFirstNearHeads144

def squareFirstNearHeadGroup3 : List (ℕ × ℕ × ℕ) :=
  squareFirstNearHeads145 ++ squareFirstNearHeads146 ++ squareFirstNearHeads147 ++ squareFirstNearHeads148 ++ squareFirstNearHeads149 ++ squareFirstNearHeads150 ++ squareFirstNearHeads151 ++ squareFirstNearHeads152 ++ squareFirstNearHeads153 ++ squareFirstNearHeads154 ++ squareFirstNearHeads155 ++ squareFirstNearHeads156 ++ squareFirstNearHeads157 ++ squareFirstNearHeads158 ++ squareFirstNearHeads159 ++ squareFirstNearHeads160 ++ squareFirstNearHeads161 ++ squareFirstNearHeads162 ++ squareFirstNearHeads163 ++ squareFirstNearHeads164 ++ squareFirstNearHeads165 ++ squareFirstNearHeads166 ++ squareFirstNearHeads167 ++ squareFirstNearHeads168 ++ squareFirstNearHeads169 ++ squareFirstNearHeads170 ++ squareFirstNearHeads171 ++ squareFirstNearHeads172 ++ squareFirstNearHeads173 ++ squareFirstNearHeads174 ++ squareFirstNearHeads175 ++ squareFirstNearHeads176 ++ squareFirstNearHeads177 ++ squareFirstNearHeads178 ++ squareFirstNearHeads179 ++ squareFirstNearHeads180 ++ squareFirstNearHeads181 ++ squareFirstNearHeads182 ++ squareFirstNearHeads183 ++ squareFirstNearHeads184 ++ squareFirstNearHeads185 ++ squareFirstNearHeads186 ++ squareFirstNearHeads187 ++ squareFirstNearHeads188 ++ squareFirstNearHeads189 ++ squareFirstNearHeads190 ++ squareFirstNearHeads191 ++ squareFirstNearHeads192 ++ squareFirstNearHeads193 ++ squareFirstNearHeads194 ++ squareFirstNearHeads195 ++ squareFirstNearHeads196 ++ squareFirstNearHeads197 ++ squareFirstNearHeads198 ++ squareFirstNearHeads199 ++ squareFirstNearHeads200 ++ squareFirstNearHeads201 ++ squareFirstNearHeads202 ++ squareFirstNearHeads203 ++ squareFirstNearHeads204 ++ squareFirstNearHeads205 ++ squareFirstNearHeads206 ++ squareFirstNearHeads207

def squareFirstNearHeadGroup4 : List (ℕ × ℕ × ℕ) :=
  squareFirstNearHeads208 ++ squareFirstNearHeads209 ++ squareFirstNearHeads210 ++ squareFirstNearHeads211 ++ squareFirstNearHeads212 ++ squareFirstNearHeads213 ++ squareFirstNearHeads214 ++ squareFirstNearHeads215 ++ squareFirstNearHeads216 ++ squareFirstNearHeads217 ++ squareFirstNearHeads218 ++ squareFirstNearHeads219 ++ squareFirstNearHeads220 ++ squareFirstNearHeads221 ++ squareFirstNearHeads222 ++ squareFirstNearHeads223 ++ squareFirstNearHeads224 ++ squareFirstNearHeads225 ++ squareFirstNearHeads226 ++ squareFirstNearHeads227 ++ squareFirstNearHeads228 ++ squareFirstNearHeads229 ++ squareFirstNearHeads230 ++ squareFirstNearHeads231

def squareFirstNearHeadGroup5 : List (ℕ × ℕ × ℕ) :=
  squareFirstNearHeads232 ++ squareFirstNearHeads233 ++ squareFirstNearHeads234 ++ squareFirstNearHeads235 ++ squareFirstNearHeads236 ++ squareFirstNearHeads237 ++ squareFirstNearHeads238 ++ squareFirstNearHeads239 ++ squareFirstNearHeads240 ++ squareFirstNearHeads241 ++ squareFirstNearHeads242 ++ squareFirstNearHeads243 ++ squareFirstNearHeads244 ++ (squareFirstNearHeads245.take 6)

def squareFirstNearHeadGroup6 : List (ℕ × ℕ × ℕ) :=
  (squareFirstNearHeads245.drop 6) ++ squareFirstNearHeads246 ++ squareFirstNearHeads247 ++ squareFirstNearHeads248 ++ squareFirstNearHeads249 ++ squareFirstNearHeads250 ++ squareFirstNearHeads251 ++ squareFirstNearHeads252 ++ squareFirstNearHeads253 ++ squareFirstNearHeads254 ++ squareFirstNearHeads255 ++ squareFirstNearHeads256 ++ squareFirstNearHeads257 ++ (squareFirstNearHeads258.take 5)

def squareFirstNearHeadGroup7 : List (ℕ × ℕ × ℕ) :=
  (squareFirstNearHeads258.drop 5) ++ squareFirstNearHeads259 ++ squareFirstNearHeads260 ++ squareFirstNearHeads261 ++ (squareFirstNearHeads262.take 22)

def squareFirstNearHeadGroup8 : List (ℕ × ℕ × ℕ) :=
  (squareFirstNearHeads262.drop 22) ++ squareFirstNearHeads263 ++ (squareFirstNearHeads264.take 7)

def squareFirstNearHeadGroup9 : List (ℕ × ℕ × ℕ) :=
  (squareFirstNearHeads264.drop 7) ++ (squareFirstNearHeads265.take 12)

def squareFirstNearHeadGroup10 : List (ℕ × ℕ × ℕ) :=
  (squareFirstNearHeads265.drop 12) ++ (squareFirstNearHeads266.take 10)

def squareFirstNearHeadGroup11 : List (ℕ × ℕ × ℕ) :=
  (squareFirstNearHeads266.drop 10) ++ (squareFirstNearHeads267.take 2)

def squareFirstNearHeadGroup12 : List (ℕ × ℕ × ℕ) :=
  ((squareFirstNearHeads267.drop 2).take 9)

def squareFirstNearHeadGroup13 : List (ℕ × ℕ × ℕ) :=
  ((squareFirstNearHeads267.drop 11).take 5)

def squareFirstNearHeadGroup14 : List (ℕ × ℕ × ℕ) :=
  ((squareFirstNearHeads267.drop 16).take 1)

def squareFirstNearHeadGroup15 : List (ℕ × ℕ × ℕ) :=
  (squareFirstNearHeads267.drop 17)

def squareFirstNearHeadGroup16 : List (ℕ × ℕ × ℕ) :=
  []

end OMA.Erdos1052Z11NearSquareNumerics
