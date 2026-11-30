import Erdos1052Z11NearSixCandidateWindows
import Erdos1052Z11NearFourSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearSixPrefixArithmetic (fourthLimit)
open private free from Erdos1052Z11Core45FarSieveData
open private smallDivisors from Erdos1052Z11Core46SieveTable
open private mulChoices multipliers prod_mem_mulChoices from Erdos1052Z11NearFourSieve

set_option maxRecDepth 34000
set_option maxHeartbeats 40000000

private def extraWitness (x : ℕ) : ℕ :=
  if x < 67519694995791326185171 then
    if x < 4901617177762982908351 then
      if x < 711669406789532773207 then
        if x < 162036931420925090461 then
          if x < 94105045525888631167 then
            if x < 79174461951756959743 then
              if x < 51085964955279121471 then
                if x < 49774569534354317311 then
                  if x < 47954191611475263487 then
                    if x = 42852742213896716287 then 197 else 1
                  else
                    if x = 47954191611475263487 then 20849 else 1
                else
                  if x < 50728546179078946813 then
                    if x = 49774569534354317311 then 113 else 1
                  else
                    if x < 50728546202701266943 then
                      if x = 50728546179078946813 then 16493 else 1
                    else
                      if x = 50728546202701266943 then 139 else 1
              else
                if x < 55700194471064895487 then
                  if x < 51455668387592047567 then
                    if x = 51085964955279121471 then 1447 else 1
                  else
                    if x < 52654090774858563583 then
                      if x = 51455668387592047567 then 677 else 1
                    else
                      if x = 52654090774858563583 then 962759933 else 1
                else
                  if x < 65937202113627029503 then
                    if x = 55700194471064895487 then 25913 else 1
                  else
                    if x < 69751751028710047711 then
                      if x = 65937202113627029503 then 107 else 1
                    else
                      if x = 69751751028710047711 then 834947 else 1
            else
              if x < 81018465748189705471 then
                if x < 81018465743200992511 then
                  if x < 80385479231966019583 then
                    if x = 79174461951756959743 then 298411 else 1
                  else
                    if x < 81018233914772729167 then
                      if x = 80385479231966019583 then 499 else 1
                    else
                      if x = 81018233914772729167 then 1054927 else 1
                else
                  if x < 81018465745236918271 then
                    if x = 81018465743200992511 then 491 else 1
                  else
                    if x < 81018465748148479231 then
                      if x = 81018465745236918271 then 173 else 1
                    else
                      if x = 81018465748148479231 then 3779131177 else 1
              else
                if x < 90663652906237165567 then
                  if x < 85035878851719701137 then
                    if x = 81018465748189705471 then 1625227469 else 1
                  else
                    if x < 85705230584069576611 then
                      if x = 85035878851719701137 then 677 else 1
                    else
                      if x = 85705230584069576611 then 11539027 else 1
                else
                  if x < 90663652942873100287 then
                    if x = 90663652906237165567 then 1283 else 1
                  else
                    if x < 90663652948409581567 then
                      if x = 90663652942873100287 then 11617 else 1
                    else
                      if x = 90663652948409581567 then 173 else 1
          else
            if x < 117844703871738105601 then
              if x < 101457092358157893631 then
                if x < 98771376158045649871 then
                  if x < 94105046760595785727 then
                    if x = 94105045525888631167 then 1291 else 1
                  else
                    if x = 94105046760595785727 then 233 else 1
                else
                  if x < 99549129081299782111 then
                    if x = 98771376158045649871 then 251 else 1
                  else
                    if x < 99549130387436145151 then
                      if x = 99549129081299782111 then 353 else 1
                    else
                      if x = 99549130387436145151 then 1361 else 1
              else
                if x < 110530033943953276927 then
                  if x < 108082702715301281791 then
                    if x = 101457092358157893631 then 3313 else 1
                  else
                    if x < 108864885183665819647 then
                      if x = 108082702715301281791 then 127 else 1
                    else
                      if x = 108864885183665819647 then 101 else 1
                else
                  if x < 111400388935270306873 then
                    if x = 110530033943953276927 then 197 else 1
                  else
                    if x < 111400390399700762623 then
                      if x = 111400388935270306873 then 10075843741 else 1
                    else
                      if x = 111400390399700762623 then 359 else 1
            else
              if x < 147573952589676412927 then
                if x < 123688551064662966271 then
                  if x < 117845040928580344543 then
                    if x = 117844703871738105601 then 4549 else 1
                  else
                    if x < 117845041029105098497 then
                      if x = 117845040928580344543 then 757 else 1
                    else
                      if x = 117845041029105098497 then 194119043 else 1
                else
                  if x < 124662166083737452543 then
                    if x = 123688551064662966271 then 12043 else 1
                  else
                    if x < 131874404288662863871 then
                      if x = 124662166083737452543 then 293 else 1
                    else
                      if x = 131874404288662863871 then 257 else 1
              else
                if x < 153175536795739376467 then
                  if x < 148613716233539262463 then
                    if x = 147573952589676412927 then 193707721 else 1
                  else
                    if x < 153175516211752443727 then
                      if x = 148613716233539262463 then 2297 else 1
                    else
                      if x = 153175516211752443727 then 25471 else 1
                else
                  if x < 153175536799588548607 then
                    if x = 153175536795739376467 then 1571 else 1
                  else
                    if x < 153175536805171161907 then
                      if x = 153175536799588548607 then 293 else 1
                    else
                      if x = 153175536805171161907 then 17239 else 1
        else
          if x < 324072935659090916671 then
            if x < 235690082162039250943 then
              if x < 171410968855586865151 then
                if x < 162036931496296955647 then
                  if x < 162036931486401982207 then
                    if x = 162036931420925090461 then 8059 else 1
                  else
                    if x = 162036931486401982207 then 2111 else 1
                else
                  if x < 171145350675183239167 then
                    if x = 162036931496296955647 then 259531 else 1
                  else
                    if x < 171410478365138997247 then
                      if x = 171145350675183239167 then 433 else 1
                    else
                      if x = 171410478365138997247 then 499 else 1
              else
                if x < 199098280749690257407 then
                  if x < 188210074638746461927 then
                    if x = 171410968855586865151 then 101 else 1
                  else
                    if x < 188210091044917778233 then
                      if x = 188210074638746461927 then 1013 else 1
                    else
                      if x = 188210091044917778233 then 16871 else 1
                else
                  if x < 204343859821116485887 then
                    if x = 199098280749690257407 then 220447 else 1
                  else
                    if x < 208970824459989615493 then
                      if x = 204343859821116485887 then 130523 else 1
                    else
                      if x = 208970824459989615493 then 3631 else 1
            else
              if x < 263748053863113949183 then
                if x < 244636361793658185163 then
                  if x < 235690082167961944063 then
                    if x = 235690082162039250943 then 809 else 1
                  else
                    if x < 235690082176551878653 then
                      if x = 235690082167961944063 then 16033 else 1
                    else
                      if x = 235690082176551878653 then 12757 else 1
                else
                  if x < 249324307153656950143 then
                    if x = 244636361793658185163 then 19095647 else 1
                  else
                    if x < 258788878582206619987 then
                      if x = 249324307153656950143 then 1371540601 else 1
                    else
                      if x = 258788878582206619987 then 14011 else 1
              else
                if x < 289597470217996058623 then
                  if x < 283006176131756261623 then
                    if x = 263748053863113949183 then 241 else 1
                  else
                    if x < 287334912459769163263 then
                      if x = 283006176131756261623 then 149 else 1
                    else
                      if x = 287334912459769163263 then 12071 else 1
                else
                  if x < 306351069590856925183 then
                    if x = 289597470217996058623 then 2239 else 1
                  else
                    if x < 323571678620268311551 then
                      if x = 306351069590856925183 then 52453 else 1
                    else
                      if x = 323571678620268311551 then 10733 else 1
          else
            if x < 471380116841715388933 then
              if x < 383634630138052739071 then
                if x < 354400487567129575423 then
                  if x < 324073858589832559867 then
                    if x = 324072935659090916671 then 170583211 else 1
                  else
                    if x < 324073862992593916927 then
                      if x = 324073858589832559867 then 149 else 1
                    else
                      if x = 324073862992593916927 then 149 else 1
                else
                  if x < 359821239460837720063 then
                    if x = 354400487567129575423 then 1191628483 else 1
                  else
                    if x < 376420182103554524671 then
                      if x = 359821239460837720063 then 541 else 1
                    else
                      if x = 376420182103554524671 then 52067 else 1
              else
                if x < 445601561615043395581 then
                  if x < 395085499448455307227 then
                    if x = 383634630138052739071 then 15043521917 else 1
                  else
                    if x < 444911058102868928383 then
                      if x = 395085499448455307227 then 439 else 1
                    else
                      if x = 444911058102868928383 then 19296216829 else 1
                else
                  if x < 471378809319397033783 then
                    if x = 445601561615043395581 then 157 else 1
                  else
                    if x < 471378815486952422407 then
                      if x = 471378809319397033783 then 5316203 else 1
                    else
                      if x = 471378815486952422407 then 2348321 else 1
            else
              if x < 598756868510162008063 then
                if x < 547520272041693344767 then
                  if x < 498650040956525370103 then
                    if x = 471380116841715388933 then 47389 else 1
                  else
                    if x < 517577757183276821503 then
                      if x = 498650040956525370103 then 331 else 1
                    else
                      if x = 517577757183276821503 then 229 else 1
                else
                  if x < 561945614508070336183 then
                    if x = 547520272041693344767 then 1665117149 else 1
                  else
                    if x < 574669767264971442613 then
                      if x = 561945614508070336183 then 3480221 else 1
                    else
                      if x = 574669767264971442613 then 422396431 else 1
              else
                if x < 612702147220684647631 then
                  if x < 612702147182957505871 then
                    if x = 598756868510162008063 then 6203 else 1
                  else
                    if x < 612702147220372874191 then
                      if x = 612702147182957505871 then 271 else 1
                    else
                      if x = 612702147220372874191 then 12421 else 1
                else
                  if x < 648147725985187822591 then
                    if x = 612702147220684647631 then 55997 else 1
                  else
                    if x < 708798946908341688577 then
                      if x = 648147725985187822591 then 3343 else 1
                    else
                      if x = 708798946908341688577 then 1301 else 1
      else
        if x < 1870789334853027364861 then
          if x < 1296291725628341842927 then
            if x < 941299428713507815423 then
              if x < 817375439284465943551 then
                if x < 796393043070463908703 then
                  if x < 767269260958569070591 then
                    if x = 711669406789532773207 then 229 else 1
                  else
                    if x = 767269260958569070591 then 9343 else 1
                else
                  if x < 796393112549669076991 then
                    if x = 796393043070463908703 then 431 else 1
                  else
                    if x < 811656739243220271103 then
                      if x = 796393112549669076991 then 683 else 1
                    else
                      if x = 811656739243220271103 then 1117591 else 1
              else
                if x < 864114706316069327761 then
                  if x < 835883381701146656767 then
                    if x = 817375439284465943551 then 1613 else 1
                  else
                    if x < 842465367906897625087 then
                      if x = 835883381701146656767 then 109 else 1
                    else
                      if x = 842465367906897625087 then 25561 else 1
                else
                  if x < 891203122022388855613 then
                    if x = 864114706316069327761 then 281 else 1
                  else
                    if x < 891203123229633271543 then
                      if x = 891203122022388855613 then 2729 else 1
                    else
                      if x = 891203123229633271543 then 286289 else 1
            else
              if x < 1116028014947062513663 then
                if x < 1095040434221887874467 then
                  if x < 997300182433012908031 then
                    if x = 941299428713507815423 then 1168482899 else 1
                  else
                    if x < 1054995234308766040063 then
                      if x = 997300182433012908031 then 39217 else 1
                    else
                      if x = 1054995234308766040063 then 2411 else 1
                else
                  if x < 1116024822438280212721 then
                    if x = 1095040434221887874467 then 109 else 1
                  else
                    if x < 1116024822889250488351 then
                      if x = 1116024822438280212721 then 2719 else 1
                    else
                      if x = 1116024822889250488351 then 239 else 1
              else
                if x < 1225404294365914990447 then
                  if x < 1123891229016140672383 then
                    if x = 1116028014947062513663 then 1627 else 1
                  else
                    if x < 1180588242467934961663 then
                      if x = 1123891229016140672383 then 6277 else 1
                    else
                      if x = 1180588242467934961663 then 457 else 1
                else
                  if x < 1266791391228111355903 then
                    if x = 1225404294365914990447 then 2647 else 1
                  else
                    if x < 1294286714481073246207 then
                      if x = 1266791391228111355903 then 34511 else 1
                    else
                      if x = 1294286714481073246207 then 293 else 1
          else
            if x < 1580342018528730397951 then
              if x < 1371287612630444767807 then
                if x < 1296295451970375667711 then
                  if x < 1296295451367400723711 then
                    if x = 1296291725628341842927 then 193 else 1
                  else
                    if x = 1296295451367400723711 then 1091 else 1
                else
                  if x < 1345499989865120018401 then
                    if x = 1296295451970375667711 then 100783169 else 1
                  else
                    if x < 1360574061627515218207 then
                      if x = 1345499989865120018401 then 151 else 1
                    else
                      if x = 1360574061627515218207 then 1993259 else 1
              else
                if x < 1450618446499794649087 then
                  if x < 1423338832202136409933 then
                    if x = 1371287612630444767807 then 102031 else 1
                  else
                    if x < 1450614296247126720511 then
                      if x = 1423338832202136409933 then 92353649 else 1
                    else
                      if x = 1450614296247126720511 then 1709269 else 1
                else
                  if x < 1450618447085969604607 then
                    if x = 1450618446499794649087 then 14081 else 1
                  else
                    if x < 1534538520552210956287 then
                      if x = 1450618447085969604607 then 631 else 1
                    else
                      if x = 1534538520552210956287 then 653 else 1
            else
              if x < 1782406222964324909983 then
                if x < 1623313477730526298111 then
                  if x < 1623308832637498491223 then
                    if x = 1580342018528730397951 then 229 else 1
                  else
                    if x < 1623308833393410572287 then
                      if x = 1623308832637498491223 then 367 else 1
                    else
                      if x = 1623308833393410572287 then 69491 else 1
                else
                  if x < 1768480543103252430847 then
                    if x = 1623313477730526298111 then 5976413 else 1
                  else
                    if x < 1782406006827664799743 then
                      if x = 1768480543103252430847 then 103 else 1
                    else
                      if x = 1782406006827664799743 then 8362583 else 1
              else
                if x < 1782406246459266543103 then
                  if x < 1782406246285460454913 then
                    if x = 1782406222964324909983 then 6990701 else 1
                  else
                    if x < 1782406246350421835263 then
                      if x = 1782406246285460454913 then 137 else 1
                    else
                      if x = 1782406246350421835263 then 234803 else 1
                else
                  if x < 1782406246460173520383 then
                    if x = 1782406246459266543103 then 401 else 1
                  else
                    if x < 1782406246460173582327 then
                      if x = 1782406246460173520383 then 9397 else 1
                    else
                      if x = 1782406246460173582327 then 223 else 1
        else
          if x < 2901236890419023839231 then
            if x < 2447010819565779106111 then
              if x < 2172970275477004297183 then
                if x < 1979016817034607460351 then
                  if x < 1885520657412415029247 then
                    if x = 1870789334853027364861 then 5533763 else 1
                  else
                    if x = 1885520657412415029247 then 6114551 else 1
                else
                  if x < 2109990468618605821951 then
                    if x = 1979016817034607460351 then 109 else 1
                  else
                    if x < 2172970246966504189753 then
                      if x = 2109990468618605821951 then 11399 else 1
                    else
                      if x = 2172970246966504189753 then 137 else 1
              else
                if x < 2232056032781416792063 then
                  if x < 2190080868523595193343 then
                    if x = 2172970275477004297183 then 139 else 1
                  else
                    if x < 2232056031879473659903 then
                      if x = 2190080868523595193343 then 298505059 else 1
                    else
                      if x = 2232056031879473659903 then 128113 else 1
                else
                  if x < 2361176483836361441791 then
                    if x = 2232056032781416792063 then 461 else 1
                  else
                    if x < 2361183241434822606847 then
                      if x = 2361176483836361441791 then 5209 else 1
                    else
                      if x = 2361183241434822606847 then 228479 else 1
            else
              if x < 2680153687226417414143 then
                if x < 2592583451256683685811 then
                  if x < 2450801575921875057331 then
                    if x = 2447010819565779106111 then 12299633 else 1
                  else
                    if x < 2515379263192466194423 then
                      if x = 2450801575921875057331 then 277 else 1
                    else
                      if x = 2515379263192466194423 then 70451 else 1
                else
                  if x < 2592583485178238323243 then
                    if x = 2592583451256683685811 then 84676219 else 1
                  else
                    if x < 2592590900428767579967 then
                      if x = 2592583485178238323243 then 544239533 else 1
                    else
                      if x = 2592590900428767579967 then 3331 else 1
              else
                if x < 2742575225260889535571 then
                  if x < 2721148122155451919873 then
                    if x = 2680153687226417414143 then 1007119 else 1
                  else
                    if x < 2742567653842223955967 then
                      if x = 2721148122155451919873 then 349 else 1
                    else
                      if x = 2742567653842223955967 then 3779 else 1
                else
                  if x < 2742575501689389842431 then
                    if x = 2742575225260889535571 then 20219 else 1
                  else
                    if x < 2878561678691673477631 then
                      if x = 2742575501689389842431 then 107 else 1
                    else
                      if x = 2878561678691673477631 then 7867 else 1
          else
            if x < 3771041314824829927423 then
              if x < 3564812446148153311231 then
                if x < 3069068263134416863231 then
                  if x < 2901236894350583005183 then
                    if x = 2901236890419023839231 then 3407 else 1
                  else
                    if x < 3011361154709318408887 then
                      if x = 2901236894350583005183 then 14966997583 else 1
                    else
                      if x = 3011361154709318408887 then 1336487 else 1
                else
                  if x < 3269501757137863774207 then
                    if x = 3069068263134416863231 then 6673 else 1
                  else
                    if x < 3364639876902946270903 then
                      if x = 3269501757137863774207 then 821 else 1
                    else
                      if x = 3364639876902946270903 then 9818293 else 1
              else
                if x < 3771041313068802105343 then
                  if x < 3564812491260351990163 then
                    if x = 3564812446148153311231 then 211 else 1
                  else
                    if x < 3771040931379492368053 then
                      if x = 3564812491260351990163 then 1066333 else 1
                    else
                      if x = 3771040931379492368053 then 99719 else 1
                else
                  if x < 3771041314592628015103 then
                    if x = 3771041313068802105343 then 109 else 1
                  else
                    if x < 3771041314822911033343 then
                      if x = 3771041314592628015103 then 4253017063 else 1
                    else
                      if x = 3771041314822911033343 then 139 else 1
            else
              if x < 4464099289753120850887 then
                if x < 3989200724326157778943 then
                  if x < 3958022308201051031743 then
                    if x = 3771041314824829927423 then 199 else 1
                  else
                    if x < 3989188914458511202303 then
                      if x = 3958022308201051031743 then 4363 else 1
                    else
                      if x = 3989188914458511202303 then 40283 else 1
                else
                  if x < 3989200729730021588983 then
                    if x = 3989200724326157778943 then 479 else 1
                  else
                    if x < 4140622002988191121147 then
                      if x = 3989200729730021588983 then 959374681 else 1
                    else
                      if x = 4140622002988191121147 then 549180227 else 1
              else
                if x < 4528098818108100185983 then
                  if x < 4464099291557001953407 then
                    if x = 4464099289753120850887 then 8085379 else 1
                  else
                    if x < 4464112063758947319631 then
                      if x = 4464099291557001953407 then 20551 else 1
                    else
                      if x = 4464112063758947319631 then 2701076201 else 1
                else
                  if x < 4633559365405511422771 then
                    if x = 4528098818108100185983 then 3494363 else 1
                  else
                    if x < 4722366480670621958143 then
                      if x = 4633559365405511422771 then 743111 else 1
                    else
                      if x = 4722366480670621958143 then 257 else 1
    else
      if x < 19606468711061908724221 then
        if x < 9803234350965967973071 then
          if x < 6917292973779282034687 then
            if x < 5442296244310903839751 then
              if x < 5185181807695162769407 then
                if x < 5030758526384932388863 then
                  if x < 4901617177765477351423 then
                    if x = 4901617177762982908351 then 324869 else 1
                  else
                    if x = 4901617177765477351423 then 131 else 1
                else
                  if x < 5185166970545454666751 then
                    if x = 5030758526384932388863 then 137 else 1
                  else
                    if x < 5185181739851859361663 then
                      if x = 5185166970545454666751 then 12205033 else 1
                    else
                      if x = 5185181739851859361663 then 107 else 1
              else
                if x < 5360307374122773653761 then
                  if x < 5185181807884141150207 then
                    if x = 5185181807695162769407 then 9491 else 1
                  else
                    if x < 5185181807884141330387 then
                      if x = 5185181807884141150207 then 303361 else 1
                    else
                      if x = 5185181807884141330387 then 179 else 1
                else
                  if x < 5381999959460480073607 then
                    if x = 5360307374122773653761 then 2069 else 1
                  else
                    if x < 5442280673776445168647 then
                      if x = 5381999959460480073607 then 1279 else 1
                    else
                      if x = 5442280673776445168647 then 251 else 1
            else
              if x < 6022722992678130286591 then
                if x < 5802473785999178596351 then
                  if x < 5670407801074073206783 then
                    if x = 5442296244310903839751 then 796989433 else 1
                  else
                    if x < 5693354757822080473321 then
                      if x = 5670407801074073206783 then 977 else 1
                    else
                      if x = 5693354757822080473321 then 11370409 else 1
                else
                  if x < 5802473788698213220351 then
                    if x = 5802473785999178596351 then 191 else 1
                  else
                    if x < 6022722388220383309573 then
                      if x = 5802473788698213220351 then 641 else 1
                    else
                      if x = 6022722388220383309573 then 2925421529 else 1
              else
                if x < 6371144261203186055167 then
                  if x < 6138154087668552564493 then
                    if x = 6022722992678130286591 then 479 else 1
                  else
                    if x < 6321368074114921591807 then
                      if x = 6138154087668552564493 then 532867 else 1
                    else
                      if x = 6321368074114921591807 then 6128069 else 1
                else
                  if x < 6493235333573642289151 then
                    if x = 6371144261203186055167 then 179 else 1
                  else
                    if x < 6687066382719667695871 then
                      if x = 6493235333573642289151 then 101 else 1
                    else
                      if x = 6687066382719667695871 then 8161 else 1
          else
            if x < 8281244006278199542783 then
              if x < 7542061047791238758527 then
                if x < 7073922172413009723391 then
                  if x < 6967352651754612457471 then
                    if x = 6917292973779282034687 then 12739429 else 1
                  else
                    if x = 6967352651754612457471 then 541 else 1
                else
                  if x < 7129604490955880136103 then
                    if x = 7073922172413009723391 then 179 else 1
                  else
                    if x < 7129604584500000166783 then
                      if x = 7129604490955880136103 then 422850787 else 1
                    else
                      if x = 7129604584500000166783 then 3815761 else 1
              else
                if x < 7916067268138429841407 then
                  if x < 7542082629649660116991 then
                    if x = 7542061047791238758527 then 1117 else 1
                  else
                    if x < 7796810726476850659327 then
                      if x = 7542082629649660116991 then 191 else 1
                    else
                      if x = 7796810726476850659327 then 619 else 1
                else
                  if x < 7978400655304405921663 then
                    if x = 7916067268138429841407 then 530947 else 1
                  else
                    if x < 7978401459460043177983 then
                      if x = 7978400655304405921663 then 3181 else 1
                    else
                      if x = 7978401459460043177983 then 241 else 1
            else
              if x < 9194717198377503581311 then
                if x < 8499427419434563834903 then
                  if x < 8439937723099956818161 then
                    if x = 8281244006278199542783 then 367 else 1
                  else
                    if x < 8439961870539964809217 then
                      if x = 8439937723099956818161 then 5302844447 else 1
                    else
                      if x = 8439961870539964809217 then 743 else 1
                else
                  if x < 8928198583663758147583 then
                    if x = 8499427419434563834903 then 52453 else 1
                  else
                    if x < 8928224115418971772417 then
                      if x = 8928198583663758147583 then 2423 else 1
                    else
                      if x = 8928224115418971772417 then 709 else 1
              else
                if x < 9580108935024451909303 then
                  if x < 9267119976375107190781 then
                    if x = 9194717198377503581311 then 41333 else 1
                  else
                    if x < 9444732965739290427391 then
                      if x = 9267119976375107190781 then 3527 else 1
                    else
                      if x = 9444732965739290427391 then 439 else 1
                else
                  if x < 9803206303687500229327 then
                    if x = 9580108935024451909303 then 1860979 else 1
                  else
                    if x < 9803233037552156398591 then
                      if x = 9803206303687500229327 then 211 else 1
                    else
                      if x = 9803233037552156398591 then 110059 else 1
        else
          if x < 13825835301057109244191 then
            if x < 11604947561676095356927 then
              if x < 10370363601715070319871 then
                if x < 10370332900672418770051 then
                  if x < 10289341341686414418577 then
                    if x = 9803234350965967973071 then 4947821 else 1
                  else
                    if x = 10289341341686414418577 then 31225927129 else 1
                else
                  if x < 10370333805026734743247 then
                    if x = 10370332900672418770051 then 271 else 1
                  else
                    if x < 10370362574708259387967 then
                      if x = 10370333805026734743247 then 269 else 1
                    else
                      if x = 10370362574708259387967 then 337 else 1
              else
                if x < 10970270615368895823871 then
                  if x < 10370363615129726861311 then
                    if x = 10370363601715070319871 then 1511 else 1
                  else
                    if x < 10370363615763005161471 then
                      if x = 10370363615129726861311 then 48930383 else 1
                    else
                      if x = 10370363615763005161471 then 71399 else 1
                else
                  if x < 10970302001654697033727 then
                    if x = 10970270615368895823871 then 333378319 else 1
                  else
                    if x < 11386710658032090073087 then
                      if x = 10970302001654697033727 then 22247 else 1
                    else
                      if x = 11386710658032090073087 then 127 else 1
            else
              if x < 12986507821844210384383 then
                if x < 12362803519177547396047 then
                  if x < 11951336515123523634511 then
                    if x = 11604947561676095356927 then 631 else 1
                  else
                    if x < 12276308180297792356351 then
                      if x = 11951336515123523634511 then 199 else 1
                    else
                      if x = 12276308180297792356351 then 179554339 else 1
                else
                  if x < 12642734879829371737507 then
                    if x = 12362803519177547396047 then 383 else 1
                  else
                    if x < 12642736147769067424303 then
                      if x = 12642734879829371737507 then 233 else 1
                    else
                      if x = 12642736147769067424303 then 184417 else 1
              else
                if x < 13172651107223564177407 then
                  if x < 12986507821844210384893 then
                    if x = 12986507821844210384383 then 113 else 1
                  else
                    if x < 13078007028551455096831 then
                      if x = 12986507821844210384893 then 5807 else 1
                    else
                      if x = 13078007028551455096831 then 257 else 1
                else
                  if x < 13374134107218346508287 then
                    if x = 13172651107223564177407 then 222587 else 1
                  else
                    if x < 13479447238363792277503 then
                      if x = 13374134107218346508287 then 10138013 else 1
                    else
                      if x = 13479447238363792277503 then 40871777 else 1
          else
            if x < 16562488229261223679231 then
              if x < 15593621445692355479083 then
                if x < 14966314678824218918911 then
                  if x < 13834585947558564069367 then
                    if x = 13825835301057109244191 then 131617 else 1
                  else
                    if x < 14259249971681388658687 then
                      if x = 13834585947558564069367 then 7987013 else 1
                    else
                      if x = 14259249971681388658687 then 4649 else 1
                else
                  if x < 15084121898220705081343 then
                    if x = 14966314678824218918911 then 101 else 1
                  else
                    if x < 15084163745959003553791 then
                      if x = 15084121898220705081343 then 857 else 1
                    else
                      if x = 15084163745959003553791 then 163 else 1
              else
                if x < 16562486350901251248883 then
                  if x < 15956757258718393925623 then
                    if x = 15593621445692355479083 then 137 else 1
                  else
                    if x < 16433087708294844997453 then
                      if x = 15956757258718393925623 then 131 else 1
                    else
                      if x = 16433087708294844997453 then 157 else 1
                else
                  if x < 16562486568209688649663 then
                    if x = 16562486350901251248883 then 15269 else 1
                  else
                    if x < 16562488011952764484591 then
                      if x = 16562486568209688649663 then 487 else 1
                    else
                      if x = 16562488011952764484591 then 2628077 else 1
            else
              if x < 17982259664258250758143 then
                if x < 17520648705972742651903 then
                  if x < 16879923741088519553023 then
                    if x = 16562488229261223679231 then 15978165263 else 1
                  else
                    if x < 17520646947550205991487 then
                      if x = 16879923741088519553023 then 727 else 1
                    else
                      if x = 17520646947550205991487 then 263 else 1
                else
                  if x < 17856397166228007813631 then
                    if x = 17520648705972742651903 then 919 else 1
                  else
                    if x < 17856448263350845964287 then
                      if x = 17856397166228007813631 then 137 else 1
                    else
                      if x = 17856448263350845964287 then 359 else 1
              else
                if x < 19010523538953525210763 then
                  if x < 18534239710246843973587 then
                    if x = 17982259664258250758143 then 1091 else 1
                  else
                    if x < 18534239953416279444307 then
                      if x = 18534239710246843973587 then 78497 else 1
                    else
                      if x = 18534239953416279444307 then 401 else 1
                else
                  if x < 19606468709854639847167 then
                    if x = 19010523538953525210763 then 7541 else 1
                  else
                    if x < 19606468711051931974141 then
                      if x = 19606468709854639847167 then 127 else 1
                    else
                      if x = 19606468711051931974141 then 331 else 1
      else
        if x < 38045111355786051190783 then
          if x < 28518499569185226489151 then
            if x < 21940604013526283976703 then
              if x < 20740725150693629886463 then
                if x < 20708587431697171939327 then
                  if x < 20578682683383301013503 then
                    if x = 19606468711061908724221 then 1433 else 1
                  else
                    if x = 20578682683383301013503 then 431 else 1
                else
                  if x < 20740667610053469486847 then
                    if x = 20708587431697171939327 then 383051 else 1
                  else
                    if x < 20740667882181818667007 then
                      if x = 20740667610053469486847 then 241 else 1
                    else
                      if x = 20740667882181818667007 then 15401 else 1
              else
                if x < 21441229497811339313107 then
                  if x < 20740726949749283831551 then
                    if x = 20740725150693629886463 then 157 else 1
                  else
                    if x < 20740727230780651077631 then
                      if x = 20740726949749283831551 then 353 else 1
                    else
                      if x = 20740727230780651077631 then 487 else 1
                else
                  if x < 21906604886423454613501 then
                    if x = 21441229497811339313107 then 1259 else 1
                  else
                    if x < 21940604013515118739411 then
                      if x = 21906604886423454613501 then 44579015197 else 1
                    else
                      if x = 21940604013515118739411 then 26139303269 else 1
            else
              if x < 24552546103563510743743 then
                if x < 23209895154792852881407 then
                  if x < 22773421016435051166313 then
                    if x = 21940604013526283976703 then 240503 else 1
                  else
                    if x < 23209828739954027528191 then
                      if x = 22773421016435051166313 then 727277597 else 1
                    else
                      if x = 23209828739954027528191 then 223 else 1
                else
                  if x < 24090891969834507169783 then
                    if x = 23209895154792852881407 then 227 else 1
                  else
                    if x < 24552546093642164679883 then
                      if x = 24090891969834507169783 then 7879772137 else 1
                    else
                      if x = 24552546093642164679883 then 173 else 1
              else
                if x < 25484577044812744220671 then
                  if x < 24904543172833988242171 then
                    if x = 24552546103563510743743 then 151 else 1
                  else
                    if x < 25285471964701139662591 then
                      if x = 24904543172833988242171 then 3907 else 1
                    else
                      if x = 25285471964701139662591 then 22409 else 1
                else
                  if x < 26345299571317242750607 then
                    if x = 25484577044812744220671 then 263 else 1
                  else
                    if x < 27669171895117128138751 then
                      if x = 26345299571317242750607 then 20190842141 else 1
                    else
                      if x = 27669171895117128138751 then 3347 else 1
          else
            if x < 31913514517436787851263 then
              if x < 29600999777032640404843 then
                if x < 28518499942323395231743 then
                  if x < 28518499941606749364223 then
                    if x = 28518499569185226489151 then 3539 else 1
                  else
                    if x = 28518499941606749364223 then 163 else 1
                else
                  if x < 28518499943348264689663 then
                    if x = 28518499942323395231743 then 26789219 else 1
                  else
                    if x < 28518499943362776326143 then
                      if x = 28518499943348264689663 then 66763 else 1
                    else
                      if x = 28518499943362776326143 then 379 else 1
              else
                if x < 30168330477716568203263 then
                  if x < 30168244191164955034111 then
                    if x = 29600999777032640404843 then 7001 else 1
                  else
                    if x < 30168330122774454468607 then
                      if x = 30168244191164955034111 then 619 else 1
                    else
                      if x = 30168330122774454468607 then 185533 else 1
                else
                  if x < 30168330503450905215487 then
                    if x = 30168330477716568203263 then 5557 else 1
                  else
                    if x < 31864152562070479437823 then
                      if x = 30168330503450905215487 then 3221 else 1
                    else
                      if x = 31864152562070479437823 then 397 else 1
            else
              if x < 35041297410668374065151 then
                if x < 33759847497895663092607 then
                  if x < 33759750892399827272647 then
                    if x = 31913514517436787851263 then 86369 else 1
                  else
                    if x < 33759750894461405675527 then
                      if x = 33759750892399827272647 then 6397 else 1
                    else
                      if x = 33759750894461405675527 then 25161036293 else 1
                else
                  if x < 34243747311942507656503 then
                    if x = 33759847497895663092607 then 260209 else 1
                  else
                    if x < 35041293896377523093503 then
                      if x = 34243747311942507656503 then 64333 else 1
                    else
                      if x = 35041293896377523093503 then 157 else 1
              else
                if x < 36778868793510014325247 then
                  if x < 35712794286259479582727 then
                    if x = 35041297410668374065151 then 109 else 1
                  else
                    if x < 35712896510071578558463 then
                      if x = 35712794286259479582727 then 1871 else 1
                    else
                      if x = 35712896510071578558463 then 263 else 1
                else
                  if x < 37068479905500428763127 then
                    if x = 36778868793510014325247 then 127 else 1
                  else
                    if x < 37068479906851422470143 then
                      if x = 37068479905500428763127 then 21499 else 1
                    else
                      if x = 37068479906851422470143 then 229 else 1
        else
          if x < 48181778475349094542207 then
            if x < 42882458995622678626303 then
              if x < 39212937403863871892287 then
                if x < 39212936905215148019647 then
                  if x < 39212824700257340748571 then
                    if x = 38045111355786051190783 then 463 else 1
                  else
                    if x = 39212824700257340748571 then 103 else 1
                else
                  if x < 39212936907629686422583 then
                    if x = 39212936905215148019647 then 283 else 1
                  else
                    if x < 39212937368985109647013 then
                      if x = 39212936907629686422583 then 197 else 1
                    else
                      if x = 39212937368985109647013 then 157 else 1
              else
                if x < 40537324519299563388883 then
                  if x < 39212937418280130008107 then
                    if x = 39212937403863871892287 then 6869 else 1
                  else
                    if x < 39212937419709280375807 then
                      if x = 39212937418280130008107 then 5023 else 1
                    else
                      if x = 39212937419709280375807 then 255043 else 1
                else
                  if x < 41157365364232335350791 then
                    if x = 40537324519299563388883 then 11549 else 1
                  else
                    if x < 41481454463052020645887 then
                      if x = 41157365364232335350791 then 101533 else 1
                    else
                      if x = 41481454463052020645887 then 4229 else 1
            else
              if x < 45363132602133868068991 then
                if x < 43881082461475583295487 then
                  if x < 43055999675683840588621 then
                    if x = 42882458995622678626303 then 426463421 else 1
                  else
                    if x < 43538369974761364127743 then
                      if x = 43055999675683840588621 then 7154920727 else 1
                    else
                      if x = 43538369974761364127743 then 5413 else 1
                else
                  if x < 43881203624608010338303 then
                    if x = 43881082461475583295487 then 229 else 1
                  else
                    if x < 43881208027030237478911 then
                      if x = 43881203624608010338303 then 3786071 else 1
                    else
                      if x = 43881208027030237478911 then 113 else 1
              else
                if x < 46419790309609328082943 then
                  if x < 46056986859066775642111 then
                    if x = 45363132602133868068991 then 82493 else 1
                  else
                    if x < 46057118629540211007487 then
                      if x = 46056986859066775642111 then 113 else 1
                    else
                      if x = 46057118629540211007487 then 467 else 1
                else
                  if x < 46746850806890101091971 then
                    if x = 46419790309609328082943 then 55001 else 1
                  else
                    if x < 47805345433263092174587 then
                      if x = 46746850806890101091971 then 4468873 else 1
                    else
                      if x = 47805345433263092174587 then 127 else 1
          else
            if x < 53917783546041448005631 then
              if x < 50969159203178820927487 then
                if x < 49105092210150669811711 then
                  if x < 48181783307498951227903 then
                    if x = 48181778475349094542207 then 131 else 1
                  else
                    if x < 48181783939669014339583 then
                      if x = 48181783307498951227903 then 521 else 1
                    else
                      if x = 48181783939669014339583 then 6058163 else 1
                else
                  if x < 49105232721191169425407 then
                    if x = 49105092210150669811711 then 997 else 1
                  else
                    if x < 50570944591076269697083 then
                      if x = 49105232721191169425407 then 2677 else 1
                    else
                      if x = 50570944591076269697083 then 2963 else 1
              else
                if x < 52690599142634485501171 then
                  if x < 50969159871920705896447 then
                    if x = 50969159203178820927487 then 229 else 1
                  else
                    if x < 51945882644399951719423 then
                      if x = 50969159871920705896447 then 823 else 1
                    else
                      if x = 51945882644399951719423 then 859 else 1
                else
                  if x < 52690599142634485501207 then
                    if x = 52690599142634485501171 then 137 else 1
                  else
                    if x < 53917634670281251261303 then
                      if x = 52690599142634485501207 then 17804663141 else 1
                    else
                      if x = 53917634670281251261303 then 241 else 1
            else
              if x < 60336661034998257680383 then
                if x < 59865258687419942237227 then
                  if x < 57036835927647041087863 then
                    if x = 53917783546041448005631 then 1931 else 1
                  else
                    if x < 57036999138370452979711 then
                      if x = 57036835927647041087863 then 2953 else 1
                    else
                      if x = 57036999138370452979711 then 1951 else 1
                else
                  if x < 60336654902071877888863 then
                    if x = 59865258687419942237227 then 193 else 1
                  else
                    if x < 60336661006901810430967 then
                      if x = 60336654902071877888863 then 12757 else 1
                    else
                      if x = 60336661006901810430967 then 131 else 1
              else
                if x < 63827211675680345423743 then
                  if x < 62374307327934068594863 then
                    if x = 60336661034998257680383 then 900792913 else 1
                  else
                    if x < 63328356931216816507903 then
                      if x = 62374307327934068594863 then 149 else 1
                    else
                      if x = 63328356931216816507903 then 107 else 1
                else
                  if x < 63827211675712826114047 then
                    if x = 63827211675680345423743 then 5261 else 1
                  else
                    if x < 67519694904297282076543 then
                      if x = 63827211675712826114047 then 135719 else 1
                    else
                      if x = 67519694904297282076543 then 107 else 1
  else
    if x < 478922069499359537897821 then
      if x < 209248112456823281549311 then
        if x < 127654423291981929119743 then
          if x < 96363556950698189084371 then
            if x < 78425874844207727896567 then
              if x < 74136959813702844940243 then
                if x < 71425793020143157114111 then
                  if x < 67519694995791326185207 then
                    if x = 67519694995791326185171 then 2207 else 1
                  else
                    if x = 67519694995791326185207 then 4943 else 1
                else
                  if x < 71425793053399088857087 then
                    if x = 71425793020143157114111 then 2271383 else 1
                  else
                    if x < 74136959811000857526271 then
                      if x = 71425793053399088857087 then 283 else 1
                    else
                      if x = 74136959811000857526271 then 2267 else 1
              else
                if x < 78425874737970219294031 then
                  if x < 78425866971231211621507 then
                    if x = 74136959813702844940243 then 193 else 1
                  else
                    if x < 78425866976020378285987 then
                      if x = 78425866971231211621507 then 67789 else 1
                    else
                      if x = 78425866976020378285987 then 40709 else 1
                else
                  if x < 78425874807727743783607 then
                    if x = 78425874737970219294031 then 151 else 1
                  else
                    if x < 78425874839418559388671 then
                      if x = 78425874807727743783607 then 10151 else 1
                    else
                      if x = 78425874839418559388671 then 12011 else 1
            else
              if x < 85764917951307955134961 then
                if x < 82962900490348832097187 then
                  if x < 82962670440213877947391 then
                    if x = 78425874844207727896567 then 58014845293 else 1
                  else
                    if x < 82962671528727274668031 then
                      if x = 82962670440213877947391 then 659 else 1
                    else
                      if x = 82962671528727274668031 then 37069001 else 1
                else
                  if x < 82962908813720562558733 then
                    if x = 82962900490348832097187 then 1117 else 1
                  else
                    if x < 82962908926104042733567 then
                      if x = 82962908813720562558733 then 487 else 1
                    else
                      if x = 82962908926104042733567 then 207541717 else 1
              else
                if x < 91093685264256720584701 then
                  if x < 86111999351367681177727 then
                    if x = 85764917951307955134961 then 2707 else 1
                  else
                    if x < 87076490780423122698367 then
                      if x = 86111999351367681177727 then 39239 else 1
                    else
                      if x = 87076490780423122698367 then 829 else 1
                else
                  if x < 92839314959816110112767 then
                    if x = 91093685264256720584701 then 63385249 else 1
                  else
                    if x < 92839580575986857541631 then
                      if x = 92839314959816110112767 then 2281 else 1
                    else
                      if x = 92839580575986857541631 then 9719 else 1
          else
            if x < 111477642428073799319551 then
              if x < 101938319740126179098623 then
                if x < 99618172691335952968687 then
                  if x < 96363558211526132953183 then
                    if x = 96363556950698189084371 then 1049 else 1
                  else
                    if x = 96363558211526132953183 then 17208860551 else 1
                else
                  if x < 99618173998378204091647 then
                    if x = 99618172691335952968687 then 164447 else 1
                  else
                    if x < 101938319737564555039453 then
                      if x = 99618173998378204091647 then 127 else 1
                    else
                      if x = 101938319737564555039453 then 22406177 else 1
              else
                if x < 106993062123514683133951 then
                  if x < 101938319743789536943693 then
                    if x = 101938319740126179098623 then 139 else 1
                  else
                    if x < 103891765337178276626431 then
                      if x = 101938319743789536943693 then 4481 else 1
                    else
                      if x = 103891765337178276626431 then 499 else 1
                else
                  if x < 107835577900270357522417 then
                    if x = 106993062123514683133951 then 199 else 1
                  else
                    if x < 107835577910840501731327 then
                      if x = 107835577900270357522417 then 173 else 1
                    else
                      if x = 107835577910840501731327 then 67049 else 1
            else
              if x < 119730517430593751351251 then
                if x < 114073999773451109269327 then
                  if x < 113182754758608155574271 then
                    if x = 111477642428073799319551 then 1586089 else 1
                  else
                    if x < 114073999614708245181697 then
                      if x = 113182754758608155574271 then 229 else 1
                    else
                      if x = 114073999614708245181697 then 236021 else 1
                else
                  if x < 117926762230701020382763 then
                    if x = 114073999773451109269327 then 40113179 else 1
                  else
                    if x < 119730517374839884474543 then
                      if x = 117926762230701020382763 then 307 else 1
                    else
                      if x = 119730517374839884474543 then 227 else 1
              else
                if x < 120673322074394561871871 then
                  if x < 120673309960241563787263 then
                    if x = 119730517430593751351251 then 149 else 1
                  else
                    if x < 120673322013803620861951 then
                      if x = 120673309960241563787263 then 271 else 1
                    else
                      if x = 120673322013803620861951 then 101 else 1
                else
                  if x < 124748971623629610549247 then
                    if x = 120673322074394561871871 then 233 else 1
                  else
                    if x < 127654410484870494746623 then
                      if x = 124748971623629610549247 then 571 else 1
                    else
                      if x = 127654410484870494746623 then 91309 else 1
        else
          if x < 156851749688415455793151 then
            if x < 142851177272099867227711 then
              if x < 132499905838918866305023 then
                if x < 132499892540848432810627 then
                  if x < 127654423351360690847743 then
                    if x = 127654423291981929119743 then 179 else 1
                  else
                    if x = 127654423351360690847743 then 101 else 1
                else
                  if x < 132499904100451192684543 then
                    if x = 132499892540848432810627 then 11536148719 else 1
                  else
                    if x < 132499905834089789433811 then
                      if x = 132499904100451192684543 then 131 else 1
                    else
                      if x = 132499905834089789433811 then 257 else 1
              else
                if x < 135039389991590772604927 then
                  if x < 135039003515031905739361 then
                    if x = 132499905838918866305023 then 15883717 else 1
                  else
                    if x < 135039389928708156418867 then
                      if x = 135039003515031905739361 then 19682977 else 1
                    else
                      if x = 135039389928708156418867 then 6070065227 else 1
                else
                  if x < 135990838710953021358463 then
                    if x = 135039389991590772604927 then 1313311 else 1
                  else
                    if x < 140165189642673496260607 then
                      if x = 135990838710953021358463 then 1259 else 1
                    else
                      if x = 140165189642673496260607 then 324979 else 1
            else
              if x < 148044154583729635919767 then
                if x < 147115460419832689309183 then
                  if x < 142851177272099867228407 then
                    if x = 142851177272099867227711 then 167 else 1
                  else
                    if x < 143858077314066006063103 then
                      if x = 142851177272099867228407 then 359 else 1
                    else
                      if x = 143858077314066006063103 then 471769 else 1
                else
                  if x < 147115475174040057300607 then
                    if x = 147115460419832689309183 then 10247 else 1
                  else
                    if x < 147115475174040057300991 then
                      if x = 147115475174040057300607 then 127 else 1
                    else
                      if x = 147115475174040057300991 then 109721 else 1
              else
                if x < 156851298801029362994287 then
                  if x < 153281742960391230548863 then
                    if x = 148044154583729635919767 then 379 else 1
                  else
                    if x < 153281758338601474064383 then
                      if x = 153281742960391230548863 then 157 else 1
                    else
                      if x = 153281758338601474064383 then 2141 else 1
                else
                  if x < 156851733952120576016383 then
                    if x = 156851298801029362994287 then 6329 else 1
                  else
                    if x < 156851747620860592078591 then
                      if x = 156851733952120576016383 then 2399208001 else 1
                    else
                      if x = 156851747620860592078591 then 1583 else 1
          else
            if x < 186987403227560404367887 then
              if x < 175252839091387636908031 then
                if x < 165925340880427755891967 then
                  if x < 156851749688495275244863 then
                    if x = 156851749688415455793151 then 151 else 1
                  else
                    if x < 165925326410758700320831 then
                      if x = 156851749688495275244863 then 271 else 1
                    else
                      if x = 165925326410758700320831 then 47501 else 1
                else
                  if x < 165925343057454549335887 then
                    if x = 165925340880427755891967 then 197 else 1
                  else
                    if x < 165925817842075629780991 then
                      if x = 165925343057454549335887 then 227 else 1
                    else
                      if x = 165925817842075629780991 then 107 else 1
              else
                if x < 185678629919537731215403 then
                  if x < 175524814416696930276607 then
                    if x = 175252839091387636908031 then 149 else 1
                  else
                    if x < 175524832108120949915647 then
                      if x = 175524814416696930276607 then 229 else 1
                    else
                      if x = 175524832108120949915647 then 8655482027 else 1
                else
                  if x < 185679160986817525710847 then
                    if x = 185678629919537731215403 then 6271 else 1
                  else
                    if x < 185679161238426147009343 then
                      if x = 185679160986817525710847 then 3061 else 1
                    else
                      if x = 185679161238426147009343 then 1163 else 1
            else
              if x < 196420930896847494356863 then
                if x < 192727116423052265906323 then
                  if x < 188340610215683792110771 then
                    if x = 186987403227560404367887 then 191 else 1
                  else
                    if x < 192727113901396378168831 then
                      if x = 188340610215683792110771 then 701 else 1
                    else
                      if x = 192727113901396378168831 then 344112883 else 1
                else
                  if x < 192727135765700169170941 then
                    if x = 192727116423052265906323 then 257 else 1
                  else
                    if x < 196420368574427137705003 then
                      if x = 192727135765700169170941 then 311 else 1
                    else
                      if x = 196420368574427137705003 then 2027 else 1
              else
                if x < 203876639480252358197203 then
                  if x < 199236347989495062343723 then
                    if x = 196420930896847494356863 then 80449 else 1
                  else
                    if x < 203876619026038760628223 then
                      if x = 199236347989495062343723 then 223 else 1
                    else
                      if x = 203876619026038760628223 then 5641 else 1
                else
                  if x < 207784125149507366158333 then
                    if x = 203876639480252358197203 then 69280171 else 1
                  else
                    if x < 207784125246264389402623 then
                      if x = 207784125149507366158333 then 191 else 1
                    else
                      if x = 207784125246264389402623 then 131 else 1
      else
        if x < 324298596154396507111423 then
          if x < 249497943247259221097983 then
            if x < 226365509517216311148301 then
              if x < 215671155808401042066943 then
                if x < 210762417715577026838527 then
                  if x < 210762396570537942004687 then
                    if x = 209248112456823281549311 then 1877 else 1
                  else
                    if x = 210762396570537942004687 then 28433 else 1
                else
                  if x < 215671152991853523583903 then
                    if x = 210762417715577026838527 then 487 else 1
                  else
                    if x < 215671155721251295407583 then
                      if x = 215671152991853523583903 then 187494041363 else 1
                    else
                      if x = 215671155721251295407583 then 412007 else 1
              else
                if x < 215671155821681003462527 then
                  if x < 215671155821571251715583 then
                    if x = 215671155808401042066943 then 199 else 1
                  else
                    if x < 215671155821680995966463 then
                      if x = 215671155821571251715583 then 19662581 else 1
                    else
                      if x = 215671155821680995966463 then 2381 else 1
                else
                  if x < 221213364816913747907071 then
                    if x = 215671155821681003462527 then 1213 else 1
                  else
                    if x < 222955284856147598638861 then
                      if x = 221213364816913747907071 then 9157 else 1
                    else
                      if x = 222955284856147598638861 then 181 else 1
            else
              if x < 228147999440662527373267 then
                if x < 228147996553481811918847 then
                  if x < 228147323814793212941143 then
                    if x = 226365509517216311148301 then 3511 else 1
                  else
                    if x < 228147996244311144473503 then
                      if x = 228147323814793212941143 then 109 else 1
                    else
                      if x = 228147996244311144473503 then 773 else 1
                else
                  if x < 228147999237731547037183 then
                    if x = 228147996553481811918847 then 332219 else 1
                  else
                    if x < 228147999432347470692127 then
                      if x = 228147999237731547037183 then 8693 else 1
                    else
                      if x = 228147999432347470692127 then 81953 else 1
              else
                if x < 235853524475924732444671 then
                  if x < 228147999524538938229247 then
                    if x = 228147999440662527373267 then 226379 else 1
                  else
                    if x < 228147999546902218537981 then
                      if x = 228147999524538938229247 then 354169 else 1
                    else
                      if x = 228147999546902218537981 then 260287474229 else 1
                else
                  if x < 241345953538115708125183 then
                    if x = 235853524475924732444671 then 191 else 1
                  else
                    if x < 241346643821732545625407 then
                      if x = 241345953538115708125183 then 1770089 else 1
                    else
                      if x = 241346643821732545625407 then 4108137251 else 1
          else
            if x < 285703172062980442431487 then
              if x < 270078779983181545209151 then
                if x < 264999808191244231753471 then
                  if x < 253314152462471160541183 then
                    if x = 249497943247259221097983 then 145709 else 1
                  else
                    if x = 253314152462471160541183 then 60105229 else 1
                else
                  if x < 264999811668179578867711 then
                    if x = 264999808191244231753471 then 2293 else 1
                  else
                    if x < 270078779857416312848383 then
                      if x = 264999811668179578867711 then 685001 else 1
                    else
                      if x = 270078779857416312848383 then 823 else 1
              else
                if x < 280330379295563882430463 then
                  if x < 278140195250919483333961 then
                    if x = 270078779983181545209151 then 353 else 1
                  else
                    if x < 278140195250919483334687 then
                      if x = 278140195250919483333961 then 547 else 1
                    else
                      if x = 278140195250919483334687 then 27809 else 1
                else
                  if x < 285702354544199734456831 then
                    if x = 280330379295563882430463 then 920509529 else 1
                  else
                    if x < 285702354659648125018111 then
                      if x = 285702354544199734456831 then 59883209 else 1
                    else
                      if x = 285702354659648125018111 then 4703 else 1
            else
              if x < 296547839116720531185427 then
                if x < 294230950348080114601471 then
                  if x < 285703172213596355428351 then
                    if x = 285703172062980442431487 then 271 else 1
                  else
                    if x < 287716154628132012130303 then
                      if x = 285703172213596355428351 then 29473 else 1
                    else
                      if x = 287716154628132012130303 then 137 else 1
                else
                  if x < 296546990686546881937171 then
                    if x = 294230950348080114601471 then 13121 else 1
                  else
                    if x < 296547799385952731057407 then
                      if x = 296546990686546881937171 then 5152557299 else 1
                    else
                      if x = 296547799385952731057407 then 101 else 1
              else
                if x < 304360890846288409525303 then
                  if x < 296547839236551432842047 then
                    if x = 296547839116720531185427 then 32003 else 1
                  else
                    if x < 304168376623256403372223 then
                      if x = 296547839236551432842047 then 462589 else 1
                    else
                      if x = 304168376623256403372223 then 2915791 else 1
                else
                  if x < 306563485920782461097983 then
                    if x = 304360890846288409525303 then 167 else 1
                  else
                    if x < 313703499376830906134527 then
                      if x = 306563485920782461097983 then 6253219393 else 1
                    else
                      if x = 313703499376830906134527 then 9697 else 1
        else
          if x < 385454266474039833264127 then
            if x < 348306959798090913021823 then
              if x < 331851635692490417242111 then
                if x < 331850681760855511789567 then
                  if x < 329258922780809682304753 then
                    if x = 324298596154396507111423 then 1481 else 1
                  else
                    if x = 329258922780809682304753 then 107 else 1
                else
                  if x < 331850686114909098672127 then
                    if x = 331850681760855511789567 then 12517 else 1
                  else
                    if x < 331851635254882250235661 then
                      if x = 331850686114909098672127 then 137 else 1
                    else
                      if x = 331851635254882250235661 then 90356129263 else 1
              else
                if x < 343059671805231820539847 then
                  if x < 331851635704585033613311 then
                    if x = 331851635692490417242111 then 22447 else 1
                  else
                    if x < 343058690303637377271751 then
                      if x = 331851635704585033613311 then 107 else 1
                    else
                      if x = 343058690303637377271751 then 281 else 1
                else
                  if x < 348306959635897845744127 then
                    if x = 343059671805231820539847 then 139 else 1
                  else
                    if x < 348306959776643895861247 then
                      if x = 348306959635897845744127 then 63067 else 1
                    else
                      if x = 348306959776643895861247 then 122930755217 else 1
            else
              if x < 364374736276240779882487 then
                if x < 351049664216420543627263 then
                  if x < 351048624472348985802751 then
                    if x = 348306959798090913021823 then 5252399153 else 1
                  else
                    if x < 351049628833393860558847 then
                      if x = 351048624472348985802751 then 34317709 else 1
                    else
                      if x = 351049628833393860558847 then 151 else 1
                else
                  if x < 364374699719827527475447 then
                    if x = 351049664216420543627263 then 2606393 else 1
                  else
                    if x < 364374736262960818661023 then
                      if x = 364374699719827527475447 then 5907761 else 1
                    else
                      if x = 364374736262960818661023 then 149 else 1
              else
                if x < 371358322476685646102527 then
                  if x < 364374741057026882336767 then
                    if x = 364374736276240779882487 then 127 else 1
                  else
                    if x < 371358322454008218779647 then
                      if x = 364374741057026882336767 then 461 else 1
                    else
                      if x = 371358322454008218779647 then 66943 else 1
                else
                  if x < 373974806455120808730451 then
                    if x = 371358322476685646102527 then 96911 else 1
                  else
                    if x < 373974806455120808735533 then
                      if x = 373974806455120808730451 then 4201 else 1
                    else
                      if x = 373974806455120808735533 then 2191433 else 1
          else
            if x < 431342268368112080572933 then
              if x < 407753238066938450542591 then
                if x < 392840737657016171899903 then
                  if x < 385454271531400338341887 then
                    if x = 385454266474039833264127 then 109 else 1
                  else
                    if x < 392840737498274634878143 then
                      if x = 385454271531400338341887 then 10006659199 else 1
                    else
                      if x = 392840737498274634878143 then 198901 else 1
                else
                  if x < 395609712613681516679167 then
                    if x = 392840737657016171899903 then 45427 else 1
                  else
                    if x < 404567556743354981875711 then
                      if x = 395609712613681516679167 then 8111 else 1
                    else
                      if x = 404567556743354981875711 then 19819 else 1
              else
                if x < 418231517856977554636807 then
                  if x < 415567061155199613753343 then
                    if x = 407753238066938450542591 then 15319 else 1
                  else
                    if x < 415568250299014732316671 then
                      if x = 415567061155199613753343 then 56921 else 1
                    else
                      if x = 415568250299014732316671 then 199 else 1
                else
                  if x < 418496224913646563098381 then
                    if x = 418231517856977554636807 then 11149 else 1
                  else
                    if x < 427972248494058732535807 then
                      if x = 418496224913646563098381 then 65239 else 1
                    else
                      if x = 427972248494058732535807 then 2411 else 1
            else
              if x < 456295993106963623826431 then
                if x < 431342311643362006925311 then
                  if x < 431342311442502590809843 then
                    if x = 431342268368112080572933 then 12487 else 1
                  else
                    if x < 431342311643361991932883 then
                      if x = 431342311442502590809843 then 1275199 else 1
                    else
                      if x = 431342311643361991932883 then 35480257 else 1
                else
                  if x < 456294693391369944890941 then
                    if x = 431342311643362006925311 then 1912679 else 1
                  else
                    if x < 456295953315259857502207 then
                      if x = 456294693391369944890941 then 876616303 else 1
                    else
                      if x = 456295953315259857502207 then 724187 else 1
              else
                if x < 456295999077174323707903 then
                  if x < 456295998458832980726791 then
                    if x = 456295993106963623826431 then 577 else 1
                  else
                    if x < 456295998881325054740983 then
                      if x = 456295998458832980726791 then 97711 else 1
                    else
                      if x = 456295998881325054740983 then 32411 else 1
                else
                  if x < 471707048951849464888831 then
                    if x = 456295999077174323707903 then 383083 else 1
                  else
                    if x < 478922069073372348414187 then
                      if x = 471707048951849464888831 then 15581 else 1
                    else
                      if x = 478922069073372348414187 then 483953 else 1
    else
      if x < 1021235386810885526779903 then
        if x < 702099328432483799662591 then
          if x < 604461179862108529098751 then
            if x < 540157559714557747789951 then
              if x < 482693288297578247487487 then
                if x < 482691907058639280545791 then
                  if x < 481945307501316001497043 then
                    if x = 478922069499359537897821 then 2029 else 1
                  else
                    if x = 481945307501316001497043 then 673 else 1
                else
                  if x < 482693281964391271497727 then
                    if x = 482691907058639280545791 then 313 else 1
                  else
                    if x < 482693287643465091250807 then
                      if x = 482693281964391271497727 then 4957 else 1
                    else
                      if x = 482693287643465091250807 then 5309 else 1
              else
                if x < 506628305160859509850111 then
                  if x < 498995886494518442196991 then
                    if x = 482693288297578247487487 then 49663 else 1
                  else
                    if x < 501015262361571125658907 then
                      if x = 498995886494518442196991 then 131 else 1
                    else
                      if x = 501015262361571125658907 then 95989 else 1
                else
                  if x < 510617692713748195703863 then
                    if x = 506628305160859509850111 then 1753 else 1
                  else
                    if x < 540156014278397236362367 then
                      if x = 510617692713748195703863 then 101 else 1
                    else
                      if x = 540156014278397236362367 then 114613 else 1
            else
              if x < 556280390501838966668407 then
                if x < 547899956991080122504063 then
                  if x < 540157559714832625675471 then
                    if x = 540157559714557747789951 then 17186921 else 1
                  else
                    if x < 540157559966363090419711 then
                      if x = 540157559714832625675471 then 716117 else 1
                    else
                      if x = 540157559966363090419711 then 147121223 else 1
                else
                  if x < 556280334712492356445027 then
                    if x = 547899956991080122504063 then 47897617 else 1
                  else
                    if x < 556280383223425072577023 then
                      if x = 556280334712492356445027 then 312737 else 1
                    else
                      if x = 556280383223425072577023 then 544182489563 else 1
              else
                if x < 593095678473102855376831 then
                  if x < 560660702321606591727487 then
                    if x = 556280390501838966668407 then 239583931 else 1
                  else
                    if x < 593095670727899007156223 then
                      if x = 560660702321606591727487 then 10259 else 1
                    else
                      if x = 593095670727899007156223 then 136769 else 1
                else
                  if x < 593095678488006860210047 then
                    if x = 593095678473102855376831 then 1306339 else 1
                  else
                    if x < 593095678509320942212531 then
                      if x = 593095678488006860210047 then 3121429 else 1
                    else
                      if x = 593095678509320942212531 then 347 else 1
          else
            if x < 648597192308462953048321 then
              if x < 627406990522074982761343 then
                if x < 626434769808839451164671 then
                  if x < 604462909807314587353087 then
                    if x = 604461179862108529098751 then 263 else 1
                  else
                    if x = 604462909807314587353087 then 2687 else 1
                else
                  if x < 627405195204117451977151 then
                    if x = 626434769808839451164671 then 5657 else 1
                  else
                    if x < 627406914403338009509887 then
                      if x = 627405195204117451977151 then 1553249 else 1
                    else
                      if x = 627406914403338009509887 then 374171199377 else 1
              else
                if x < 627406998731114695098367 then
                  if x < 627406998461821950276607 then
                    if x = 627406990522074982761343 then 563 else 1
                  else
                    if x < 627406998715348486012927 then
                      if x = 627406998461821950276607 then 223 else 1
                    else
                      if x = 627406998715348486012927 then 227 else 1
                else
                  if x < 627406998753981100976947 then
                    if x = 627406998731114695098367 then 10477 else 1
                  else
                    if x < 643937091377271345772543 then
                      if x = 627406998753981100976947 then 509 else 1
                    else
                      if x = 643937091377271345772543 then 317 else 1
            else
              if x < 663703204513135267619071 then
                if x < 658517845868265632431423 then
                  if x < 658517845561619364609991 then
                    if x = 648597192308462953048321 then 1601 else 1
                  else
                    if x < 658517845827717365612671 then
                      if x = 658517845561619364609991 then 13297 else 1
                    else
                      if x = 658517845827717365612671 then 397 else 1
                else
                  if x < 663701363521711023567871 then
                    if x = 658517845868265632431423 then 487 else 1
                  else
                    if x < 663701372205629010750463 then
                      if x = 663701363521711023567871 then 137 else 1
                    else
                      if x = 663701372205629010750463 then 6214447 else 1
              else
                if x < 663703271408832330334207 then
                  if x < 663703271100109170532351 then
                    if x = 663703204513135267619071 then 1187 else 1
                  else
                    if x < 663703271368302519123967 then
                      if x = 663703271100109170532351 then 169159 else 1
                    else
                      if x = 663703271368302519123967 then 373 else 1
                else
                  if x < 686119343000180529381121 then
                    if x = 663703271408832330334207 then 283 else 1
                  else
                    if x < 696613919271795691487743 then
                      if x = 686119343000180529381121 then 191237 else 1
                    else
                      if x = 696613919271795691487743 then 12198931879 else 1
        else
          if x < 885413500643748100437247 then
            if x < 785683723587437222426623 then
              if x < 747949612910241617471551 then
                if x < 728749408974666380458453 then
                  if x < 725812198199498727753727 then
                    if x = 702099328432483799662591 then 6857 else 1
                  else
                    if x = 725812198199498727753727 then 26993 else 1
                else
                  if x < 728749482114053764677631 then
                    if x = 728749408974666380458453 then 81359 else 1
                  else
                    if x < 736911789745068410273791 then
                      if x = 728749482114053764677631 then 3678097 else 1
                    else
                      if x = 736911789745068410273791 then 17551 else 1
              else
                if x < 770908543062800676683767 then
                  if x < 770908465720305508057087 then
                    if x = 747949612910241617471551 then 23029 else 1
                  else
                    if x < 770908532919983219646463 then
                      if x = 770908465720305508057087 then 67820277463 else 1
                    else
                      if x = 770908532919983219646463 then 2999 else 1
                else
                  if x < 785681474996549269756243 then
                    if x = 770908543062800676683767 then 109 else 1
                  else
                    if x < 785683723221574728286207 then
                      if x = 785681474996549269756243 then 9808961 else 1
                    else
                      if x = 785683723221574728286207 then 251 else 1
            else
              if x < 843049586282151768019327 then
                if x < 809135113457220315153343 then
                  if x < 791219425227363033357823 then
                    if x = 785683723587437222426623 then 541 else 1
                  else
                    if x < 809135032309079791200511 then
                      if x = 791219425227363033357823 then 212432741 else 1
                    else
                      if x = 809135032309079791200511 then 887 else 1
                else
                  if x < 815506557950316281377063 then
                    if x = 809135113457220315153343 then 8663 else 1
                  else
                    if x < 831134122310399227510783 then
                      if x = 815506557950316281377063 then 109549381297 else 1
                    else
                      if x = 831134122310399227510783 then 193 else 1
              else
                if x < 862684536736663168090111 then
                  if x < 843049670862308107354111 then
                    if x = 843049586282151768019327 then 134867 else 1
                  else
                    if x < 862682143405661496468583 then
                      if x = 843049670862308107354111 then 199 else 1
                    else
                      if x = 862682143405661496468583 then 635267 else 1
                else
                  if x < 862684623286724013846751 then
                    if x = 862684536736663168090111 then 29033 else 1
                  else
                    if x < 862684623286724013850111 then
                      if x = 862684623286724013846751 then 863 else 1
                    else
                      if x = 862684623286724013850111 then 1831 else 1
          else
            if x < 957844139444750010810367 then
              if x < 912591906630055310964223 then
                if x < 905462038068865244593207 then
                  if x < 885413500643748100439551 then
                    if x = 885413500643748100437247 then 337 else 1
                  else
                    if x < 905462038068404468834863 then
                      if x = 885413500643748100439551 then 6701 else 1
                    else
                      if x = 905462038068404468834863 then 577 else 1
                else
                  if x < 912589374842352657421303 then
                    if x = 905462038068865244593207 then 3987769 else 1
                  else
                    if x < 912589386816000021347383 then
                      if x = 912589374842352657421303 then 147617 else 1
                    else
                      if x = 912589386816000021347383 then 229 else 1
              else
                if x < 912591998187608874151927 then
                  if x < 912591997729389882768511 then
                    if x = 912591906630055310964223 then 247697 else 1
                  else
                    if x < 912591998098155752916991 then
                      if x = 912591997729389882768511 then 464311 else 1
                    else
                      if x = 912591998098155752916991 then 26993 else 1
                else
                  if x < 947231992865044492949683 then
                    if x = 912591998187608874151927 then 40422397049 else 1
                  else
                    if x < 957844138998719075795647 then
                      if x = 947231992865044492949683 then 2663 else 1
                    else
                      if x = 957844138998719075795647 then 137 else 1
            else
              if x < 965386576594665224536063 then
                if x < 965386576110428966895487 then
                  if x < 965386563479239392886783 then
                    if x = 957844139444750010810367 then 14247599 else 1
                  else
                    if x < 965386575286930182501631 then
                      if x = 965386563479239392886783 then 1237 else 1
                    else
                      if x = 965386575286930182501631 then 7529 else 1
                else
                  if x < 965386576145613338968063 then
                    if x = 965386576110428966895487 then 1251661 else 1
                  else
                    if x < 965386576535712771866623 then
                      if x = 965386576145613338968063 then 487 else 1
                    else
                      if x = 965386576535712771866623 then 383 else 1
              else
                if x < 1019652881511442468377601 then
                  if x < 1002030537906823926431743 then
                    if x = 965386576594665224536063 then 1171 else 1
                  else
                    if x < 1013253710899469064126463 then
                      if x = 1002030537906823926431743 then 709 else 1
                    else
                      if x = 1013253710899469064126463 then 617 else 1
                else
                  if x < 1021232362101378867789823 then
                    if x = 1019652881511442468377601 then 28820763001 else 1
                  else
                    if x < 1021235386335335741915377 then
                      if x = 1021232362101378867789823 then 1069 else 1
                    else
                      if x = 1021235386335335741915377 then 9721 else 1
      else
        if x < 1485433289907409176073783 then
          if x < 1254813871616326052575807 then
            if x < 1142809418638592500072447 then
              if x < 1080315119932726180836607 then
                if x < 1059999232764976927013887 then
                  if x < 1028430717751582224023383 then
                    if x = 1021235386810885526779903 then 211 else 1
                  else
                    if x = 1028430717751582224023383 then 173 else 1
                else
                  if x < 1059999246672718315470847 then
                    if x = 1059999232764976927013887 then 196135829 else 1
                  else
                    if x < 1080315117965695584462577 then
                      if x = 1059999246672718315470847 then 167 else 1
                    else
                      if x = 1080315117965695584462577 then 30671143 else 1
              else
                if x < 1112560669424984712900703 then
                  if x < 1087926709687624170852223 then
                    if x = 1080315119932726180836607 then 269 else 1
                  else
                    if x < 1087926709687624170867007 then
                      if x = 1087926709687624170852223 then 167 else 1
                    else
                      if x = 1087926709687624170867007 then 591158849 else 1
                else
                  if x < 1112560781003677933335847 then
                    if x = 1112560669424984712900703 then 797 else 1
                  else
                    if x < 1112560781003677933338751 then
                      if x = 1112560781003677933335847 then 293 else 1
                    else
                      if x = 1112560781003677933338751 then 2417 else 1
            else
              if x < 1186191357019245519043903 then
                if x < 1159193282226454725453823 then
                  if x < 1142812688854454141714431 then
                    if x = 1142809418638592500072447 then 192380627 else 1
                  else
                    if x < 1159193181137958681025783 then
                      if x = 1142812688854454141714431 then 241 else 1
                    else
                      if x = 1159193181137958681025783 then 773 else 1
                else
                  if x < 1186191341382758227594351 then
                    if x = 1159193282226454725453823 then 2689 else 1
                  else
                    if x < 1186191357019245519039283 then
                      if x = 1186191341382758227594351 then 197 else 1
                    else
                      if x = 1186191357019245519039283 then 5441 else 1
              else
                if x < 1245010302344056144647937 then
                  if x < 1208925819051679221284863 then
                    if x = 1186191357019245519043903 then 491 else 1
                  else
                    if x < 1243081036245741235754641 then
                      if x = 1208925819051679221284863 then 907 else 1
                    else
                      if x = 1243081036245741235754641 then 2551 else 1
                else
                  if x < 1254810280981362671176291 then
                    if x = 1245010302344056144647937 then 6917 else 1
                  else
                    if x < 1254810390408234903933007 then
                      if x = 1254810280981362671176291 then 6053 else 1
                    else
                      if x = 1254810390408234903933007 then 953 else 1
          else
            if x < 1372238687775430055363071 then
              if x < 1327406407845581313555007 then
                if x < 1254813996923643900552973 then
                  if x < 1254813981044149965553663 then
                    if x = 1254813871616326052575807 then 4532903027 else 1
                  else
                    if x < 1254813996923643900537727 then
                      if x = 1254813981044149965553663 then 3203 else 1
                    else
                      if x = 1254813996923643900537727 then 5273 else 1
                else
                  if x < 1254813997507962201964543 then
                    if x = 1254813996923643900552973 then 773 else 1
                  else
                    if x < 1327402727043422047158271 then
                      if x = 1254813997507962201964543 then 3469 else 1
                    else
                      if x = 1327402727043422047158271 then 3491 else 1
              else
                if x < 1327406541019529000942647 then
                  if x < 1327406409026270535216847 then
                    if x = 1327406407845581313555007 then 761 else 1
                  else
                    if x < 1327406541019529000939743 then
                      if x = 1327406409026270535216847 then 3469 else 1
                    else
                      if x = 1327406541019529000939743 then 488710937839 else 1
                else
                  if x < 1372234761214549509087007 then
                    if x = 1327406541019529000942647 then 47837 else 1
                  else
                    if x < 1372238687220927282159391 then
                      if x = 1372234761214549509087007 then 197 else 1
                    else
                      if x = 1372238687220927282159391 then 38917 else 1
            else
              if x < 1404198656865597736758163 then
                if x < 1404194497889395943211007 then
                  if x < 1372238687859925716038911 then
                    if x = 1372238687775430055363071 then 106390931 else 1
                  else
                    if x < 1393223852486769963173887 then
                      if x = 1372238687859925716038911 then 38921 else 1
                    else
                      if x = 1393223852486769963173887 then 369197 else 1
                else
                  if x < 1404194638767218665454911 then
                    if x = 1404194497889395943211007 then 149 else 1
                  else
                    if x < 1404198654962807538188287 then
                      if x = 1404194638767218665454911 then 151 else 1
                    else
                      if x = 1404198654962807538188287 then 5920252991 else 1
              else
                if x < 1457498964228107529347071 then
                  if x < 1451624396398997455507423 then
                    if x = 1404198656865597736758163 then 90938129729 else 1
                  else
                    if x < 1451624397074962740936703 then
                      if x = 1451624396398997455507423 then 257 else 1
                    else
                      if x = 1451624397074962740936703 then 223 else 1
                else
                  if x < 1485429039357057761804287 then
                    if x = 1457498964228107529347071 then 797 else 1
                  else
                    if x < 1485433287894540205683967 then
                      if x = 1485429039357057761804287 then 32610492853 else 1
                    else
                      if x = 1485433287894540205683967 then 853 else 1
        else
          if x < 1825183995458779765536781 then
            if x < 1673984899654586252389171 then
              if x < 1593890763061375247499007 then
                if x < 1541816911211171025349951 then
                  if x < 1529771073880057158340783 then
                    if x = 1485433289907409176073783 then 11489 else 1
                  else
                    if x = 1529771073880057158340783 then 179 else 1
                else
                  if x < 1541816931384418127250547 then
                    if x = 1541816911211171025349951 then 835973 else 1
                  else
                    if x < 1571367446346392433373183 then
                      if x = 1541816931384418127250547 then 683 else 1
                    else
                      if x = 1571367446346392433373183 then 2444828261 else 1
              else
                if x < 1631013115141962921519853 then
                  if x < 1593890783974051265466367 then
                    if x = 1593890763061375247499007 then 99348077561 else 1
                  else
                    if x < 1618270205740872938405887 then
                      if x = 1593890783974051265466367 then 107 else 1
                    else
                      if x = 1618270205740872938405887 then 3853 else 1
                else
                  if x < 1631013115900632591099103 then
                    if x = 1631013115141962921519853 then 150979 else 1
                  else
                    if x < 1662268245394852426022911 then
                      if x = 1631013115900632591099103 then 241 else 1
                    else
                      if x = 1662268245394852426022911 then 3759390997 else 1
            else
              if x < 1725369246572570013722623 then
                if x < 1725369246404325720358687 then
                  if x < 1722695444142422488376023 then
                    if x = 1673984899654586252389171 then 929 else 1
                  else
                    if x < 1725369223934828188671103 then
                      if x = 1722695444142422488376023 then 102893914117 else 1
                    else
                      if x = 1725369223934828188671103 then 161783 else 1
                else
                  if x < 1725369246572569983739903 then
                    if x = 1725369246404325720358687 then 5519 else 1
                  else
                    if x < 1725369246572570013709183 then
                      if x = 1725369246572569983739903 then 239 else 1
                    else
                      if x = 1725369246572570013709183 then 15233 else 1
              else
                if x < 1822355693989351130660863 then
                  if x < 1725369246572570013723967 then
                    if x = 1725369246572570013722623 then 6967 else 1
                  else
                    if x < 1783642278849180789112831 then
                      if x = 1725369246572570013723967 then 149 else 1
                    else
                      if x = 1783642278849180789112831 then 4846117 else 1
                else
                  if x < 1825178773632000042696703 then
                    if x = 1822355693989351130660863 then 107 else 1
                  else
                    if x < 1825183972427854495305727 then
                      if x = 1825178773632000042696703 then 3371 else 1
                    else
                      if x = 1825183972427854495305727 then 493607 else 1
          else
            if x < 2004061049446284502635631 then
              if x < 1930767628304925665000503 then
                if x < 1886828195807397859553503 then
                  if x < 1825183996375217748303871 then
                    if x = 1825183995458779765536781 then 12911 else 1
                  else
                    if x < 1886828195691216326124223 then
                      if x = 1825183996375217748303871 then 751 else 1
                    else
                      if x = 1886828195691216326124223 then 277 else 1
                else
                  if x < 1915688277997438151591287 then
                    if x = 1886828195807397859553503 then 179281 else 1
                  else
                    if x < 1915688278889500021620031 then
                      if x = 1915688277997438151591287 then 163 else 1
                    else
                      if x = 1915688278889500021620031 then 233 else 1
              else
                if x < 1988403612703676244691933 then
                  if x < 1930772958583666233073663 then
                    if x = 1930767628304925665000503 then 136951 else 1
                  else
                    if x < 1930772959363865020596223 then
                      if x = 1930772958583666233073663 then 19541 else 1
                    else
                      if x = 1930772959363865020596223 then 199 else 1
                else
                  if x < 1995983545978073768787967 then
                    if x = 1988403612703676244691933 then 709 else 1
                  else
                    if x < 2004060874753372326609343 then
                      if x = 1995983545978073768787967 then 6790831 else 1
                    else
                      if x = 2004060874753372326609343 then 163 else 1
            else
              if x < 2160624056240510491829791 then
                if x < 2119998252915360159856183 then
                  if x < 2042470772671710865915903 then
                    if x = 2004061049446284502635631 then 379 else 1
                  else
                    if x < 2042470773621771053563903 then
                      if x = 2042470772671710865915903 then 3217327481 else 1
                    else
                      if x = 2042470773621771053563903 then 31452079 else 1
                else
                  if x < 2119998493345436630940991 then
                    if x = 2119998252915360159856183 then 947 else 1
                  else
                    if x < 2119998493422701860880383 then
                      if x = 2119998493345436630940991 then 1220176879 else 1
                    else
                      if x = 2119998493422701860880383 then 13567794073 else 1
              else
                if x < 2160630238726289595888127 then
                  if x < 2160624057113588945449471 then
                    if x = 2160624056240510491829791 then 137 else 1
                  else
                    if x < 2160624057245529963233791 then
                      if x = 2160624057113588945449471 then 127 else 1
                    else
                      if x = 2160624057245529963233791 then 14112743 else 1
                else
                  if x < 2225121338849969425780111 then
                    if x = 2160630238726289595888127 then 193 else 1
                  else
                    if x < 2225121562007355866673631 then
                      if x = 2225121338849969425780111 then 59921 else 1
                    else
                      if x = 2225121562007355866673631 then 401 else 1

private def witness (x : ℕ) : ℕ :=
  match smallDivisors.find? (fun d => x % d == 0) with
  | some d => d
  | none => extraWitness x

private def cell (keep : ℕ → Bool) (x : ℕ) : Bool :=
  let d := witness x
  decide (2 ≤ d ∧ d < x ∧ d ∣ x) || keep x

private def rowOK (keep : ℕ → Bool) (cap d j : ℕ) : Bool :=
  let base := 11 ^ j * d
  let lo := ((nearSixFloor + 1) / base).log2
  let hi := (cap / base).log2
  (List.range (hi - lo)).all fun i =>
    cell keep (2 ^ (i + lo + 1) * base - 1)

private theorem row_accepts {keep : ℕ → Bool} {cap x a j d : ℕ}
    (hx : x.Prime) (hLo : nearSixFloor < x) (hHi : x < cap) (ha : 1 ≤ a)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) (hRow : rowOK keep cap d j = true) :
    keep x = true := by
  let base := 11 ^ j * d
  let lo := ((nearSixFloor + 1) / base).log2
  let hi := (cap / base).log2
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hShape)
  have hBase : 0 < base := Nat.mul_pos (by positivity) hdPos
  have hPower : (2 : ℕ) ^ a * base = x + 1 := by
    simpa only [base, Nat.mul_assoc] using hShape.symm
  have hTooSmall : ¬ (2 : ℕ) ^ a ≤ (nearSixFloor + 1) / base := by
    intro hBad
    have hMul := (Nat.le_div_iff_mul_le hBase).mp hBad
    rw [hPower] at hMul
    exact (not_le_of_gt (Nat.add_lt_add_right hLo 1)) hMul
  have hLower : lo < a := by
    change ((nearSixFloor + 1) / base).log2 < a
    by_cases hZero : (nearSixFloor + 1) / base = 0
    · simpa [hZero] using (show 0 < a from by omega)
    · exact lt_of_not_ge (fun h => hTooSmall ((Nat.le_log2 hZero).mp h))
  have hBound : (2 : ℕ) ^ a ≤ cap / base :=
    (Nat.le_div_iff_mul_le hBase).mpr (hPower.le.trans (Nat.succ_le_of_lt hHi))
  have hCapPos : 0 < cap / base := (by positivity : 0 < (2 : ℕ) ^ a).trans_le hBound
  have hUpper : a ≤ hi := (Nat.le_log2 hCapPos.ne').mpr hBound
  change (List.range (hi - lo)).all
    (fun i => cell keep (2 ^ (i + lo + 1) * base - 1)) = true at hRow
  have hAt := List.all_eq_true.mp hRow (a - lo - 1) (List.mem_range.mpr (by omega))
  have hIndex : a - lo - 1 + lo + 1 = a := by omega
  have hCell : cell keep x = true := by
    simpa only [hIndex, hPower, Nat.add_sub_cancel] using hAt
  unfold cell at hCell
  rcases Bool.or_eq_true_iff.mp hCell with hFactor | hPass
  · obtain ⟨hdLo, hdHi, hDiv⟩ := of_decide_eq_true hFactor
    rcases (Nat.dvd_prime hx).mp hDiv with hOne | hEq <;> omega
  · exact hPass

private theorem checked_core {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    ∀ d ∈ multipliers (insert c (free b)) fourthLimit, ∀ j : Fin 24,
      rowOK (fun x => decide (x ∈ nearSixCoreList b c 3)) fourthLimit d j = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

private theorem checked_sources {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    ∀ d ∈ nearSixParents b c 3, ∀ j : Fin 5,
      rowOK (fun x => decide ((d,x) ∈ nearSixSourceList b c 3)) fourthLimit d j = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

/-- A successor with at most two free factors from the enlarged core occurs in the core list. -/
theorem near_six_core_cases {b c x a j : ℕ} {rank : Fin 4} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hx : x.Prime)
    (hLo : nearSixFloor < x) (hHi : x < nearSixLimit rank)
    (hF : F ⊆ insert c (free b)) (hCard : F.card ≤ 2) (ha : 1 ≤ a)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    x ∈ nearSixCoreCandidates b c rank := by
  let d := ∏ d ∈ F, d
  change x + 1 = 2 ^ a * 11 ^ j * d at hShape
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hShape)
  have hMax := hHi.trans_le (nearSixLimit_le_fourth rank)
  have hSucc := Nat.succ_le_of_lt hMax
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hTwice : 2 * d ≤ fourthLimit := by
    calc
      _ ≤ 2 ^ a * d := Nat.mul_le_mul_right d hTwo
      _ ≤ 2 ^ a * 11 ^ j * d := Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right _ (by positivity))
      _ ≤ _ := hShape ▸ hSucc
  have hd : d ∈ multipliers (insert c (free b)) fourthLimit :=
    Finset.mem_filter.mpr ⟨prod_mem_mulChoices hF hCard, hdPos, hTwice⟩
  have hj : j < 24 := by
    by_contra! h
    have hJ : 11 ^ j ≤ x + 1 := by
      rw [hShape]
      exact (Nat.le_mul_of_pos_left (11 ^ j) (by positivity)).trans
        (Nat.le_mul_of_pos_right _ hdPos)
    exact (by decide +kernel : ¬ (11 : ℕ) ^ 24 ≤ fourthLimit)
      ((Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h).trans (hJ.trans hSucc))
  have hMem := row_accepts hx hLo hMax ha hShape (checked_core hb hc d hd ⟨j,hj⟩)
  exact near_six_core_restrict hb hc (List.mem_toFinset.mpr (of_decide_eq_true hMem)) hHi

/-- A successor with one earlier exterior prime factor occurs in the source-pair list. -/
theorem near_six_source_cases {b c d x a j : ℕ} {rank : Fin 4}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hx : x.Prime)
    (hLo : nearSixFloor < x) (hHi : x < nearSixLimit rank)
    (hd : d ∈ nearSixParents b c rank) (ha : 1 ≤ a)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) :
    (d,x) ∈ nearSixSourcePairs b c rank := by
  have hMax := hHi.trans_le (nearSixLimit_le_fourth rank)
  have hSucc := Nat.succ_le_of_lt hMax
  have hDFloor := near_six_parent_floor hb hc hd
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hj : j < 5 := by
    by_contra! h
    have hJ : 2 * 11 ^ j * nearSixFloor ≤ x + 1 := by
      rw [hShape]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hTwo) hDFloor
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    exact (by decide +kernel : ¬ 2 * 11 ^ 5 * nearSixFloor ≤ fourthLimit)
      ((Nat.mul_le_mul_right nearSixFloor (Nat.mul_le_mul_left 2 hPow)).trans (hJ.trans hSucc))
  have hMem := row_accepts hx hLo hMax ha hShape
    (checked_sources hb hc d (near_six_parent_at_fourth hb hc hd) ⟨j,hj⟩)
  exact near_six_source_restrict hb hc (List.mem_toFinset.mpr (of_decide_eq_true hMem)) hd hHi

end OMA.Erdos1052Z11NearSixCandidates
