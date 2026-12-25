module

public import PFrameEnergy.E6Dim6P5.SlackData

/-!
# Search trees for `E₆ + E₆*` (generated)
-/

@[expose] public section

set_option maxRecDepth 100000

namespace PFrameEnergy.E6Dim6P5

open Chk

theorem cm_456 : start Rm Dm 4913 4 5 6 (chk Bm
.out) = true := by
  decide +kernel

theorem cp_004 : start Rp Dp 4913 0 0 4 (chk Bp
(.cut 21 (.sp 2 (.cut 18 (.sp 0 (.cut 16 (.sp 1 (.cut 14 (.sp 2 (.sp 0 (.cut 12 (.sp 1 (.cut 11
(.sp 2 (.sp 0 (.cut 10 (.sp 1 (.cut 9 (.sp 2 (.sp 0 (.cut 8 (.sp 1 (.cut 7 (.sp 2 (.sp 0 (.sp 1
(.cut 6 (.sp 2 (.sp 0 (.sp 1 (.cut 5 (.sp 2 (.sp 0 (.sp 1 (.sp 2 (.sp 0 (.sp 1 (.sp 2 (.sp 0 (.sp
1 (.sp 2 (.con 6) (.quad 0 0 0 0)) (.quad 1802 0 0 0)) (.quad 0 903 0 0)) (.quad 0 0 0 0)) (.quad
1791 0 0 0)) (.quad 0 899 0 0)) (.quad 0 0 0 0)) (.quad 1771 0 0 0)) (.quad 0 892 0 0)) (.quad 0
0 0 0))) (.quad 1735 0 0 0)) (.quad 0 878 0 0)) (.quad 0 0 0 0))) (.quad 1677 0 0 0)) (.quad 0
851 0 0)) (.cut 6 (.sp 0 (.sp 1 (.quad 0 0 0 0) (.quad 1616 0 0 0)) (.quad 0 820 0 0))))) (.quad
1600 0 0 0))) (.quad 0 799 0 0)) (.cut 7 (.sp 0 (.cut 6 (.sp 1 (.quad 0 0 0 0) (.quad 1539 0 0
0))) (.quad 0 768 0 0))))) (.quad 1533 0 0 0))) (.cut 7 (.sp 1 .ord0 (.quad 0 0 0 0)))) (.cut 8
(.sp 0 (.cut 7 (.sp 1 (.sp 0 (.quad 172 0 0 0) (.quad 0 743 0 0)) (.quad 1442 0 0 0))) (.quad 0
640 0 0))))) (.quad 1385 0 378 41545899604597585))) (.cut 8 (.sp 1 .ord0 (.quad 0 0 497
20726222395923897)))) (.cut 10 (.cut 9 (.sp 0 (.cut 8 (.sp 1 (.sp 0 (.cut 7 (.sp 1 (.quad 722 722
0 83061320175266497) .pos)) (.quad 0 691 0 76762399173262593)) .pos)) (.sp 1 .ord0 .pos))))))
(.cut 9 (.sp 0 (.cut 8 (.sp 2 (.quad 141 0 1627 323217948612839489) (.quad 610 0 988
317535725995421697))) (.cut 8 (.sp 2 (.quad 305 0 1455 328912997107139265) .pos)))))) (.cut 10
(.sp 1 .ord0 (.cut 8 (.sp 0 (.quad 0 0 2048 26942784105808297) (.quad 0 0 2048
156192902130472449))))))) (.cut 20 (.sp 2 (.cut 13 (.sp 0 (.cut 11 (.sp 1 (.cut 10 (.sp 0 (.cut 9
(.sp 1 (.cut 8 (.sp 0 (.cut 7 (.sp 1 (.sp 0 (.cut 6 (.sp 1 .pos .pos)) (.quad 732 1093 2048
103867713537895969)) (.quad 1417 0 2048 95315891549577041))) (.cut 7 (.sp 1 .ord0 .pos)))) (.quad
1772 0 2048 75445865389739233))) (.cut 9 (.sp 1 .ord0 (.quad 0 0 2048 21161964923048793)))))
(.cut 9 (.sp 0 (.quad 1479 0 1108 490877973400690817) (.quad 904 0 1849 180668289799191617)))))
(.cut 10 (.sp 1 .ord0 (.cut 8 (.sp 1 (.quad 0 0 2048 40124495741747169) (.quad 0 0 1945
155814902443551361))))))) (.cut 19 (.sp 0 (.cut 17 (.sp 1 (.cut 15 (.sp 2 (.cut 11 (.sp 0 (.cut
10 (.sp 1 (.cut 9 (.sp 1 (.cut 8 (.sp 0 (.cut 7 (.sp 0 (.sp 1 (.cut 6 (.sp 2 (.quad 775 775 2048
0) (.sp 1 (.sp 0 (.quad 762 762 2048 0) .ord0) (.quad 913 0 2048 0)))) (.quad 1656 0 2048 0))
(.cut 6 (.sp 1 .ord0 (.quad 0 0 2048 0))))) .ord0)) (.cut 7 (.sp 0 (.quad 1545 0 2048 0) (.quad 0
0 2048 0))))) (.quad 1739 0 2048 0))) (.cut 8 (.sp 1 .ord0 (.quad 0 0 1654 0))))) (.cut 14 (.sp 0
(.cut 13 (.sp 1 (.cut 12 (.sp 2 (.sp 0 (.cut 11 (.sp 1 (.cut 10 (.sp 2 (.sp 0 (.cut 9 (.sp 1
(.cut 8 (.sp 2 (.cut 6 (.sp 0 (.sp 1 (.cut 5 (.sp 0 (.sp 1 (.quad 616 616 2048 0) (.quad 1809 0
2048 0)) (.quad 0 927 2048 0))) (.quad 1698 0 2048 0)) (.quad 0 880 2048 0))) (.sp 0 (.cut 7 (.sp
1 (.sp 2 (.sp 0 (.cut 6 (.sp 1 (.sp 0 (.cut 5 (.sp 1 (.sp 0 (.sp 1 (.sp 2 (.quad 1310 1310 2048
0) (.sp 0 (.quad 386 189 2048 0) (.quad 0 943 2048 0))) (.quad 1857 0 1965 0)) (.quad 0 936 1961
0)) (.quad 1826 0 1731 0))) (.quad 0 926 1720 0)) (.quad 1771 0 1300 0))) (.quad 0 908 1269 0))
(.sp 0 (.cut 6 (.sp 1 (.sp 2 (.sp 0 (.cut 5 (.sp 1 (.sp 2 (.sp 0 (.sp 1 (.sp 2 (.sp 0 (.sp 1 (.sp
2 (.sp 0 (.cut 4 (.sp 1 (.sp 2 (.quad 392 392 2048 0) (.con 8)) (.quad 1880 0 1293 0))) (.quad 0
942 1291 0)) (.sp 0 (.cut 4 (.sp 1 (.con 8) (.quad 1858 0 0 0))) (.quad 0 931 0 0))) (.quad 1871
0 166 0)) (.quad 0 939 161 0)) (.sp 0 (.quad 0 0 0 0) (.quad 0 913 0 0))) (.quad 1843 0 0 0))
(.quad 0 929 0 0)) (.quad 0 0 0 0)) (.quad 1806 0 0 0))) (.quad 0 916 0 0)) (.cut 5 (.sp 0 (.quad
2 0 0 0) (.quad 0 888 0 0)))) (.quad 1749 0 0 0))) (.quad 0 897 0 0))) (.quad 1682 0 288 0)))
(.quad 0 875 256 0)))) (.quad 1576 0 818 0))) (.quad 0 816 780 0)) (.cut 8 (.sp 0 (.cut 7 (.sp 1
(.cut 6 (.sp 0 (.sp 1 (.cut 5 (.sp 0 (.sp 1 (.quad 0 0 0 0) (.quad 1695 0 0 0)) (.quad 0 870 0
0))) (.quad 1639 0 0 0)) (.quad 0 851 0 0))) (.quad 1545 0 0 0))) (.quad 0 799 0 0))))) (.quad
1484 0 148 0))) (.cut 7 (.sp 1 .ord0 (.quad 0 0 110 0)))) (.cut 9 (.sp 0 (.cut 8 (.sp 1 (.cut 7
(.sp 0 (.cut 6 (.sp 1 (.quad 0 0 0 0) (.quad 1497 0 0 0))) (.quad 0 769 0 0))) (.quad 1436 0 0
0))) (.quad 0 678 0 0))))) (.quad 1675 0 0 0))) (.cut 8 (.sp 1 .ord0 (.quad 0 0 54 0))))))) (.cut
9 (.sp 0 (.cut 8 (.sp 1 .pos .pos)) (.quad 1160 0 788 130752867927049585))))) (.cut 10 (.sp 1
.ord0 (.quad 0 0 1139 0)))))))))) = true := by
  decide +kernel

theorem cp_037 : start Rp Dp 4913 0 3 7 (chk Bp
(.cut 17 (.cut 16 (.sp 2 (.cut 14 (.sp 2 (.cut 13 (.sp 0 (.cut 11 (.sp 1 (.quad 2048 0 462
95297519187840909313) (.quad 2048 0 350 285569157084990570497))) (.cut 11 (.sp 1 (.cut 8 (.sp 2
(.quad 2048 349 678 12277007612561158145) (.quad 2048 0 810 11908122054305785857))) (.quad 2048 0
605 109120588211802243073))))) (.cut 13 (.sp 0 (.cut 11 (.sp 2 (.quad 2048 0 859
377601651745985331201) (.quad 2048 0 867 461022648751222030337))) (.cut 11 (.sp 2 (.sp 1 (.quad
2048 0 593 17976409462093615105) (.quad 2048 0 158 89842500169534455809)) (.quad 2048 0 1303
109011550209838727169))))))) (.cut 15 (.sp 2 (.cut 14 (.sp 0 (.cut 12 (.sp 2 (.quad 2048 0 869
588577704600612175873) (.quad 2048 0 862 789907224719719923713))) (.cut 12 (.sp 2 (.quad 2048 0
1234 190699441068173426689) (.quad 2048 0 1177 327054865595429289985))))) (.cut 14 (.sp 0 .out
(.cut 12 (.sp 1 (.quad 2048 0 498 401497294674321408001) .out)))))))))) = true := by
  decide +kernel

theorem cp_066 : start Rp Dp 4913 0 6 6 (chk Bp
(.cut 18 (.cut 17 (.sp 1 (.cut 16 (.sp 2 (.cut 14 (.sp 0 .out (.cut 12 (.sp 2 (.cut 11 (.sp 1
(.quad 1467 0 0 732241626559575752705) .ord1)) .out)))) .out)) .out)))) = true := by
  decide +kernel

theorem cp_236 : start Rp Dp 4913 2 3 6 (chk Bp
(.cut 12 (.sp 2 .pos (.cut 11 (.sp 1 .pos (.cut 10 (.sp 0 .pos .pos))))))) = true := by
  decide +kernel

end PFrameEnergy.E6Dim6P5
