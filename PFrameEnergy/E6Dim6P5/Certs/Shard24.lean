module

public import PFrameEnergy.E6Dim6P5.SlackData

/-!
# Search trees for `E₆ + E₆*` (generated)
-/

@[expose] public section

set_option maxRecDepth 100000

namespace PFrameEnergy.E6Dim6P5

open Chk

theorem cm_022 : start Rm Dm 4913 0 2 2 (chk Bm
(.cut 10 (.sp 0 (.quad 283 2048 2048 61813580135535378433) .pos))) = true := by
  decide +kernel

theorem cm_125 : start Rm Dm 4913 1 2 5 (chk Bm
(.cut 13 (.sp 2 (.cut 11 (.cut 10 (.sp 0 (.cut 9 (.sp 2 (.quad 148 0 711 46724397866413907969)
(.quad 0 0 734 81549121543993360385))) (.quad 302 0 171 104037608556266536961)))) (.cut 11 (.sp 1
(.cut 10 (.sp 0 (.quad 0 347 163 92243223928143642625) (.quad 0 0 0 130646191253662269441)))
(.cut 10 (.sp 0 (.quad 0 0 0 118751532881742905345) (.quad 0 0 0 173956730417630674945)))))))) = true := by
  decide +kernel

theorem cp_155 : start Rp Dp 4913 1 5 5 (chk Bp
(.cut 18 (.cut 17 (.sp 2 (.cut 16 (.sp 1 (.cut 13 (.sp 1 (.cut 12 (.sp 2 (.sp 0 (.cut 8 (.sp 2
(.quad 2048 0 449 3313970749907429377) (.quad 2048 91 57 4320471108251056129))) (.cut 9 (.sp 2
(.cut 8 (.sp 1 (.quad 2048 0 0 282999082532812833) .ord1)) (.quad 2048 294 0
1556750331111449345)))) (.cut 10 (.sp 0 (.quad 0 331 0 5946459670077919233) (.quad 2048 535 0
4186007818931736065))))) (.cut 11 (.sp 2 .ord1 (.cut 10 (.sp 0 (.quad 0 0 0 5757301078919288833)
(.quad 2048 0 0 9330251376133150721))))))) .ord1)) (.cut 14 (.sp 1 (.cut 12 (.sp 1 (.cut 11 (.sp
2 (.quad 0 313 175 37574619704620392449) (.quad 0 0 0 39444468399758655489))) (.cut 11 (.sp 2
(.quad 0 0 0 47232892898219352065) (.cut 10 (.sp 0 (.quad 153 0 0 10708274448244826113) (.quad
2048 0 0 22195203007291416577))))))) (.cut 12 (.sp 2 (.cut 11 (.sp 0 (.cut 10 (.sp 1 (.quad 218 0
0 12463435363866867713) .ord1)) (.quad 0 0 0 27806640515121803265))) (.cut 11 (.sp 0 (.cut 10
(.sp 1 (.quad 602 0 0 28024106319524171777) (.quad 868 0 0 65039463782584508417))) (.cut 10 (.cut
9 (.sp 1 (.quad 951 0 0 22340854495698587649) (.quad 949 0 0 44710270585974800385)))))))))))))) = true := by
  decide +kernel

theorem cp_356 : start Rp Dp 4913 3 5 6 (chk Bp
(.cut 15 (.sp 1 (.cut 13 (.sp 2 (.cut 10 (.sp 1 (.cut 9 (.sp 0 (.cut 8 (.sp 2 (.quad 2048 475 0
9691965483953793025) (.quad 2048 183 0 14095411844550950913))) (.cut 8 (.cut 7 (.sp 2 (.cut 6
(.sp 1 (.quad 1706 0 191 0) (.quad 1589 0 0 532253142897570497))) (.quad 1727 0 175 0)))))) (.cut
9 (.sp 0 (.quad 2048 534 0 29588048503710908417) (.cut 8 (.sp 2 (.quad 1397 0 0
5099472140998622209) (.quad 1770 0 0 5787783025708701697))))))) (.cut 11 (.sp 1 (.cut 10 (.sp 0
(.quad 2048 272 0 34395593575874260993) (.quad 1921 358 0 3916411112268218369))) (.quad 2048 494
0 69860516493763690497))))) (.cut 14 (.sp 2 (.cut 11 (.sp 1 (.cut 10 (.sp 0 (.quad 2048 250 0
56609197348808024065) (.quad 1186 0 0 35156334173875642369))) (.quad 1999 629 0
98315037822271881217))) (.cut 12 (.sp 1 (.quad 2048 263 0 165326720318977474561) (.quad 2048 167
0 345311916139769167873)))))))) = true := by
  decide +kernel

theorem cp_777 : start Rp Dp 4913 7 7 7 (chk Bp
(.cut 21 (.sp 0 (.cut 18 (.sp 1 (.cut 15 (.sp 2 (.cut 12 (.sp 1 (.quad 0 0 0 0) (.quad 0 0 0 0)))
(.cut 13 (.sp 2 .pos (.cut 12 (.sp 0 (.quad 813 481 2048 5198941595655867465729) .pos)))))) (.cut
16 (.sp 2 .ord1 (.cut 14 (.sp 2 (.cut 12 (.sp 1 .pos .ord1)) (.cut 13 (.sp 1 (.quad 1485 0 2048
4908259165728043696129) (.quad 2048 817 1024 6822689155895004233729))))))))) (.cut 20 (.sp 1
.ord0 (.cut 19 (.sp 2 .ord1 (.cut 17 (.sp 0 (.cut 14 (.sp 2 .pos (.cut 12 (.sp 1 .pos (.quad 2048
2032 1024 4425512223137423425537))))) (.cut 16 (.sp 1 .ord0 (.cut 15 (.sp 2 .ord1 (.cut 13 (.sp 0
(.cut 11 (.sp 2 .pos (.quad 2048 2048 2048 937904982521624133633))) (.cut 12 (.sp 1 .ord0 (.cut
11 (.sp 2 .ord1 (.cut 10 (.sp 0 (.quad 2048 2048 2048 0) (.sp 1 .ord0 (.cut 9 (.sp 2 .ord1 (.sp 0
(.quad 2048 2048 2048 0) (.cut 8 (.sp 1 .ord0 (.sp 2 .ord1 (.cut 7 (.sp 0 .pos (.sp 1 .ord0 (.sp
2 .ord1 (.cut 6 (.sp 0 .pos (.sp 1 .ord0 (.sp 2 .ord1 (.con 0))))))))))))))))))))))))))))))))))))) = true := by
  decide +kernel

end PFrameEnergy.E6Dim6P5
