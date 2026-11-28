module

public import IntervalLCM.Dilation

public section

namespace Erdos677

open Finset

set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option exponentiation.threshold 12000

theorem scale_small {k : ℕ} (hk : k < 7224) : lcmInterval 0 k * 100^k ≤ 298^k := by
  by_cases split349 : k < 349
  · by_cases split61 : k < 61
    · by_cases split19 : k < 19
      · by_cases split9 : k < 9
        · by_cases split4 : k < 4
          · by_cases split2 : k < 2
            · exact scale_band (a := 0) (b := 1) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 2) (b := 3) (by omega) (by omega) (by decide +kernel)
          · by_cases split7 : k < 7
            · exact scale_band (a := 4) (b := 6) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 7) (b := 8) (by omega) (by omega) (by decide +kernel)
        · by_cases split13 : k < 13
          · by_cases split11 : k < 11
            · exact scale_band (a := 9) (b := 10) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 11) (b := 12) (by omega) (by omega) (by decide +kernel)
          · by_cases split17 : k < 17
            · exact scale_band (a := 13) (b := 16) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 17) (b := 18) (by omega) (by omega) (by decide +kernel)
      · by_cases split37 : k < 37
        · by_cases split29 : k < 29
          · by_cases split23 : k < 23
            · exact scale_band (a := 19) (b := 22) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 23) (b := 28) (by omega) (by omega) (by decide +kernel)
          · by_cases split31 : k < 31
            · exact scale_band (a := 29) (b := 30) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 31) (b := 36) (by omega) (by omega) (by decide +kernel)
        · by_cases split47 : k < 47
          · by_cases split43 : k < 43
            · exact scale_band (a := 37) (b := 42) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 43) (b := 46) (by omega) (by omega) (by decide +kernel)
          · by_cases split53 : k < 53
            · exact scale_band (a := 47) (b := 52) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 53) (b := 60) (by omega) (by omega) (by decide +kernel)
    · by_cases split151 : k < 151
      · by_cases split101 : k < 101
        · by_cases split79 : k < 79
          · by_cases split71 : k < 71
            · exact scale_band (a := 61) (b := 70) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 71) (b := 78) (by omega) (by omega) (by decide +kernel)
          · by_cases split89 : k < 89
            · exact scale_band (a := 79) (b := 88) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 89) (b := 100) (by omega) (by omega) (by decide +kernel)
        · by_cases split121 : k < 121
          · by_cases split109 : k < 109
            · exact scale_band (a := 101) (b := 108) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 109) (b := 120) (by omega) (by omega) (by decide +kernel)
          · by_cases split137 : k < 137
            · exact scale_band (a := 121) (b := 136) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 137) (b := 150) (by omega) (by omega) (by decide +kernel)
      · by_cases split223 : k < 223
        · by_cases split181 : k < 181
          · by_cases split167 : k < 167
            · exact scale_band (a := 151) (b := 166) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 167) (b := 180) (by omega) (by omega) (by decide +kernel)
          · by_cases split197 : k < 197
            · exact scale_band (a := 181) (b := 196) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 197) (b := 222) (by omega) (by omega) (by decide +kernel)
        · by_cases split269 : k < 269
          · by_cases split241 : k < 241
            · exact scale_band (a := 223) (b := 240) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 241) (b := 268) (by omega) (by omega) (by decide +kernel)
          · by_cases split293 : k < 293
            · exact scale_band (a := 269) (b := 292) (by omega) (by omega) (by decide +kernel)
            · by_cases split317 : k < 317
              · exact scale_band (a := 293) (b := 316) (by omega) (by omega) (by decide +kernel)
              · exact scale_band (a := 317) (b := 348) (by omega) (by omega) (by decide +kernel)
  · by_cases split1621 : k < 1621
    · by_cases split727 : k < 727
      · by_cases split503 : k < 503
        · by_cases split421 : k < 421
          · by_cases split383 : k < 383
            · exact scale_band (a := 349) (b := 382) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 383) (b := 420) (by omega) (by omega) (by decide +kernel)
          · by_cases split461 : k < 461
            · exact scale_band (a := 421) (b := 460) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 461) (b := 502) (by omega) (by omega) (by decide +kernel)
        · by_cases split613 : k < 613
          · by_cases split557 : k < 557
            · exact scale_band (a := 503) (b := 556) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 557) (b := 612) (by omega) (by omega) (by decide +kernel)
          · by_cases split661 : k < 661
            · exact scale_band (a := 613) (b := 660) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 661) (b := 726) (by omega) (by omega) (by decide +kernel)
      · by_cases split1051 : k < 1051
        · by_cases split881 : k < 881
          · by_cases split809 : k < 809
            · exact scale_band (a := 727) (b := 808) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 809) (b := 880) (by omega) (by omega) (by decide +kernel)
          · by_cases split967 : k < 967
            · exact scale_band (a := 881) (b := 966) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 967) (b := 1050) (by omega) (by omega) (by decide +kernel)
        · by_cases split1259 : k < 1259
          · by_cases split1151 : k < 1151
            · exact scale_band (a := 1051) (b := 1150) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 1151) (b := 1258) (by omega) (by omega) (by decide +kernel)
          · by_cases split1381 : k < 1381
            · exact scale_band (a := 1259) (b := 1380) (by omega) (by omega) (by decide +kernel)
            · by_cases split1499 : k < 1499
              · exact scale_band (a := 1381) (b := 1498) (by omega) (by omega) (by decide +kernel)
              · exact scale_band (a := 1499) (b := 1620) (by omega) (by omega) (by decide +kernel)
    · by_cases split3307 : k < 3307
      · by_cases split2309 : k < 2309
        · by_cases split1931 : k < 1931
          · by_cases split1759 : k < 1759
            · exact scale_band (a := 1621) (b := 1758) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 1759) (b := 1930) (by omega) (by omega) (by decide +kernel)
          · by_cases split2111 : k < 2111
            · exact scale_band (a := 1931) (b := 2110) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 2111) (b := 2308) (by omega) (by omega) (by decide +kernel)
        · by_cases split2749 : k < 2749
          · by_cases split2531 : k < 2531
            · exact scale_band (a := 2309) (b := 2530) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 2531) (b := 2748) (by omega) (by omega) (by decide +kernel)
          · by_cases split3001 : k < 3001
            · exact scale_band (a := 2749) (b := 3000) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 3001) (b := 3306) (by omega) (by omega) (by decide +kernel)
      · by_cases split4663 : k < 4663
        · by_cases split3929 : k < 3929
          · by_cases split3613 : k < 3613
            · exact scale_band (a := 3307) (b := 3612) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 3613) (b := 3928) (by omega) (by omega) (by decide +kernel)
          · by_cases split4273 : k < 4273
            · exact scale_band (a := 3929) (b := 4272) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 4273) (b := 4662) (by omega) (by omega) (by decide +kernel)
        · by_cases split5557 : k < 5557
          · by_cases split5087 : k < 5087
            · exact scale_band (a := 4663) (b := 5086) (by omega) (by omega) (by decide +kernel)
            · exact scale_band (a := 5087) (b := 5556) (by omega) (by omega) (by decide +kernel)
          · by_cases split6079 : k < 6079
            · exact scale_band (a := 5557) (b := 6078) (by omega) (by omega) (by decide +kernel)
            · by_cases split6653 : k < 6653
              · exact scale_band (a := 6079) (b := 6652) (by omega) (by omega) (by decide +kernel)
              · exact scale_band (a := 6653) (b := 7223) (by omega) (by omega) (by decide +kernel)

end Erdos677
