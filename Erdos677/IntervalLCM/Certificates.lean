module

public import IntervalLCM.Dilation

public section

namespace Erdos677

open Finset

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 12000

private theorem rows2_2 {m n : ℕ} (hg : n+2 ≤ m) (hlo : 2 ≤ m) (hhi : m < 67) : lcmInterval m 2 ≠ lcmInterval n 2 := by
  exact cover_sound hg [3, 5, 7, 3, 5, 11, 13, 7, 5, 17, 19, 7, 11, 23, 5, 13, 13, 7, 29, 31, 11, 17, 17, 7, 37, 19, 13, 41, 43, 11, 23, 47, 7, 7, 17, 17, 53, 11, 11, 19, 29, 59, 61, 31, 7, 13, 13, 67] 2 hlo hhi (by decide)

private theorem rows2_67 {m n : ℕ} (hg : n+2 ≤ m) (hlo : 67 ≤ m) (hhi : m < 127) : lcmInterval m 2 ≠ lcmInterval n 2 := by
  exact cover_sound hg [23, 23, 71, 73, 37, 19, 19, 13, 79, 5, 41, 83, 17, 43, 43, 29, 89, 13, 23, 31, 47, 47, 19, 97, 11, 11, 101, 103, 13, 53, 107, 109, 37, 37, 113, 23, 29, 29, 59, 59, 17, 11, 61, 61, 41, 31, 7, 127] 67 hlo hhi (by decide)

private theorem rows2_127 {m n : ℕ} (hg : n+2 ≤ m) (hlo : 127 ≤ m) (hhi : m < 186) : lcmInterval m 2 ≠ lcmInterval n 2 := by
  exact cover_sound hg [43, 43, 131, 19, 67, 67, 17, 137, 139, 47, 71, 71, 13, 29, 73, 73, 37, 149, 151, 19, 17, 31, 31, 157, 79, 53, 23, 23, 163, 41, 83, 167, 13, 17, 19, 43, 173, 29, 11, 59, 89, 179, 181, 61, 61, 37, 37, 31] 127 hlo hhi (by decide)

private theorem rows2_186 {m n : ℕ} (hg : n+2 ≤ m) (hlo : 186 ≤ m) (hhi : m < 233) : lcmInterval m 2 ≠ lcmInterval n 2 := by
  exact cover_sound hg [47, 47, 19, 191, 193, 97, 13, 197, 199, 67, 101, 101, 29, 41, 103, 103, 23, 19, 19, 211, 71, 107, 107, 43, 31, 109, 109, 73, 17, 37, 223, 7, 113, 227, 229, 23, 29, 233] 186 hlo hhi (by decide)

private theorem rows2 {m n : ℕ} (hg : n+2 ≤ m) (hhi : m < 232) : lcmInterval m 2 ≠ lcmInterval n 2 := by
  by_cases split127 : m < 127
  · by_cases split67 : m < 67
    · exact rows2_2 hg (by omega) (by omega)
    · exact rows2_67 hg (by omega) (by omega)
  · by_cases split186 : m < 186
    · exact rows2_127 hg (by omega) (by omega)
    · exact rows2_186 hg (by omega) (by omega)

private theorem rows3_3 {m n : ℕ} (hg : n+3 ≤ m) (hlo : 3 ≤ m) (hhi : m < 85) : lcmInterval m 3 ≠ lcmInterval n 3 := by
  exact cover_sound hg [5, 7, 5, 11, 13, 7, 17, 19, 11, 23, 13, 13, 13, 29, 31, 17, 17, 17, 37, 19, 41, 43, 23, 47, 7, 17, 17, 53, 11, 19, 29, 59, 61, 31, 13, 13, 67, 23, 71, 73, 37, 19, 19, 79, 41, 83, 43, 43] 3 hlo hhi (by decide)

private theorem rows3_85 {m n : ℕ} (hg : n+3 ≤ m) (hlo : 85 ≤ m) (hhi : m < 157) : lcmInterval m 3 ≠ lcmInterval n 3 := by
  exact cover_sound hg [43, 89, 23, 31, 47, 47, 47, 97, 11, 101, 103, 53, 107, 109, 37, 113, 29, 29, 59, 59, 59, 17, 61, 61, 61, 41, 31, 127, 43, 131, 67, 67, 67, 137, 139, 71, 71, 71, 29, 73, 73, 73, 149, 151, 19, 31, 31, 157] 85 hlo hhi (by decide)

private theorem rows3_157 {m n : ℕ} (hg : n+3 ≤ m) (hlo : 157 ≤ m) (hhi : m < 224) : lcmInterval m 3 ≠ lcmInterval n 3 := by
  exact cover_sound hg [79, 53, 23, 163, 83, 167, 17, 19, 43, 173, 29, 59, 89, 179, 181, 61, 61, 37, 37, 47, 47, 47, 191, 193, 97, 197, 199, 101, 101, 101, 41, 103, 103, 103, 23, 19, 211, 107, 107, 107, 43, 109, 109, 109, 73, 37, 223, 113] 157 hlo hhi (by decide)

private theorem rows3_224 {m n : ℕ} (hg : n+3 ≤ m) (hlo : 224 ≤ m) (hhi : m < 296) : lcmInterval m 3 ≠ lcmInterval n 3 := by
  exact cover_sound hg [227, 229, 29, 233, 59, 79, 79, 239, 241, 61, 61, 61, 41, 41, 83, 83, 251, 127, 127, 127, 257, 43, 37, 131, 263, 53, 89, 89, 269, 271, 137, 137, 137, 277, 139, 281, 283, 71, 41, 41, 41, 29, 97, 97, 293, 59, 59, 149] 224 hlo hhi (by decide)

private theorem rows3_296 {m n : ℕ} (hg : n+3 ≤ m) (hlo : 296 ≤ m) (hhi : m < 349) : lcmInterval m 3 ≠ lcmInterval n 3 := by
  exact cover_sound hg [149, 149, 43, 151, 151, 151, 101, 61, 307, 103, 311, 313, 157, 317, 53, 107, 107, 107, 23, 19, 163, 163, 163, 109, 47, 331, 167, 167, 167, 337, 113, 113, 31, 31, 43, 43, 173, 347, 349] 296 hlo hhi (by decide)

private theorem rows3 {m n : ℕ} (hg : n+3 ≤ m) (hhi : m < 348) : lcmInterval m 3 ≠ lcmInterval n 3 := by
  by_cases split157 : m < 157
  · by_cases split85 : m < 85
    · exact rows3_3 hg (by omega) (by omega)
    · exact rows3_85 hg (by omega) (by omega)
  · by_cases split224 : m < 224
    · exact rows3_157 hg (by omega) (by omega)
    · by_cases split296 : m < 296
      · exact rows3_224 hg (by omega) (by omega)
      · exact rows3_296 hg (by omega) (by omega)

private theorem rows4_4 {m n : ℕ} (hg : n+4 ≤ m) (hlo : 4 ≤ m) (hhi : m < 116) : lcmInterval m 4 ≠ lcmInterval n 4 := by
  exact cover_sound hg [7, 11, 13, 17, 19, 23, 13, 13, 29, 31, 17, 17, 37, 41, 43, 47, 17, 17, 53, 19, 29, 59, 61, 31, 13, 67, 71, 73, 37, 19, 79, 83, 43, 43, 89, 31, 47, 47, 47, 97, 101, 103, 107, 109, 113, 29, 59, 59] 4 hlo hhi (by decide)

private theorem rows4_116 {m n : ℕ} (hg : n+4 ≤ m) (hlo : 116 ≤ m) (hhi : m < 202) : lcmInterval m 4 ≠ lcmInterval n 4 := by
  exact cover_sound hg [59, 59, 61, 61, 61, 61, 41, 127, 131, 67, 67, 137, 139, 71, 71, 71, 73, 73, 73, 149, 151, 31, 31, 157, 79, 53, 163, 167, 19, 43, 173, 59, 89, 179, 181, 61, 61, 37, 47, 47, 47, 191, 193, 197, 199, 101, 101, 101] 116 hlo hhi (by decide)

private theorem rows4_202 {m n : ℕ} (hg : n+4 ≤ m) (hlo : 202 ≤ m) (hhi : m < 287) : lcmInterval m 4 ≠ lcmInterval n 4 := by
  exact cover_sound hg [103, 103, 103, 103, 23, 211, 107, 107, 107, 109, 109, 109, 109, 73, 223, 227, 229, 233, 79, 79, 239, 241, 61, 61, 61, 41, 83, 83, 251, 127, 127, 257, 43, 131, 263, 89, 89, 269, 271, 137, 137, 277, 281, 283, 71, 41, 41, 41] 202 hlo hhi (by decide)

private theorem rows4_287 {m n : ℕ} (hg : n+4 ≤ m) (hlo : 287 ≤ m) (hhi : m < 367) : lcmInterval m 4 ≠ lcmInterval n 4 := by
  exact cover_sound hg [97, 97, 293, 59, 149, 149, 149, 149, 151, 151, 151, 151, 101, 307, 311, 313, 317, 107, 107, 107, 107, 23, 163, 163, 163, 163, 109, 331, 167, 167, 337, 113, 113, 31, 43, 43, 173, 347, 349, 353, 89, 179, 359, 181, 181, 181, 73, 367] 287 hlo hhi (by decide)

private theorem rows4_367 {m n : ℕ} (hg : n+4 ≤ m) (hlo : 367 ≤ m) (hhi : m < 453) : lcmInterval m 4 ≠ lcmInterval n 4 := by
  exact cover_sound hg [53, 53, 373, 47, 47, 379, 383, 193, 193, 389, 131, 197, 197, 197, 397, 401, 101, 101, 101, 37, 409, 137, 137, 103, 83, 139, 139, 419, 421, 211, 71, 71, 107, 107, 107, 431, 433, 109, 109, 439, 443, 223, 223, 449, 151, 227, 227, 227] 367 hlo hhi (by decide)

private theorem rows4_453 {m n : ℕ} (hg : n+4 ≤ m) (hlo : 453 ≤ m) (hhi : m < 467) : lcmInterval m 4 ≠ lcmInterval n 4 := by
  exact cover_sound hg [457, 461, 463, 467] 453 hlo hhi (by decide)

private theorem rows4 {m n : ℕ} (hg : n+4 ≤ m) (hhi : m < 464) : lcmInterval m 4 ≠ lcmInterval n 4 := by
  by_cases split287 : m < 287
  · by_cases split116 : m < 116
    · exact rows4_4 hg (by omega) (by omega)
    · by_cases split202 : m < 202
      · exact rows4_116 hg (by omega) (by omega)
      · exact rows4_202 hg (by omega) (by omega)
  · by_cases split367 : m < 367
    · exact rows4_287 hg (by omega) (by omega)
    · by_cases split453 : m < 453
      · exact rows4_367 hg (by omega) (by omega)
      · exact rows4_453 hg (by omega) (by omega)

private theorem rows5_5 {m n : ℕ} (hg : n+5 ≤ m) (hlo : 5 ≤ m) (hhi : m < 131) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  exact cover_sound hg [7, 11, 13, 17, 19, 23, 13, 29, 31, 17, 37, 41, 43, 47, 17, 53, 29, 59, 61, 31, 67, 71, 73, 37, 79, 83, 43, 89, 47, 47, 47, 97, 101, 103, 107, 109, 113, 59, 59, 59, 59, 61, 61, 61, 61, 61, 127, 131] 5 hlo hhi (by decide)

private theorem rows5_131 {m n : ℕ} (hg : n+5 ≤ m) (hlo : 131 ≤ m) (hhi : m < 233) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  exact cover_sound hg [67, 137, 139, 71, 71, 73, 73, 73, 149, 151, 31, 157, 79, 163, 167, 43, 173, 89, 179, 181, 61, 61, 47, 47, 47, 191, 193, 197, 199, 101, 101, 103, 103, 103, 103, 103, 211, 107, 107, 109, 109, 109, 109, 109, 223, 227, 229, 233] 131 hlo hhi (by decide)

private theorem rows5_233 {m n : ℕ} (hg : n+5 ≤ m) (hlo : 233 ≤ m) (hhi : m < 326) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  exact cover_sound hg [79, 239, 241, 61, 61, 61, 83, 83, 251, 127, 257, 131, 263, 89, 269, 271, 137, 277, 281, 283, 71, 41, 41, 97, 97, 293, 149, 149, 149, 149, 151, 151, 151, 151, 151, 307, 311, 313, 317, 107, 107, 107, 107, 163, 163, 163, 163, 163] 233 hlo hhi (by decide)

private theorem rows5_326 {m n : ℕ} (hg : n+5 ≤ m) (hlo : 326 ≤ m) (hhi : m < 434) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  exact cover_sound hg [331, 167, 337, 113, 113, 43, 43, 173, 347, 349, 353, 179, 359, 181, 181, 181, 367, 53, 373, 47, 379, 383, 193, 389, 197, 197, 197, 397, 401, 101, 101, 101, 409, 137, 137, 103, 139, 139, 419, 421, 211, 71, 107, 107, 107, 431, 433, 109] 326 hlo hhi (by decide)

private theorem rows5_434 {m n : ℕ} (hg : n+5 ≤ m) (hlo : 434 ≤ m) (hhi : m < 531) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  exact cover_sound hg [439, 443, 223, 449, 227, 227, 227, 457, 461, 463, 467, 157, 157, 157, 157, 79, 79, 239, 479, 241, 241, 241, 487, 491, 41, 71, 83, 499, 503, 127, 509, 257, 257, 257, 257, 257, 173, 173, 521, 523, 263, 263, 263, 59, 59, 59, 89, 107] 434 hlo hhi (by decide)

private theorem rows5_531 {m n : ℕ} (hg : n+5 ≤ m) (hlo : 531 ≤ m) (hhi : m < 580) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  exact cover_sound hg [107, 179, 269, 269, 269, 541, 271, 547, 137, 79, 277, 277, 277, 557, 281, 563, 283, 569, 571, 191, 577, 193, 193, 97] 531 hlo hhi (by decide)

private theorem rows5 {m n : ℕ} (hg : n+5 ≤ m) (hhi : m < 580) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  by_cases split326 : m < 326
  · by_cases split131 : m < 131
    · exact rows5_5 hg (by omega) (by omega)
    · by_cases split233 : m < 233
      · exact rows5_131 hg (by omega) (by omega)
      · exact rows5_233 hg (by omega) (by omega)
  · by_cases split434 : m < 434
    · exact rows5_326 hg (by omega) (by omega)
    · by_cases split531 : m < 531
      · exact rows5_434 hg (by omega) (by omega)
      · exact rows5_531 hg (by omega) (by omega)

private theorem rows6_6 {m n : ℕ} (hg : n+6 ≤ m) (hlo : 6 ≤ m) (hhi : m < 183) : lcmInterval m 6 ≠ lcmInterval n 6 := by
  exact cover_sound hg [11, 17, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 47, 47, 97, 103, 109, 113, 59, 59, 59, 61, 61, 61, 61, 61, 127, 131, 137, 139, 71, 73, 73, 73, 149, 151, 157, 163, 167, 173, 179, 181, 61, 61] 6 hlo hhi (by decide)

private theorem rows6_183 {m n : ℕ} (hg : n+6 ≤ m) (hlo : 183 ≤ m) (hhi : m < 307) : lcmInterval m 6 ≠ lcmInterval n 6 := by
  exact cover_sound hg [47, 47, 191, 197, 199, 101, 103, 103, 103, 103, 103, 211, 107, 109, 109, 109, 109, 109, 223, 229, 233, 239, 241, 61, 61, 83, 83, 251, 257, 263, 269, 271, 277, 283, 71, 41, 97, 97, 293, 149, 149, 149, 151, 151, 151, 151, 151, 307] 183 hlo hhi (by decide)

private theorem rows6_307 {m n : ℕ} (hg : n+6 ≤ m) (hlo : 307 ≤ m) (hhi : m < 449) : lcmInterval m 6 ≠ lcmInterval n 6 := by
  exact cover_sound hg [313, 317, 107, 107, 107, 163, 163, 163, 163, 163, 331, 337, 113, 113, 43, 173, 347, 353, 359, 181, 181, 367, 373, 379, 383, 389, 197, 197, 397, 401, 101, 101, 409, 137, 137, 139, 139, 419, 421, 211, 107, 107, 107, 431, 433, 439, 443, 449] 307 hlo hhi (by decide)

private theorem rows6_449 {m n : ℕ} (hg : n+6 ≤ m) (hlo : 449 ≤ m) (hhi : m < 557) : lcmInterval m 6 ≠ lcmInterval n 6 := by
  exact cover_sound hg [227, 227, 457, 463, 467, 157, 157, 157, 157, 79, 239, 479, 241, 241, 487, 491, 71, 83, 499, 503, 509, 257, 257, 257, 257, 257, 173, 521, 523, 263, 263, 263, 59, 59, 89, 107, 107, 179, 269, 269, 269, 541, 547, 137, 277, 277, 277, 557] 449 hlo hhi (by decide)

private theorem rows6_557 {m n : ℕ} (hg : n+6 ≤ m) (hlo : 557 ≤ m) (hhi : m < 701) : lcmInterval m 6 ≠ lcmInterval n 6 := by
  exact cover_sound hg [563, 569, 571, 577, 193, 193, 97, 293, 587, 593, 599, 601, 607, 613, 619, 311, 313, 313, 313, 313, 313, 631, 317, 317, 317, 127, 641, 647, 653, 659, 661, 331, 167, 223, 223, 223, 223, 673, 677, 683, 229, 229, 691, 347, 349, 349, 349, 701] 557 hlo hhi (by decide)

private theorem rows6 {m n : ℕ} (hg : n+6 ≤ m) (hhi : m < 696) : lcmInterval m 6 ≠ lcmInterval n 6 := by
  by_cases split307 : m < 307
  · by_cases split183 : m < 183
    · exact rows6_6 hg (by omega) (by omega)
    · exact rows6_183 hg (by omega) (by omega)
  · by_cases split449 : m < 449
    · exact rows6_307 hg (by omega) (by omega)
    · by_cases split557 : m < 557
      · exact rows6_449 hg (by omega) (by omega)
      · exact rows6_557 hg (by omega) (by omega)

private theorem rows7_7 {m n : ℕ} (hg : n+7 ≤ m) (hlo : 7 ≤ m) (hhi : m < 197) : lcmInterval m 7 ≠ lcmInterval n 7 := by
  exact cover_sound hg [13, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 47, 97, 103, 109, 113, 59, 59, 61, 61, 61, 61, 61, 127, 131, 137, 139, 73, 73, 73, 149, 151, 157, 163, 167, 173, 179, 181, 61, 61, 47, 191, 197] 7 hlo hhi (by decide)

private theorem rows7_197 {m n : ℕ} (hg : n+7 ≤ m) (hlo : 197 ≤ m) (hhi : m < 324) : lcmInterval m 7 ≠ lcmInterval n 7 := by
  exact cover_sound hg [199, 103, 103, 103, 103, 103, 211, 109, 109, 109, 109, 109, 223, 229, 233, 239, 241, 61, 83, 83, 251, 257, 263, 269, 271, 277, 283, 71, 97, 97, 293, 149, 149, 151, 151, 151, 151, 151, 307, 313, 317, 107, 107, 163, 163, 163, 163, 163] 197 hlo hhi (by decide)

private theorem rows7_324 {m n : ℕ} (hg : n+7 ≤ m) (hlo : 324 ≤ m) (hhi : m < 503) : lcmInterval m 7 ≠ lcmInterval n 7 := by
  exact cover_sound hg [331, 337, 113, 113, 173, 347, 353, 359, 181, 367, 373, 379, 383, 389, 197, 397, 401, 101, 409, 137, 139, 139, 419, 421, 211, 107, 107, 431, 433, 439, 443, 449, 227, 457, 463, 467, 157, 157, 157, 157, 239, 479, 241, 487, 491, 83, 499, 503] 324 hlo hhi (by decide)

private theorem rows7_503 {m n : ℕ} (hg : n+7 ≤ m) (hlo : 503 ≤ m) (hhi : m < 634) : lcmInterval m 7 ≠ lcmInterval n 7 := by
  exact cover_sound hg [509, 257, 257, 257, 257, 257, 521, 523, 263, 263, 263, 59, 89, 107, 107, 179, 269, 269, 269, 541, 547, 277, 277, 277, 557, 563, 569, 571, 577, 193, 193, 293, 587, 593, 599, 601, 607, 613, 619, 313, 313, 313, 313, 313, 631, 317, 317, 317] 503 hlo hhi (by decide)

private theorem rows7_634 {m n : ℕ} (hg : n+7 ≤ m) (hlo : 634 ≤ m) (hhi : m < 790) : lcmInterval m 7 ≠ lcmInterval n 7 := by
  exact cover_sound hg [641, 647, 653, 659, 661, 331, 223, 223, 223, 223, 673, 677, 683, 229, 691, 349, 349, 349, 701, 353, 709, 179, 239, 359, 719, 241, 727, 733, 739, 743, 373, 751, 757, 761, 383, 769, 773, 389, 389, 389, 389, 389, 157, 157, 787, 397, 397, 397] 634 hlo hhi (by decide)

private theorem rows7_790 {m n : ℕ} (hg : n+7 ≤ m) (hlo : 790 ≤ m) (hhi : m < 812) : lcmInterval m 7 ≠ lcmInterval n 7 := by
  exact cover_sound hg [797, 401, 401, 401, 401, 401, 809, 811, 409] 790 hlo hhi (by decide)

private theorem rows7 {m n : ℕ} (hg : n+7 ≤ m) (hhi : m < 812) : lcmInterval m 7 ≠ lcmInterval n 7 := by
  by_cases split503 : m < 503
  · by_cases split197 : m < 197
    · exact rows7_7 hg (by omega) (by omega)
    · by_cases split324 : m < 324
      · exact rows7_197 hg (by omega) (by omega)
      · exact rows7_324 hg (by omega) (by omega)
  · by_cases split634 : m < 634
    · exact rows7_503 hg (by omega) (by omega)
    · by_cases split790 : m < 790
      · exact rows7_634 hg (by omega) (by omega)
      · exact rows7_790 hg (by omega) (by omega)

private theorem rows8_8 {m n : ℕ} (hg : n+8 ≤ m) (hlo : 8 ≤ m) (hhi : m < 215) : lcmInterval m 8 ≠ lcmInterval n 8 := by
  exact cover_sound hg [13, 19, 23, 31, 37, 43, 47, 53, 61, 67, 73, 79, 83, 89, 97, 103, 109, 113, 59, 61, 61, 61, 61, 61, 127, 131, 139, 73, 73, 149, 157, 163, 167, 173, 181, 61, 61, 191, 199, 103, 103, 103, 103, 211, 109, 109, 109, 109] 8 hlo hhi (by decide)

private theorem rows8_215 {m n : ℕ} (hg : n+8 ≤ m) (hlo : 215 ≤ m) (hhi : m < 419) : lcmInterval m 8 ≠ lcmInterval n 8 := by
  exact cover_sound hg [223, 229, 233, 241, 83, 83, 251, 257, 263, 271, 277, 283, 97, 97, 293, 149, 151, 151, 151, 151, 151, 307, 313, 317, 107, 163, 163, 163, 163, 163, 331, 337, 113, 173, 347, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 139, 139, 419] 215 hlo hhi (by decide)

private theorem rows8_419 {m n : ℕ} (hg : n+8 ≤ m) (hlo : 419 ≤ m) (hhi : m < 593) : lcmInterval m 8 ≠ lcmInterval n 8 := by
  exact cover_sound hg [421, 211, 107, 431, 439, 443, 449, 457, 463, 467, 157, 157, 157, 239, 479, 487, 491, 499, 503, 509, 257, 257, 257, 257, 521, 523, 263, 263, 263, 89, 107, 107, 179, 269, 269, 269, 541, 547, 277, 277, 557, 563, 571, 577, 193, 293, 587, 593] 419 hlo hhi (by decide)

private theorem rows8_593 {m n : ℕ} (hg : n+8 ≤ m) (hlo : 593 ≤ m) (hhi : m < 789) : lcmInterval m 8 ≠ lcmInterval n 8 := by
  exact cover_sound hg [601, 607, 613, 619, 313, 313, 313, 313, 631, 317, 317, 641, 647, 653, 661, 331, 223, 223, 223, 673, 677, 683, 691, 349, 349, 701, 709, 239, 359, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 389, 389, 389, 389, 389, 157, 787, 397, 397] 593 hlo hhi (by decide)

private theorem rows8_789 {m n : ℕ} (hg : n+8 ≤ m) (hlo : 789 ≤ m) (hhi : m < 920) : lcmInterval m 8 ≠ lcmInterval n 8 := by
  exact cover_sound hg [797, 401, 401, 401, 401, 809, 811, 409, 409, 821, 829, 277, 419, 839, 421, 421, 421, 283, 283, 283, 853, 859, 863, 433, 433, 433, 109, 109, 109, 877, 883, 887, 223, 223, 223, 449, 449, 449, 449, 449, 449, 449, 449, 181, 907, 911, 919, 463] 789 hlo hhi (by decide)

private theorem rows8_920 {m n : ℕ} (hg : n+8 ≤ m) (hlo : 920 ≤ m) (hhi : m < 929) : lcmInterval m 8 ≠ lcmInterval n 8 := by
  exact cover_sound hg [463, 929] 920 hlo hhi (by decide)

private theorem rows8 {m n : ℕ} (hg : n+8 ≤ m) (hhi : m < 928) : lcmInterval m 8 ≠ lcmInterval n 8 := by
  by_cases split593 : m < 593
  · by_cases split215 : m < 215
    · exact rows8_8 hg (by omega) (by omega)
    · by_cases split419 : m < 419
      · exact rows8_215 hg (by omega) (by omega)
      · exact rows8_419 hg (by omega) (by omega)
  · by_cases split789 : m < 789
    · exact rows8_593 hg (by omega) (by omega)
    · by_cases split920 : m < 920
      · exact rows8_789 hg (by omega) (by omega)
      · exact rows8_920 hg (by omega) (by omega)

private theorem rows9_9 {m n : ℕ} (hg : n+9 ≤ m) (hlo : 9 ≤ m) (hhi : m < 251) : lcmInterval m 9 ≠ lcmInterval n 9 := by
  exact cover_sound hg [17, 23, 31, 37, 43, 47, 53, 61, 67, 73, 79, 83, 89, 97, 103, 109, 113, 61, 61, 61, 61, 61, 127, 131, 139, 73, 149, 157, 163, 167, 173, 181, 61, 191, 199, 103, 103, 103, 211, 109, 109, 109, 223, 229, 233, 241, 83, 251] 9 hlo hhi (by decide)

private theorem rows9_251 {m n : ℕ} (hg : n+9 ≤ m) (hlo : 251 ≤ m) (hhi : m < 470) : lcmInterval m 9 ≠ lcmInterval n 9 := by
  exact cover_sound hg [257, 263, 271, 277, 283, 97, 293, 151, 151, 151, 151, 151, 307, 313, 317, 163, 163, 163, 163, 163, 331, 337, 173, 347, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 139, 419, 421, 211, 431, 439, 443, 449, 457, 463, 467, 157, 157, 239] 251 hlo hhi (by decide)

private theorem rows9_470 {m n : ℕ} (hg : n+9 ≤ m) (hlo : 470 ≤ m) (hhi : m < 677) : lcmInterval m 9 ≠ lcmInterval n 9 := by
  exact cover_sound hg [479, 487, 491, 499, 503, 509, 257, 257, 257, 521, 523, 263, 263, 263, 107, 107, 179, 269, 269, 269, 541, 547, 277, 557, 563, 571, 577, 293, 587, 593, 601, 607, 613, 619, 313, 313, 313, 631, 317, 641, 647, 653, 661, 331, 223, 223, 673, 677] 470 hlo hhi (by decide)

private theorem rows9_677 {m n : ℕ} (hg : n+9 ≤ m) (hlo : 677 ≤ m) (hhi : m < 877) : lcmInterval m 9 ≠ lcmInterval n 9 := by
  exact cover_sound hg [683, 691, 349, 701, 709, 359, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 389, 389, 389, 389, 389, 787, 397, 797, 401, 401, 401, 809, 811, 409, 821, 829, 419, 839, 421, 421, 421, 283, 283, 853, 859, 863, 433, 433, 433, 109, 109, 877] 677 hlo hhi (by decide)

private theorem rows9_877 {m n : ℕ} (hg : n+9 ≤ m) (hlo : 877 ≤ m) (hhi : m < 1049) : lcmInterval m 9 ≠ lcmInterval n 9 := by
  exact cover_sound hg [883, 887, 223, 223, 449, 449, 449, 449, 449, 449, 449, 449, 449, 907, 911, 919, 463, 929, 937, 941, 947, 953, 479, 479, 479, 479, 479, 967, 971, 977, 983, 991, 997, 503, 503, 503, 1009, 1013, 1021, 257, 1031, 1039, 523, 1049] 877 hlo hhi (by decide)

private theorem rows9 {m n : ℕ} (hg : n+9 ≤ m) (hhi : m < 1044) : lcmInterval m 9 ≠ lcmInterval n 9 := by
  by_cases split470 : m < 470
  · by_cases split251 : m < 251
    · exact rows9_9 hg (by omega) (by omega)
    · exact rows9_251 hg (by omega) (by omega)
  · by_cases split677 : m < 677
    · exact rows9_470 hg (by omega) (by omega)
    · by_cases split877 : m < 877
      · exact rows9_677 hg (by omega) (by omega)
      · exact rows9_877 hg (by omega) (by omega)

private theorem rows10_10 {m n : ℕ} (hg : n+10 ≤ m) (hlo : 10 ≤ m) (hhi : m < 318) : lcmInterval m 10 ≠ lcmInterval n 10 := by
  exact cover_sound hg [19, 29, 37, 47, 53, 61, 71, 79, 89, 97, 107, 113, 61, 61, 61, 61, 127, 137, 139, 149, 157, 167, 173, 181, 191, 199, 103, 103, 211, 109, 109, 223, 233, 241, 251, 257, 263, 271, 281, 283, 293, 151, 151, 151, 151, 307, 317, 163] 10 hlo hhi (by decide)

private theorem rows10_318 {m n : ℕ} (hg : n+10 ≤ m) (hlo : 318 ≤ m) (hhi : m < 587) : lcmInterval m 10 ≠ lcmInterval n 10 := by
  exact cover_sound hg [163, 163, 163, 331, 337, 347, 353, 359, 367, 373, 383, 389, 397, 401, 409, 419, 421, 431, 439, 449, 457, 467, 157, 239, 479, 487, 491, 499, 509, 257, 257, 521, 523, 263, 263, 263, 107, 179, 269, 269, 269, 541, 547, 557, 563, 571, 577, 587] 318 hlo hhi (by decide)

private theorem rows10_587 {m n : ℕ} (hg : n+10 ≤ m) (hlo : 587 ≤ m) (hhi : m < 865) : lcmInterval m 10 ≠ lcmInterval n 10 := by
  exact cover_sound hg [593, 601, 607, 617, 619, 313, 313, 631, 641, 647, 653, 661, 331, 223, 673, 683, 691, 701, 709, 719, 727, 733, 743, 751, 761, 769, 773, 389, 389, 389, 389, 787, 797, 401, 401, 809, 811, 821, 829, 839, 421, 421, 421, 283, 853, 863, 433, 433] 587 hlo hhi (by decide)

private theorem rows10_865 {m n : ℕ} (hg : n+10 ≤ m) (hlo : 865 ≤ m) (hhi : m < 1076) : lcmInterval m 10 ≠ lcmInterval n 10 := by
  exact cover_sound hg [433, 109, 877, 887, 223, 449, 449, 449, 449, 449, 449, 449, 449, 449, 907, 911, 919, 929, 937, 947, 953, 479, 479, 479, 479, 967, 977, 983, 991, 997, 503, 503, 1009, 1019, 1021, 1031, 1039, 1049, 1051, 1061, 1069, 359, 359, 359, 541, 541, 541, 541] 865 hlo hhi (by decide)

private theorem rows10_1076 {m n : ℕ} (hg : n+10 ≤ m) (hlo : 1076 ≤ m) (hhi : m < 1163) : lcmInterval m 10 ≠ lcmInterval n 10 := by
  exact cover_sound hg [541, 1087, 1097, 1103, 1109, 1117, 1123, 1129, 569, 569, 569, 571, 571, 571, 571, 571, 571, 571, 571, 571, 1151, 1153, 1163] 1076 hlo hhi (by decide)

private theorem rows10 {m n : ℕ} (hg : n+10 ≤ m) (hhi : m < 1160) : lcmInterval m 10 ≠ lcmInterval n 10 := by
  by_cases split587 : m < 587
  · by_cases split318 : m < 318
    · exact rows10_10 hg (by omega) (by omega)
    · exact rows10_318 hg (by omega) (by omega)
  · by_cases split865 : m < 865
    · exact rows10_587 hg (by omega) (by omega)
    · by_cases split1076 : m < 1076
      · exact rows10_865 hg (by omega) (by omega)
      · exact rows10_1076 hg (by omega) (by omega)

private theorem rows11_11 {m n : ℕ} (hg : n+11 ≤ m) (hlo : 11 ≤ m) (hhi : m < 337) : lcmInterval m 11 ≠ lcmInterval n 11 := by
  exact cover_sound hg [19, 29, 37, 47, 53, 61, 71, 79, 89, 97, 107, 113, 61, 61, 61, 127, 137, 139, 149, 157, 167, 173, 181, 191, 199, 103, 211, 109, 223, 233, 241, 251, 257, 263, 271, 281, 283, 293, 151, 151, 151, 307, 317, 163, 163, 163, 331, 337] 11 hlo hhi (by decide)

private theorem rows11_337 {m n : ℕ} (hg : n+11 ≤ m) (hlo : 337 ≤ m) (hhi : m < 641) : lcmInterval m 11 ≠ lcmInterval n 11 := by
  exact cover_sound hg [347, 353, 359, 367, 373, 383, 389, 397, 401, 409, 419, 421, 431, 439, 449, 457, 467, 239, 479, 487, 491, 499, 509, 257, 521, 523, 263, 263, 263, 179, 269, 269, 269, 541, 547, 557, 563, 571, 577, 587, 593, 601, 607, 617, 619, 313, 631, 641] 337 hlo hhi (by decide)

private theorem rows11_641 {m n : ℕ} (hg : n+11 ≤ m) (hlo : 641 ≤ m) (hhi : m < 907) : lcmInterval m 11 ≠ lcmInterval n 11 := by
  exact cover_sound hg [647, 653, 661, 331, 673, 683, 691, 701, 709, 719, 727, 733, 743, 751, 761, 769, 773, 389, 389, 389, 787, 797, 401, 809, 811, 821, 829, 839, 421, 421, 421, 853, 863, 433, 433, 433, 877, 887, 449, 449, 449, 449, 449, 449, 449, 449, 449, 907] 641 hlo hhi (by decide)

private theorem rows11_907 {m n : ℕ} (hg : n+11 ≤ m) (hlo : 907 ≤ m) (hhi : m < 1139) : lcmInterval m 11 ≠ lcmInterval n 11 := by
  exact cover_sound hg [911, 919, 929, 937, 947, 953, 479, 479, 479, 967, 977, 983, 991, 997, 503, 1009, 1019, 1021, 1031, 1039, 1049, 1051, 1061, 1069, 359, 359, 541, 541, 541, 541, 541, 1087, 1097, 1103, 1109, 1117, 1123, 1129, 569, 569, 571, 571, 571, 571, 571, 571, 571, 571] 907 hlo hhi (by decide)

private theorem rows11_1139 {m n : ℕ} (hg : n+11 ≤ m) (hlo : 1139 ≤ m) (hhi : m < 1277) : lcmInterval m 11 ≠ lcmInterval n 11 := by
  exact cover_sound hg [571, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 601, 1213, 1223, 1231, 1237, 619, 1249, 1259, 631, 631, 631, 421, 317, 317, 317, 1277] 1139 hlo hhi (by decide)

private theorem rows11 {m n : ℕ} (hg : n+11 ≤ m) (hhi : m < 1276) : lcmInterval m 11 ≠ lcmInterval n 11 := by
  by_cases split641 : m < 641
  · by_cases split337 : m < 337
    · exact rows11_11 hg (by omega) (by omega)
    · exact rows11_337 hg (by omega) (by omega)
  · by_cases split907 : m < 907
    · exact rows11_641 hg (by omega) (by omega)
    · by_cases split1139 : m < 1139
      · exact rows11_907 hg (by omega) (by omega)
      · exact rows11_1139 hg (by omega) (by omega)

private theorem rows12_12 {m n : ℕ} (hg : n+12 ≤ m) (hlo : 12 ≤ m) (hhi : m < 449) : lcmInterval m 12 ≠ lcmInterval n 12 := by
  exact cover_sound hg [23, 31, 43, 53, 61, 73, 83, 89, 101, 113, 61, 61, 127, 139, 151, 163, 173, 181, 193, 199, 211, 223, 233, 241, 251, 263, 271, 283, 293, 151, 151, 307, 317, 163, 163, 331, 337, 349, 359, 367, 379, 389, 401, 409, 421, 433, 443, 449] 12 hlo hhi (by decide)

private theorem rows12_449 {m n : ℕ} (hg : n+12 ≤ m) (hlo : 449 ≤ m) (hhi : m < 841) : lcmInterval m 12 ≠ lcmInterval n 12 := by
  exact cover_sound hg [461, 467, 479, 491, 503, 509, 521, 523, 263, 263, 263, 269, 269, 269, 541, 547, 557, 569, 577, 587, 599, 607, 619, 631, 643, 653, 661, 673, 683, 691, 701, 709, 719, 727, 739, 751, 761, 773, 389, 389, 787, 797, 809, 821, 829, 839, 421, 421] 449 hlo hhi (by decide)

private theorem rows12_841 {m n : ℕ} (hg : n+12 ≤ m) (hlo : 841 ≤ m) (hhi : m < 1133) : lcmInterval m 12 ≠ lcmInterval n 12 := by
  exact cover_sound hg [853, 863, 433, 433, 877, 887, 449, 449, 449, 449, 449, 449, 449, 449, 907, 919, 929, 941, 953, 479, 479, 967, 977, 983, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 359, 541, 541, 541, 541, 541, 1087, 1097, 1109, 1117, 1129, 569, 571, 571, 571] 841 hlo hhi (by decide)

private theorem rows12_1133 {m n : ℕ} (hg : n+12 ≤ m) (hlo : 1133 ≤ m) (hhi : m < 1345) : lcmInterval m 12 ≠ lcmInterval n 12 := by
  exact cover_sound hg [571, 571, 571, 571, 571, 571, 1151, 1163, 1171, 1181, 1193, 1201, 1213, 1223, 1231, 1237, 1249, 1259, 631, 631, 631, 421, 317, 317, 1277, 1289, 1301, 1307, 1319, 1327, 443, 443, 223, 223, 223, 223, 269, 673, 673, 673, 673, 673, 673, 673, 673, 677, 677, 677] 1133 hlo hhi (by decide)

private theorem rows12_1345 {m n : ℕ} (hg : n+12 ≤ m) (hlo : 1345 ≤ m) (hhi : m < 1399) : lcmInterval m 12 ≠ lcmInterval n 12 := by
  exact cover_sound hg [677, 677, 677, 677, 1361, 1373, 1381, 691, 463, 463, 463, 463, 463, 1399] 1345 hlo hhi (by decide)

private theorem rows12 {m n : ℕ} (hg : n+12 ≤ m) (hhi : m < 1392) : lcmInterval m 12 ≠ lcmInterval n 12 := by
  by_cases split841 : m < 841
  · by_cases split449 : m < 449
    · exact rows12_12 hg (by omega) (by omega)
    · exact rows12_449 hg (by omega) (by omega)
  · by_cases split1133 : m < 1133
    · exact rows12_841 hg (by omega) (by omega)
    · by_cases split1345 : m < 1345
      · exact rows12_1133 hg (by omega) (by omega)
      · exact rows12_1345 hg (by omega) (by omega)

private theorem rows13_13 {m n : ℕ} (hg : n+13 ≤ m) (hlo : 13 ≤ m) (hhi : m < 479) : lcmInterval m 13 ≠ lcmInterval n 13 := by
  exact cover_sound hg [23, 31, 43, 53, 61, 73, 83, 89, 101, 113, 61, 127, 139, 151, 163, 173, 181, 193, 199, 211, 223, 233, 241, 251, 263, 271, 283, 293, 151, 307, 317, 163, 331, 337, 349, 359, 367, 379, 389, 401, 409, 421, 433, 443, 449, 461, 467, 479] 13 hlo hhi (by decide)

private theorem rows13_479 {m n : ℕ} (hg : n+13 ≤ m) (hlo : 479 ≤ m) (hhi : m < 888) : lcmInterval m 13 ≠ lcmInterval n 13 := by
  exact cover_sound hg [491, 503, 509, 521, 523, 263, 263, 269, 269, 269, 541, 547, 557, 569, 577, 587, 599, 607, 619, 631, 643, 653, 661, 673, 683, 691, 701, 709, 719, 727, 739, 751, 761, 773, 389, 787, 797, 809, 821, 829, 839, 421, 853, 863, 433, 877, 887, 449] 479 hlo hhi (by decide)

private theorem rows13_888 {m n : ℕ} (hg : n+13 ≤ m) (hlo : 888 ≤ m) (hhi : m < 1193) : lcmInterval m 13 ≠ lcmInterval n 13 := by
  exact cover_sound hg [449, 449, 449, 449, 449, 449, 907, 919, 929, 941, 953, 479, 967, 977, 983, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 541, 541, 541, 541, 541, 1087, 1097, 1109, 1117, 1129, 571, 571, 571, 571, 571, 571, 571, 571, 571, 1151, 1163, 1171, 1181, 1193] 888 hlo hhi (by decide)

private theorem rows13_1193 {m n : ℕ} (hg : n+13 ≤ m) (hlo : 1193 ≤ m) (hhi : m < 1399) : lcmInterval m 13 ≠ lcmInterval n 13 := by
  exact cover_sound hg [1201, 1213, 1223, 1231, 1237, 1249, 1259, 631, 631, 631, 421, 317, 1277, 1289, 1301, 1307, 1319, 1327, 443, 443, 223, 223, 223, 269, 673, 673, 673, 673, 673, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1373, 1381, 691, 463, 463, 463, 463, 1399] 1193 hlo hhi (by decide)

private theorem rows13_1399 {m n : ℕ} (hg : n+13 ≤ m) (hlo : 1399 ≤ m) (hhi : m < 1511) : lcmInterval m 13 ≠ lcmInterval n 13 := by
  exact cover_sound hg [1409, 709, 1423, 1433, 1439, 1451, 1459, 1471, 1483, 1493, 1499, 1511] 1399 hlo hhi (by decide)

private theorem rows13 {m n : ℕ} (hg : n+13 ≤ m) (hhi : m < 1508) : lcmInterval m 13 ≠ lcmInterval n 13 := by
  by_cases split888 : m < 888
  · by_cases split479 : m < 479
    · exact rows13_13 hg (by omega) (by omega)
    · exact rows13_479 hg (by omega) (by omega)
  · by_cases split1193 : m < 1193
    · exact rows13_888 hg (by omega) (by omega)
    · by_cases split1399 : m < 1399
      · exact rows13_1193 hg (by omega) (by omega)
      · exact rows13_1399 hg (by omega) (by omega)

private theorem rows14_14 {m n : ℕ} (hg : n+14 ≤ m) (hlo : 14 ≤ m) (hhi : m < 525) : lcmInterval m 14 ≠ lcmInterval n 14 := by
  exact cover_sound hg [23, 37, 47, 61, 73, 83, 97, 109, 113, 127, 139, 151, 163, 173, 181, 193, 199, 211, 223, 233, 241, 251, 263, 277, 283, 293, 307, 317, 331, 337, 349, 359, 373, 383, 397, 409, 421, 433, 443, 457, 467, 479, 491, 503, 509, 523, 263, 269] 14 hlo hhi (by decide)

private theorem rows14_525 {m n : ℕ} (hg : n+14 ≤ m) (hlo : 525 ≤ m) (hhi : m < 967) : lcmInterval m 14 ≠ lcmInterval n 14 := by
  exact cover_sound hg [269, 269, 541, 547, 557, 571, 577, 587, 601, 613, 619, 631, 643, 653, 661, 673, 683, 691, 701, 709, 719, 733, 743, 757, 769, 773, 787, 797, 811, 823, 829, 839, 853, 863, 877, 887, 449, 449, 449, 449, 449, 449, 907, 919, 929, 941, 953, 967] 525 hlo hhi (by decide)

private theorem rows14_967 {m n : ℕ} (hg : n+14 ≤ m) (hlo : 967 ≤ m) (hhi : m < 1327) : lcmInterval m 14 ≠ lcmInterval n 14 := by
  exact cover_sound hg [977, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 541, 541, 541, 541, 1087, 1097, 1109, 1123, 1129, 571, 571, 571, 571, 571, 571, 571, 571, 1151, 1163, 1171, 1181, 1193, 1201, 1213, 1223, 1237, 1249, 1259, 631, 631, 631, 421, 1277, 1291, 1303, 1307, 1321, 1327] 967 hlo hhi (by decide)

private theorem rows14_1327 {m n : ℕ} (hg : n+14 ≤ m) (hlo : 1327 ≤ m) (hhi : m < 1621) : lcmInterval m 14 ≠ lcmInterval n 14 := by
  exact cover_sound hg [443, 443, 223, 223, 269, 673, 673, 673, 673, 673, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1373, 1381, 691, 463, 463, 463, 1399, 1409, 1423, 1433, 1447, 1459, 1471, 1483, 1493, 1499, 1511, 1523, 1531, 1543, 1553, 1567, 1579, 1583, 1597, 1609, 1621] 1327 hlo hhi (by decide)

private theorem rows14_1621 {m n : ℕ} (hg : n+14 ≤ m) (hlo : 1621 ≤ m) (hhi : m < 1627) : lcmInterval m 14 ≠ lcmInterval n 14 := by
  exact cover_sound hg [1627] 1621 hlo hhi (by decide)

private theorem rows14 {m n : ℕ} (hg : n+14 ≤ m) (hhi : m < 1624) : lcmInterval m 14 ≠ lcmInterval n 14 := by
  by_cases split967 : m < 967
  · by_cases split525 : m < 525
    · exact rows14_14 hg (by omega) (by omega)
    · exact rows14_525 hg (by omega) (by omega)
  · by_cases split1327 : m < 1327
    · exact rows14_967 hg (by omega) (by omega)
    · by_cases split1621 : m < 1621
      · exact rows14_1327 hg (by omega) (by omega)
      · exact rows14_1621 hg (by omega) (by omega)

private theorem rows15_15 {m n : ℕ} (hg : n+15 ≤ m) (hlo : 15 ≤ m) (hhi : m < 526) : lcmInterval m 15 ≠ lcmInterval n 15 := by
  exact cover_sound hg [29, 43, 53, 67, 79, 89, 103, 113, 127, 139, 151, 163, 173, 181, 193, 199, 211, 223, 233, 241, 251, 263, 277, 283, 293, 307, 317, 331, 337, 349, 359, 373, 383, 397, 409, 421, 433, 443, 457, 467, 479, 491, 503, 509, 523, 269, 269, 269] 15 hlo hhi (by decide)

private theorem rows15_526 {m n : ℕ} (hg : n+15 ≤ m) (hlo : 526 ≤ m) (hhi : m < 997) : lcmInterval m 15 ≠ lcmInterval n 15 := by
  exact cover_sound hg [541, 547, 557, 571, 577, 587, 601, 613, 619, 631, 643, 653, 661, 673, 683, 691, 701, 709, 719, 733, 743, 757, 769, 773, 787, 797, 811, 823, 829, 839, 853, 863, 877, 887, 449, 449, 449, 449, 449, 907, 919, 929, 941, 953, 967, 977, 991, 997] 526 hlo hhi (by decide)

private theorem rows15_997 {m n : ℕ} (hg : n+15 ≤ m) (hlo : 997 ≤ m) (hhi : m < 1333) : lcmInterval m 15 ≠ lcmInterval n 15 := by
  exact cover_sound hg [1009, 1021, 1033, 1039, 1051, 1063, 1069, 541, 541, 541, 1087, 1097, 1109, 1123, 1129, 571, 571, 571, 571, 571, 571, 571, 1151, 1163, 1171, 1181, 1193, 1201, 1213, 1223, 1237, 1249, 1259, 631, 631, 631, 1277, 1291, 1303, 1307, 1321, 1327, 443, 443, 223, 269, 673, 673] 997 hlo hhi (by decide)

private theorem rows15_1333 {m n : ℕ} (hg : n+15 ≤ m) (hlo : 1333 ≤ m) (hhi : m < 1657) : lcmInterval m 15 ≠ lcmInterval n 15 := by
  exact cover_sound hg [673, 673, 673, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1373, 1381, 691, 463, 463, 1399, 1409, 1423, 1433, 1447, 1459, 1471, 1483, 1493, 1499, 1511, 1523, 1531, 1543, 1553, 1567, 1579, 1583, 1597, 1609, 1621, 1627, 1637, 823, 823, 827, 827, 827, 1657] 1333 hlo hhi (by decide)

private theorem rows15_1657 {m n : ℕ} (hg : n+15 ≤ m) (hlo : 1657 ≤ m) (hhi : m < 1747) : lcmInterval m 15 ≠ lcmInterval n 15 := by
  exact cover_sound hg [1669, 839, 839, 839, 839, 839, 839, 839, 839, 839, 1693, 1699, 1709, 1723, 1733, 1747] 1657 hlo hhi (by decide)

private theorem rows15 {m n : ℕ} (hg : n+15 ≤ m) (hhi : m < 1740) : lcmInterval m 15 ≠ lcmInterval n 15 := by
  by_cases split997 : m < 997
  · by_cases split526 : m < 526
    · exact rows15_15 hg (by omega) (by omega)
    · exact rows15_526 hg (by omega) (by omega)
  · by_cases split1333 : m < 1333
    · exact rows15_997 hg (by omega) (by omega)
    · by_cases split1657 : m < 1657
      · exact rows15_1333 hg (by omega) (by omega)
      · exact rows15_1657 hg (by omega) (by omega)

private theorem rows16_16 {m n : ℕ} (hg : n+16 ≤ m) (hlo : 16 ≤ m) (hhi : m < 647) : lcmInterval m 16 ≠ lcmInterval n 16 := by
  exact cover_sound hg [31, 47, 61, 73, 89, 103, 113, 127, 139, 151, 167, 181, 197, 211, 227, 241, 257, 271, 283, 293, 307, 317, 331, 347, 359, 373, 389, 401, 409, 421, 433, 449, 463, 479, 491, 503, 509, 523, 269, 269, 541, 557, 571, 587, 601, 617, 631, 647] 16 hlo hhi (by decide)

private theorem rows16_647 {m n : ℕ} (hg : n+16 ≤ m) (hlo : 647 ≤ m) (hhi : m < 1134) : lcmInterval m 16 ≠ lcmInterval n 16 := by
  exact cover_sound hg [661, 677, 691, 701, 709, 719, 733, 743, 757, 773, 787, 797, 811, 827, 839, 853, 863, 877, 887, 449, 449, 449, 449, 907, 919, 929, 941, 953, 967, 983, 997, 1013, 1021, 1033, 1049, 1063, 1069, 541, 541, 1087, 1103, 1117, 1129, 571, 571, 571, 571, 571] 647 hlo hhi (by decide)

private theorem rows16_1134 {m n : ℕ} (hg : n+16 ≤ m) (hlo : 1134 ≤ m) (hhi : m < 1471) : lcmInterval m 16 ≠ lcmInterval n 16 := by
  exact cover_sound hg [571, 1151, 1163, 1171, 1187, 1201, 1217, 1231, 1237, 1249, 1259, 631, 631, 1277, 1291, 1307, 1321, 1327, 443, 443, 269, 673, 673, 673, 673, 673, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1373, 1381, 691, 463, 1399, 1409, 1423, 1439, 1453, 1459, 1471] 1134 hlo hhi (by decide)

private theorem rows16_1471 {m n : ℕ} (hg : n+16 ≤ m) (hlo : 1471 ≤ m) (hhi : m < 1861) : lcmInterval m 16 ≠ lcmInterval n 16 := by
  exact cover_sound hg [1487, 1499, 1511, 1523, 1531, 1543, 1559, 1571, 1583, 1597, 1613, 1627, 1637, 823, 827, 827, 827, 1657, 1669, 839, 839, 839, 839, 839, 839, 839, 839, 1693, 1709, 1723, 1733, 1747, 1759, 887, 887, 1777, 1789, 1801, 1811, 1823, 1831, 1847, 1861] 1471 hlo hhi (by decide)

private theorem rows16 {m n : ℕ} (hg : n+16 ≤ m) (hhi : m < 1856) : lcmInterval m 16 ≠ lcmInterval n 16 := by
  by_cases split1134 : m < 1134
  · by_cases split647 : m < 647
    · exact rows16_16 hg (by omega) (by omega)
    · exact rows16_647 hg (by omega) (by omega)
  · by_cases split1471 : m < 1471
    · exact rows16_1134 hg (by omega) (by omega)
    · exact rows16_1471 hg (by omega) (by omega)

private theorem rows17_17 {m n : ℕ} (hg : n+17 ≤ m) (hlo : 17 ≤ m) (hhi : m < 661) : lcmInterval m 17 ≠ lcmInterval n 17 := by
  exact cover_sound hg [31, 47, 61, 73, 89, 103, 113, 127, 139, 151, 167, 181, 197, 211, 227, 241, 257, 271, 283, 293, 307, 317, 331, 347, 359, 373, 389, 401, 409, 421, 433, 449, 463, 479, 491, 503, 509, 523, 269, 541, 557, 571, 587, 601, 617, 631, 647, 661] 17 hlo hhi (by decide)

private theorem rows17_661 {m n : ℕ} (hg : n+17 ≤ m) (hlo : 661 ≤ m) (hhi : m < 1171) : lcmInterval m 17 ≠ lcmInterval n 17 := by
  exact cover_sound hg [677, 691, 701, 709, 719, 733, 743, 757, 773, 787, 797, 811, 827, 839, 853, 863, 877, 887, 449, 449, 449, 907, 919, 929, 941, 953, 967, 983, 997, 1013, 1021, 1033, 1049, 1063, 1069, 541, 1087, 1103, 1117, 1129, 571, 571, 571, 571, 571, 1151, 1163, 1171] 661 hlo hhi (by decide)

private theorem rows17_1171 {m n : ℕ} (hg : n+17 ≤ m) (hlo : 1171 ≤ m) (hhi : m < 1559) : lcmInterval m 17 ≠ lcmInterval n 17 := by
  exact cover_sound hg [1187, 1201, 1217, 1231, 1237, 1249, 1259, 631, 1277, 1291, 1307, 1321, 1327, 443, 443, 673, 673, 673, 673, 673, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1373, 1381, 691, 1399, 1409, 1423, 1439, 1453, 1459, 1471, 1487, 1499, 1511, 1523, 1531, 1543, 1559] 1171 hlo hhi (by decide)

private theorem rows17_1559 {m n : ℕ} (hg : n+17 ≤ m) (hlo : 1559 ≤ m) (hhi : m < 1973) : lcmInterval m 17 ≠ lcmInterval n 17 := by
  exact cover_sound hg [1571, 1583, 1597, 1613, 1627, 1637, 827, 827, 827, 1657, 1669, 839, 839, 839, 839, 839, 839, 839, 1693, 1709, 1723, 1733, 1747, 1759, 887, 1777, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1877, 1889, 1901, 1913, 643, 1931, 1933, 1949, 1951, 983, 983, 983, 983, 983, 1973] 1559 hlo hhi (by decide)

private theorem rows17_1973 {m n : ℕ} (hg : n+17 ≤ m) (hlo : 1973 ≤ m) (hhi : m < 2029) : lcmInterval m 17 ≠ lcmInterval n 17 := by
  exact cover_sound hg [1987, 2003, 2017, 2029] 1973 hlo hhi (by decide)

private theorem rows17 {m n : ℕ} (hg : n+17 ≤ m) (hhi : m < 2027) : lcmInterval m 17 ≠ lcmInterval n 17 := by
  by_cases split1171 : m < 1171
  · by_cases split661 : m < 661
    · exact rows17_17 hg (by omega) (by omega)
    · exact rows17_661 hg (by omega) (by omega)
  · by_cases split1559 : m < 1559
    · exact rows17_1171 hg (by omega) (by omega)
    · by_cases split1973 : m < 1973
      · exact rows17_1559 hg (by omega) (by omega)
      · exact rows17_1973 hg (by omega) (by omega)

private theorem rows18_18 {m n : ℕ} (hg : n+18 ≤ m) (hlo : 18 ≤ m) (hhi : m < 761) : lcmInterval m 18 ≠ lcmInterval n 18 := by
  exact cover_sound hg [31, 47, 61, 79, 97, 113, 131, 149, 167, 181, 199, 211, 229, 241, 257, 271, 283, 293, 311, 317, 331, 349, 367, 383, 401, 419, 433, 449, 467, 479, 491, 509, 523, 541, 557, 571, 587, 601, 619, 631, 647, 661, 677, 691, 709, 727, 743, 761] 18 hlo hhi (by decide)

private theorem rows18_761 {m n : ℕ} (hg : n+18 ≤ m) (hlo : 761 ≤ m) (hhi : m < 1329) : lcmInterval m 18 ≠ lcmInterval n 18 := by
  exact cover_sound hg [773, 787, 797, 811, 829, 839, 857, 863, 881, 887, 449, 449, 907, 919, 937, 953, 971, 983, 997, 1013, 1031, 1049, 1063, 1069, 1087, 1103, 1117, 1129, 571, 571, 571, 571, 1151, 1163, 1181, 1193, 1201, 1217, 1231, 1249, 1259, 1277, 1291, 1307, 1321, 1327, 443, 673] 761 hlo hhi (by decide)

private theorem rows18_1329 {m n : ℕ} (hg : n+18 ≤ m) (hlo : 1329 ≤ m) (hhi : m < 1741) : lcmInterval m 18 ≠ lcmInterval n 18 := by
  exact cover_sound hg [673, 673, 673, 673, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1373, 1381, 1399, 1409, 1427, 1439, 1453, 1471, 1489, 1499, 1511, 1523, 1531, 1549, 1567, 1583, 1601, 1619, 1637, 827, 827, 1657, 1669, 839, 839, 839, 839, 839, 839, 1693, 1709, 1723, 1741] 1329 hlo hhi (by decide)

private theorem rows18_1741 {m n : ℕ} (hg : n+18 ≤ m) (hlo : 1741 ≤ m) (hhi : m < 2099) : lcmInterval m 18 ≠ lcmInterval n 18 := by
  exact cover_sound hg [1759, 1777, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1879, 1889, 1907, 1913, 1931, 1949, 1951, 983, 983, 983, 983, 1973, 1987, 2003, 2017, 2029, 2039, 2053, 2069, 2087, 2099] 1741 hlo hhi (by decide)

private theorem rows18 {m n : ℕ} (hg : n+18 ≤ m) (hhi : m < 2088) : lcmInterval m 18 ≠ lcmInterval n 18 := by
  by_cases split1329 : m < 1329
  · by_cases split761 : m < 761
    · exact rows18_18 hg (by omega) (by omega)
    · exact rows18_761 hg (by omega) (by omega)
  · by_cases split1741 : m < 1741
    · exact rows18_1329 hg (by omega) (by omega)
    · exact rows18_1741 hg (by omega) (by omega)

private theorem rows19_19 {m n : ℕ} (hg : n+19 ≤ m) (hlo : 19 ≤ m) (hhi : m < 761) : lcmInterval m 19 ≠ lcmInterval n 19 := by
  exact cover_sound hg [37, 53, 71, 89, 107, 113, 131, 149, 167, 181, 199, 211, 229, 241, 257, 271, 283, 293, 311, 317, 331, 349, 367, 383, 401, 419, 433, 449, 467, 479, 491, 509, 523, 541, 557, 571, 587, 601, 619, 631, 647, 661, 677, 691, 709, 727, 743, 761] 19 hlo hhi (by decide)

private theorem rows19_761 {m n : ℕ} (hg : n+19 ≤ m) (hlo : 761 ≤ m) (hhi : m < 1331) : lcmInterval m 19 ≠ lcmInterval n 19 := by
  exact cover_sound hg [773, 787, 797, 811, 829, 839, 857, 863, 881, 887, 449, 907, 919, 937, 953, 971, 983, 997, 1013, 1031, 1049, 1063, 1069, 1087, 1103, 1117, 1129, 571, 571, 571, 1151, 1163, 1181, 1193, 1201, 1217, 1231, 1249, 1259, 1277, 1291, 1307, 1321, 1327, 673, 673, 673, 673] 761 hlo hhi (by decide)

private theorem rows19_1331 {m n : ℕ} (hg : n+19 ≤ m) (hlo : 1331 ≤ m) (hhi : m < 1811) : lcmInterval m 19 ≠ lcmInterval n 19 := by
  exact cover_sound hg [673, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1373, 1381, 1399, 1409, 1427, 1439, 1453, 1471, 1489, 1499, 1511, 1523, 1531, 1549, 1567, 1583, 1601, 1619, 1637, 827, 1657, 1669, 839, 839, 839, 839, 839, 1693, 1709, 1723, 1741, 1759, 1777, 1789, 1801, 1811] 1331 hlo hhi (by decide)

private theorem rows19_1811 {m n : ℕ} (hg : n+19 ≤ m) (hlo : 1811 ≤ m) (hhi : m < 2287) : lcmInterval m 19 ≠ lcmInterval n 19 := by
  exact cover_sound hg [1823, 1831, 1847, 1861, 1879, 1889, 1907, 1913, 1931, 1949, 1951, 983, 983, 983, 1973, 1987, 2003, 2017, 2029, 2039, 2053, 2069, 2087, 2099, 2113, 2131, 2143, 2161, 2179, 1097, 1097, 1097, 1097, 1097, 2203, 2221, 2239, 2251, 2269, 2287] 1811 hlo hhi (by decide)

private theorem rows19 {m n : ℕ} (hg : n+19 ≤ m) (hhi : m < 2284) : lcmInterval m 19 ≠ lcmInterval n 19 := by
  by_cases split1331 : m < 1331
  · by_cases split761 : m < 761
    · exact rows19_19 hg (by omega) (by omega)
    · exact rows19_761 hg (by omega) (by omega)
  · by_cases split1811 : m < 1811
    · exact rows19_1331 hg (by omega) (by omega)
    · exact rows19_1811 hg (by omega) (by omega)

private theorem rows20_20 {m n : ℕ} (hg : n+20 ≤ m) (hlo : 20 ≤ m) (hhi : m < 829) : lcmInterval m 20 ≠ lcmInterval n 20 := by
  exact cover_sound hg [37, 53, 73, 89, 109, 127, 139, 157, 173, 193, 211, 229, 241, 257, 277, 293, 313, 331, 349, 367, 383, 401, 421, 439, 457, 467, 487, 503, 523, 541, 557, 577, 593, 613, 631, 647, 661, 677, 691, 709, 727, 743, 761, 773, 787, 797, 811, 829] 20 hlo hhi (by decide)

private theorem rows20_829 {m n : ℕ} (hg : n+20 ≤ m) (hlo : 829 ≤ m) (hhi : m < 1361) : lcmInterval m 20 ≠ lcmInterval n 20 := by
  exact cover_sound hg [839, 859, 877, 887, 907, 919, 937, 953, 971, 991, 1009, 1021, 1039, 1051, 1069, 1087, 1103, 1123, 1129, 571, 571, 1151, 1171, 1187, 1201, 1217, 1237, 1249, 1259, 1279, 1297, 1307, 1327, 673, 673, 673, 673, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361] 829 hlo hhi (by decide)

private theorem rows20_1361 {m n : ℕ} (hg : n+20 ≤ m) (hlo : 1361 ≤ m) (hhi : m < 2039) : lcmInterval m 20 ≠ lcmInterval n 20 := by
  exact cover_sound hg [1381, 1399, 1409, 1429, 1447, 1459, 1471, 1489, 1499, 1511, 1531, 1549, 1567, 1583, 1601, 1621, 1637, 1657, 1669, 839, 839, 839, 839, 1693, 1709, 1723, 1741, 1759, 1777, 1789, 1801, 1811, 1831, 1847, 1867, 1879, 1889, 1907, 1913, 1933, 1951, 983, 983, 1973, 1993, 2011, 2029, 2039] 1361 hlo hhi (by decide)

private theorem rows20_2039 {m n : ℕ} (hg : n+20 ≤ m) (hlo : 2039 ≤ m) (hhi : m < 2333) : lcmInterval m 20 ≠ lcmInterval n 20 := by
  exact cover_sound hg [2053, 2069, 2089, 2099, 2113, 2131, 2143, 2161, 2179, 1097, 1097, 1097, 1097, 2203, 2221, 2239, 2251, 2269, 2287, 2297, 2311, 1163, 1163, 2333] 2039 hlo hhi (by decide)

private theorem rows20 {m n : ℕ} (hg : n+20 ≤ m) (hhi : m < 2320) : lcmInterval m 20 ≠ lcmInterval n 20 := by
  by_cases split1361 : m < 1361
  · by_cases split829 : m < 829
    · exact rows20_20 hg (by omega) (by omega)
    · exact rows20_829 hg (by omega) (by omega)
  · by_cases split2039 : m < 2039
    · exact rows20_1361 hg (by omega) (by omega)
    · exact rows20_2039 hg (by omega) (by omega)

private theorem rows21_21 {m n : ℕ} (hg : n+21 ≤ m) (hlo : 21 ≤ m) (hhi : m < 829) : lcmInterval m 21 ≠ lcmInterval n 21 := by
  exact cover_sound hg [41, 61, 79, 97, 113, 131, 151, 167, 181, 199, 211, 229, 241, 257, 277, 293, 313, 331, 349, 367, 383, 401, 421, 439, 457, 467, 487, 503, 523, 541, 557, 577, 593, 613, 631, 647, 661, 677, 691, 709, 727, 743, 761, 773, 787, 797, 811, 829] 21 hlo hhi (by decide)

private theorem rows21_829 {m n : ℕ} (hg : n+21 ≤ m) (hlo : 829 ≤ m) (hhi : m < 1399) : lcmInterval m 21 ≠ lcmInterval n 21 := by
  exact cover_sound hg [839, 859, 877, 887, 907, 919, 937, 953, 971, 991, 1009, 1021, 1039, 1051, 1069, 1087, 1103, 1123, 1129, 571, 1151, 1171, 1187, 1201, 1217, 1237, 1249, 1259, 1279, 1297, 1307, 1327, 673, 673, 673, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1381, 1399] 829 hlo hhi (by decide)

private theorem rows21_1399 {m n : ℕ} (hg : n+21 ≤ m) (hlo : 1399 ≤ m) (hhi : m < 2099) : lcmInterval m 21 ≠ lcmInterval n 21 := by
  exact cover_sound hg [1409, 1429, 1447, 1459, 1471, 1489, 1499, 1511, 1531, 1549, 1567, 1583, 1601, 1621, 1637, 1657, 1669, 839, 839, 839, 1693, 1709, 1723, 1741, 1759, 1777, 1789, 1801, 1811, 1831, 1847, 1867, 1879, 1889, 1907, 1913, 1933, 1951, 983, 1973, 1993, 2011, 2029, 2039, 2053, 2069, 2089, 2099] 1399 hlo hhi (by decide)

private theorem rows21_2099 {m n : ℕ} (hg : n+21 ≤ m) (hlo : 2099 ≤ m) (hhi : m < 2437) : lcmInterval m 21 ≠ lcmInterval n 21 := by
  exact cover_sound hg [2113, 2131, 2143, 2161, 2179, 1097, 1097, 1097, 2203, 2221, 2239, 2251, 2269, 2287, 2297, 2311, 1163, 2333, 2351, 2371, 2389, 2399, 2417, 2437] 2099 hlo hhi (by decide)

private theorem rows21 {m n : ℕ} (hg : n+21 ≤ m) (hhi : m < 2436) : lcmInterval m 21 ≠ lcmInterval n 21 := by
  by_cases split1399 : m < 1399
  · by_cases split829 : m < 829
    · exact rows21_21 hg (by omega) (by omega)
    · exact rows21_829 hg (by omega) (by omega)
  · by_cases split2099 : m < 2099
    · exact rows21_1399 hg (by omega) (by omega)
    · exact rows21_2099 hg (by omega) (by omega)

private theorem rows22_22 {m n : ℕ} (hg : n+22 ≤ m) (hlo : 22 ≤ m) (hhi : m < 929) : lcmInterval m 22 ≠ lcmInterval n 22 := by
  exact cover_sound hg [43, 61, 83, 103, 113, 131, 151, 173, 193, 211, 233, 251, 271, 293, 313, 331, 353, 373, 389, 409, 431, 449, 467, 487, 509, 523, 541, 563, 577, 599, 619, 641, 661, 683, 701, 719, 739, 761, 773, 787, 809, 829, 839, 859, 881, 887, 907, 929] 22 hlo hhi (by decide)

private theorem rows22_929 {m n : ℕ} (hg : n+22 ≤ m) (hlo : 929 ≤ m) (hhi : m < 1601) : lcmInterval m 22 ≠ lcmInterval n 22 := by
  exact cover_sound hg [947, 967, 983, 997, 1019, 1039, 1061, 1069, 1091, 1109, 1129, 1151, 1171, 1193, 1213, 1231, 1249, 1259, 1279, 1301, 1321, 1327, 673, 673, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1381, 1399, 1409, 1429, 1451, 1471, 1493, 1511, 1531, 1553, 1571, 1583, 1601] 929 hlo hhi (by decide)

private theorem rows22_1601 {m n : ℕ} (hg : n+22 ≤ m) (hlo : 1601 ≤ m) (hhi : m < 2393) : lcmInterval m 22 ≠ lcmInterval n 22 := by
  exact cover_sound hg [1621, 1637, 1657, 1669, 839, 839, 1693, 1709, 1723, 1741, 1759, 1777, 1789, 1811, 1831, 1847, 1867, 1889, 1907, 1913, 1933, 1951, 1973, 1993, 2011, 2029, 2039, 2053, 2069, 2089, 2111, 2131, 2153, 2161, 2179, 1097, 1097, 2203, 2221, 2243, 2251, 2273, 2293, 2311, 2333, 2351, 2371, 2393] 1601 hlo hhi (by decide)

private theorem rows22_2393 {m n : ℕ} (hg : n+22 ≤ m) (hlo : 2393 ≤ m) (hhi : m < 2557) : lcmInterval m 22 ≠ lcmInterval n 22 := by
  exact cover_sound hg [2411, 2423, 2441, 2459, 2477, 1249, 1249, 1249, 1249, 2503, 2521, 2543, 2557] 2393 hlo hhi (by decide)

private theorem rows22 {m n : ℕ} (hg : n+22 ≤ m) (hhi : m < 2552) : lcmInterval m 22 ≠ lcmInterval n 22 := by
  by_cases split1601 : m < 1601
  · by_cases split929 : m < 929
    · exact rows22_22 hg (by omega) (by omega)
    · exact rows22_929 hg (by omega) (by omega)
  · by_cases split2393 : m < 2393
    · exact rows22_1601 hg (by omega) (by omega)
    · exact rows22_2393 hg (by omega) (by omega)

private theorem rows23_23 {m n : ℕ} (hg : n+23 ≤ m) (hlo : 23 ≤ m) (hhi : m < 929) : lcmInterval m 23 ≠ lcmInterval n 23 := by
  exact cover_sound hg [43, 61, 83, 103, 113, 131, 151, 173, 193, 211, 233, 251, 271, 293, 313, 331, 353, 373, 389, 409, 431, 449, 467, 487, 509, 523, 541, 563, 577, 599, 619, 641, 661, 683, 701, 719, 739, 761, 773, 787, 809, 829, 839, 859, 881, 887, 907, 929] 23 hlo hhi (by decide)

private theorem rows23_929 {m n : ℕ} (hg : n+23 ≤ m) (hlo : 929 ≤ m) (hhi : m < 1621) : lcmInterval m 23 ≠ lcmInterval n 23 := by
  exact cover_sound hg [947, 967, 983, 997, 1019, 1039, 1061, 1069, 1091, 1109, 1129, 1151, 1171, 1193, 1213, 1231, 1249, 1259, 1279, 1301, 1321, 1327, 673, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1381, 1399, 1409, 1429, 1451, 1471, 1493, 1511, 1531, 1553, 1571, 1583, 1601, 1621] 929 hlo hhi (by decide)

private theorem rows23_1621 {m n : ℕ} (hg : n+23 ≤ m) (hlo : 1621 ≤ m) (hhi : m < 2441) : lcmInterval m 23 ≠ lcmInterval n 23 := by
  exact cover_sound hg [1637, 1657, 1669, 839, 1693, 1709, 1723, 1741, 1759, 1777, 1789, 1811, 1831, 1847, 1867, 1889, 1907, 1913, 1933, 1951, 1973, 1993, 2011, 2029, 2039, 2053, 2069, 2089, 2111, 2131, 2153, 2161, 2179, 1097, 2203, 2221, 2243, 2251, 2273, 2293, 2311, 2333, 2351, 2371, 2393, 2411, 2423, 2441] 1621 hlo hhi (by decide)

private theorem rows23_2441 {m n : ℕ} (hg : n+23 ≤ m) (hlo : 2441 ≤ m) (hhi : m < 2683) : lcmInterval m 23 ≠ lcmInterval n 23 := by
  exact cover_sound hg [2459, 2477, 1249, 1249, 1249, 2503, 2521, 2543, 2557, 2579, 2593, 2609, 2621, 2633, 2647, 2663, 2683] 2441 hlo hhi (by decide)

private theorem rows23 {m n : ℕ} (hg : n+23 ≤ m) (hhi : m < 2668) : lcmInterval m 23 ≠ lcmInterval n 23 := by
  by_cases split1621 : m < 1621
  · by_cases split929 : m < 929
    · exact rows23_23 hg (by omega) (by omega)
    · exact rows23_929 hg (by omega) (by omega)
  · by_cases split2441 : m < 2441
    · exact rows23_1621 hg (by omega) (by omega)
    · exact rows23_2441 hg (by omega) (by omega)

private theorem rows24_24 {m n : ℕ} (hg : n+24 ≤ m) (hlo : 24 ≤ m) (hhi : m < 1063) : lcmInterval m 24 ≠ lcmInterval n 24 := by
  exact cover_sound hg [47, 71, 89, 113, 137, 157, 181, 199, 223, 241, 263, 283, 307, 331, 353, 373, 397, 421, 443, 467, 491, 509, 523, 547, 571, 593, 617, 641, 661, 683, 701, 719, 743, 761, 773, 797, 821, 839, 863, 887, 911, 929, 953, 977, 997, 1021, 1039, 1063] 24 hlo hhi (by decide)

private theorem rows24_1063 {m n : ℕ} (hg : n+24 ≤ m) (hlo : 1063 ≤ m) (hhi : m < 1871) : lcmInterval m 24 ≠ lcmInterval n 24 := by
  exact cover_sound hg [1087, 1109, 1129, 1153, 1171, 1193, 1217, 1237, 1259, 1283, 1307, 1327, 673, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1381, 1399, 1423, 1447, 1471, 1493, 1511, 1531, 1553, 1571, 1583, 1607, 1627, 1637, 1657, 1669, 1693, 1709, 1733, 1753, 1777, 1801, 1823, 1847, 1871] 1063 hlo hhi (by decide)

private theorem rows24_1871 {m n : ℕ} (hg : n+24 ≤ m) (hlo : 1871 ≤ m) (hhi : m < 2801) : lcmInterval m 24 ≠ lcmInterval n 24 := by
  exact cover_sound hg [1889, 1913, 1933, 1951, 1973, 1997, 2017, 2039, 2063, 2087, 2111, 2131, 2153, 2161, 2179, 2203, 2221, 2243, 2267, 2287, 2311, 2333, 2357, 2381, 2399, 2423, 2447, 2467, 2477, 1249, 1249, 2503, 2521, 2543, 2557, 2579, 2593, 2617, 2633, 2657, 2677, 2699, 2719, 2741, 2753, 2777, 2801] 1871 hlo hhi (by decide)

private theorem rows24 {m n : ℕ} (hg : n+24 ≤ m) (hhi : m < 2784) : lcmInterval m 24 ≠ lcmInterval n 24 := by
  by_cases split1063 : m < 1063
  · exact rows24_24 hg (by omega) (by omega)
  · by_cases split1871 : m < 1871
    · exact rows24_1063 hg (by omega) (by omega)
    · exact rows24_1871 hg (by omega) (by omega)

private theorem rows25_25 {m n : ℕ} (hg : n+25 ≤ m) (hlo : 25 ≤ m) (hhi : m < 1063) : lcmInterval m 25 ≠ lcmInterval n 25 := by
  exact cover_sound hg [47, 71, 89, 113, 137, 157, 181, 199, 223, 241, 263, 283, 307, 331, 353, 373, 397, 421, 443, 467, 491, 509, 523, 547, 571, 593, 617, 641, 661, 683, 701, 719, 743, 761, 773, 797, 821, 839, 863, 887, 911, 929, 953, 977, 997, 1021, 1039, 1063] 25 hlo hhi (by decide)

private theorem rows25_1063 {m n : ℕ} (hg : n+25 ≤ m) (hlo : 1063 ≤ m) (hhi : m < 1889) : lcmInterval m 25 ≠ lcmInterval n 25 := by
  exact cover_sound hg [1087, 1109, 1129, 1153, 1171, 1193, 1217, 1237, 1259, 1283, 1307, 1327, 673, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1381, 1399, 1423, 1447, 1471, 1493, 1511, 1531, 1553, 1571, 1583, 1607, 1627, 1637, 1657, 1669, 1693, 1709, 1733, 1753, 1777, 1801, 1823, 1847, 1871, 1889] 1063 hlo hhi (by decide)

private theorem rows25_1889 {m n : ℕ} (hg : n+25 ≤ m) (hlo : 1889 ≤ m) (hhi : m < 2861) : lcmInterval m 25 ≠ lcmInterval n 25 := by
  exact cover_sound hg [1913, 1933, 1951, 1973, 1997, 2017, 2039, 2063, 2087, 2111, 2131, 2153, 2161, 2179, 2203, 2221, 2243, 2267, 2287, 2311, 2333, 2357, 2381, 2399, 2423, 2447, 2467, 2477, 1249, 2503, 2521, 2543, 2557, 2579, 2593, 2617, 2633, 2657, 2677, 2699, 2719, 2741, 2753, 2777, 2801, 2819, 2843, 2861] 1889 hlo hhi (by decide)

private theorem rows25_2861 {m n : ℕ} (hg : n+25 ≤ m) (hlo : 2861 ≤ m) (hhi : m < 2963) : lcmInterval m 25 ≠ lcmInterval n 25 := by
  exact cover_sound hg [2879, 2903, 2927, 2939, 2963] 2861 hlo hhi (by decide)

private theorem rows25 {m n : ℕ} (hg : n+25 ≤ m) (hhi : m < 2963) : lcmInterval m 25 ≠ lcmInterval n 25 := by
  by_cases split1889 : m < 1889
  · by_cases split1063 : m < 1063
    · exact rows25_25 hg (by omega) (by omega)
    · exact rows25_1063 hg (by omega) (by omega)
  · by_cases split2861 : m < 2861
    · exact rows25_1889 hg (by omega) (by omega)
    · exact rows25_2861 hg (by omega) (by omega)

private theorem rows26_26 {m n : ℕ} (hg : n+26 ≤ m) (hlo : 26 ≤ m) (hhi : m < 1087) : lcmInterval m 26 ≠ lcmInterval n 26 := by
  exact cover_sound hg [47, 73, 97, 113, 139, 163, 181, 199, 223, 241, 263, 283, 307, 331, 353, 379, 401, 421, 443, 467, 491, 509, 523, 547, 571, 593, 619, 643, 661, 683, 709, 733, 757, 773, 797, 823, 839, 863, 887, 911, 937, 953, 977, 997, 1021, 1039, 1063, 1087] 26 hlo hhi (by decide)

private theorem rows26_1087 {m n : ℕ} (hg : n+26 ≤ m) (hlo : 1087 ≤ m) (hhi : m < 1951) : lcmInterval m 26 ≠ lcmInterval n 26 := by
  exact cover_sound hg [1109, 1129, 1153, 1171, 1193, 1217, 1237, 1259, 1283, 1307, 1327, 673, 677, 677, 677, 677, 677, 677, 677, 1361, 1381, 1399, 1423, 1447, 1471, 1493, 1511, 1531, 1553, 1579, 1601, 1627, 1637, 1663, 1669, 1693, 1709, 1733, 1759, 1783, 1801, 1823, 1847, 1873, 1889, 1913, 1933, 1951] 1087 hlo hhi (by decide)

private theorem rows26_1951 {m n : ℕ} (hg : n+26 ≤ m) (hlo : 1951 ≤ m) (hhi : m < 2972) : lcmInterval m 26 ≠ lcmInterval n 26 := by
  exact cover_sound hg [1973, 1999, 2017, 2039, 2063, 2089, 2113, 2137, 2161, 2179, 2203, 2221, 2243, 2269, 2293, 2311, 2333, 2357, 2383, 2399, 2423, 2447, 2473, 2477, 2503, 2521, 2543, 2557, 2579, 2593, 2617, 2633, 2659, 2683, 2707, 2731, 2753, 2777, 2803, 2819, 2843, 2861, 2887, 2909, 2927, 2953, 2971, 1493] 1951 hlo hhi (by decide)

private theorem rows26_2972 {m n : ℕ} (hg : n+26 ≤ m) (hlo : 2972 ≤ m) (hhi : m < 3023) : lcmInterval m 26 ≠ lcmInterval n 26 := by
  exact cover_sound hg [1499, 2999, 3023] 2972 hlo hhi (by decide)

private theorem rows26 {m n : ℕ} (hg : n+26 ≤ m) (hhi : m < 3016) : lcmInterval m 26 ≠ lcmInterval n 26 := by
  by_cases split1951 : m < 1951
  · by_cases split1087 : m < 1087
    · exact rows26_26 hg (by omega) (by omega)
    · exact rows26_1087 hg (by omega) (by omega)
  · by_cases split2972 : m < 2972
    · exact rows26_1951 hg (by omega) (by omega)
    · exact rows26_2972 hg (by omega) (by omega)

private theorem rows27_27 {m n : ℕ} (hg : n+27 ≤ m) (hlo : 27 ≤ m) (hhi : m < 1109) : lcmInterval m 27 ≠ lcmInterval n 27 := by
  exact cover_sound hg [53, 79, 103, 127, 151, 173, 199, 223, 241, 263, 283, 307, 331, 353, 379, 401, 421, 443, 467, 491, 509, 523, 547, 571, 593, 619, 643, 661, 683, 709, 733, 757, 773, 797, 823, 839, 863, 887, 911, 937, 953, 977, 997, 1021, 1039, 1063, 1087, 1109] 27 hlo hhi (by decide)

private theorem rows27_1109 {m n : ℕ} (hg : n+27 ≤ m) (hlo : 1109 ≤ m) (hhi : m < 1999) : lcmInterval m 27 ≠ lcmInterval n 27 := by
  exact cover_sound hg [1129, 1153, 1171, 1193, 1217, 1237, 1259, 1283, 1307, 1327, 677, 677, 677, 677, 677, 677, 677, 1361, 1381, 1399, 1423, 1447, 1471, 1493, 1511, 1531, 1553, 1579, 1601, 1627, 1637, 1663, 1669, 1693, 1709, 1733, 1759, 1783, 1801, 1823, 1847, 1873, 1889, 1913, 1933, 1951, 1973, 1999] 1109 hlo hhi (by decide)

private theorem rows27_1999 {m n : ℕ} (hg : n+27 ≤ m) (hlo : 1999 ≤ m) (hhi : m < 3023) : lcmInterval m 27 ≠ lcmInterval n 27 := by
  exact cover_sound hg [2017, 2039, 2063, 2089, 2113, 2137, 2161, 2179, 2203, 2221, 2243, 2269, 2293, 2311, 2333, 2357, 2383, 2399, 2423, 2447, 2473, 2477, 2503, 2521, 2543, 2557, 2579, 2593, 2617, 2633, 2659, 2683, 2707, 2731, 2753, 2777, 2803, 2819, 2843, 2861, 2887, 2909, 2927, 2953, 2971, 1499, 2999, 3023] 1999 hlo hhi (by decide)

private theorem rows27_3023 {m n : ℕ} (hg : n+27 ≤ m) (hlo : 3023 ≤ m) (hhi : m < 3137) : lcmInterval m 27 ≠ lcmInterval n 27 := by
  exact cover_sound hg [3049, 3067, 3089, 3109, 3121, 3137] 3023 hlo hhi (by decide)

private theorem rows27 {m n : ℕ} (hg : n+27 ≤ m) (hhi : m < 3132) : lcmInterval m 27 ≠ lcmInterval n 27 := by
  by_cases split1999 : m < 1999
  · by_cases split1109 : m < 1109
    · exact rows27_27 hg (by omega) (by omega)
    · exact rows27_1109 hg (by omega) (by omega)
  · by_cases split3023 : m < 3023
    · exact rows27_1999 hg (by omega) (by omega)
    · exact rows27_3023 hg (by omega) (by omega)

private theorem rows28_28 {m n : ℕ} (hg : n+28 ≤ m) (hlo : 28 ≤ m) (hhi : m < 1171) : lcmInterval m 28 ≠ lcmInterval n 28 := by
  exact cover_sound hg [53, 79, 107, 131, 157, 181, 199, 227, 251, 277, 293, 317, 337, 359, 383, 409, 433, 461, 487, 509, 523, 547, 571, 599, 619, 647, 673, 701, 727, 751, 773, 797, 823, 839, 863, 887, 911, 937, 953, 977, 997, 1021, 1049, 1069, 1097, 1123, 1151, 1171] 28 hlo hhi (by decide)

private theorem rows28_1171 {m n : ℕ} (hg : n+28 ≤ m) (hlo : 1171 ≤ m) (hhi : m < 2141) : lcmInterval m 28 ≠ lcmInterval n 28 := by
  exact cover_sound hg [1193, 1217, 1237, 1259, 1283, 1307, 1327, 677, 677, 677, 677, 677, 677, 1361, 1381, 1409, 1433, 1459, 1487, 1511, 1531, 1559, 1583, 1609, 1637, 1663, 1669, 1697, 1723, 1747, 1759, 1787, 1811, 1831, 1847, 1873, 1901, 1913, 1933, 1951, 1979, 2003, 2029, 2053, 2081, 2099, 2113, 2141] 1171 hlo hhi (by decide)

private theorem rows28_2141 {m n : ℕ} (hg : n+28 ≤ m) (hlo : 2141 ≤ m) (hhi : m < 3257) : lcmInterval m 28 ≠ lcmInterval n 28 := by
  exact cover_sound hg [2161, 2179, 2207, 2221, 2243, 2269, 2297, 2311, 2339, 2357, 2383, 2411, 2437, 2459, 2477, 2503, 2531, 2557, 2579, 2593, 2621, 2647, 2671, 2699, 2719, 2741, 2767, 2791, 2819, 2843, 2861, 2887, 2909, 2927, 2953, 2971, 2999, 3023, 3049, 3067, 3089, 3109, 3137, 3163, 3191, 3217, 3229, 3257] 2141 hlo hhi (by decide)

private theorem rows28 {m n : ℕ} (hg : n+28 ≤ m) (hhi : m < 3248) : lcmInterval m 28 ≠ lcmInterval n 28 := by
  by_cases split1171 : m < 1171
  · exact rows28_28 hg (by omega) (by omega)
  · by_cases split2141 : m < 2141
    · exact rows28_1171 hg (by omega) (by omega)
    · exact rows28_2141 hg (by omega) (by omega)

private theorem rows29_29 {m n : ℕ} (hg : n+29 ≤ m) (hlo : 29 ≤ m) (hhi : m < 1171) : lcmInterval m 29 ≠ lcmInterval n 29 := by
  exact cover_sound hg [53, 79, 107, 131, 157, 181, 199, 227, 251, 277, 293, 317, 337, 359, 383, 409, 433, 461, 487, 509, 523, 547, 571, 599, 619, 647, 673, 701, 727, 751, 773, 797, 823, 839, 863, 887, 911, 937, 953, 977, 997, 1021, 1049, 1069, 1097, 1123, 1151, 1171] 29 hlo hhi (by decide)

private theorem rows29_1171 {m n : ℕ} (hg : n+29 ≤ m) (hlo : 1171 ≤ m) (hhi : m < 2161) : lcmInterval m 29 ≠ lcmInterval n 29 := by
  exact cover_sound hg [1193, 1217, 1237, 1259, 1283, 1307, 1327, 677, 677, 677, 677, 677, 1361, 1381, 1409, 1433, 1459, 1487, 1511, 1531, 1559, 1583, 1609, 1637, 1663, 1669, 1697, 1723, 1747, 1759, 1787, 1811, 1831, 1847, 1873, 1901, 1913, 1933, 1951, 1979, 2003, 2029, 2053, 2081, 2099, 2113, 2141, 2161] 1171 hlo hhi (by decide)

private theorem rows29_2161 {m n : ℕ} (hg : n+29 ≤ m) (hlo : 2161 ≤ m) (hhi : m < 3271) : lcmInterval m 29 ≠ lcmInterval n 29 := by
  exact cover_sound hg [2179, 2207, 2221, 2243, 2269, 2297, 2311, 2339, 2357, 2383, 2411, 2437, 2459, 2477, 2503, 2531, 2557, 2579, 2593, 2621, 2647, 2671, 2699, 2719, 2741, 2767, 2791, 2819, 2843, 2861, 2887, 2909, 2927, 2953, 2971, 2999, 3023, 3049, 3067, 3089, 3109, 3137, 3163, 3191, 3217, 3229, 3257, 3271] 2161 hlo hhi (by decide)

private theorem rows29_3271 {m n : ℕ} (hg : n+29 ≤ m) (hlo : 3271 ≤ m) (hhi : m < 4127) : lcmInterval m 29 ≠ lcmInterval n 29 := by
  exact cover_sound hg [3299, 3323, 3347, 3373, 3391, 3413, 3433, 3461, 3469, 3491, 3517, 3541, 3559, 3583, 3607, 3631, 3659, 3677, 3701, 3727, 3739, 3767, 3793, 3821, 3847, 3863, 3889, 3917, 3943, 3967, 3989, 4013, 4027, 4051, 4079, 4099, 4127] 3271 hlo hhi (by decide)

private theorem rows29 {m n : ℕ} (hg : n+29 ≤ m) (hhi : m < 4124) : lcmInterval m 29 ≠ lcmInterval n 29 := by
  by_cases split2161 : m < 2161
  · by_cases split1171 : m < 1171
    · exact rows29_29 hg (by omega) (by omega)
    · exact rows29_1171 hg (by omega) (by omega)
  · by_cases split3271 : m < 3271
    · exact rows29_2161 hg (by omega) (by omega)
    · exact rows29_3271 hg (by omega) (by omega)

private theorem rows30_30 {m n : ℕ} (hg : n+30 ≤ m) (hlo : 30 ≤ m) (hhi : m < 1327) : lcmInterval m 30 ≠ lcmInterval n 30 := by
  exact cover_sound hg [59, 89, 113, 139, 167, 197, 227, 257, 283, 313, 337, 367, 397, 421, 449, 479, 509, 523, 547, 577, 607, 631, 661, 691, 719, 743, 773, 797, 827, 857, 887, 911, 941, 971, 997, 1021, 1051, 1069, 1097, 1123, 1153, 1181, 1201, 1231, 1259, 1289, 1319, 1327] 30 hlo hhi (by decide)

private theorem rows30_1327 {m n : ℕ} (hg : n+30 ≤ m) (hlo : 1327 ≤ m) (hhi : m < 2477) : lcmInterval m 30 ≠ lcmInterval n 30 := by
  exact cover_sound hg [677, 677, 677, 677, 1361, 1381, 1409, 1439, 1459, 1489, 1511, 1531, 1559, 1583, 1613, 1637, 1667, 1697, 1723, 1753, 1783, 1811, 1831, 1861, 1889, 1913, 1933, 1951, 1979, 2003, 2029, 2053, 2083, 2113, 2143, 2161, 2179, 2207, 2237, 2267, 2297, 2311, 2341, 2371, 2399, 2423, 2447, 2477] 1327 hlo hhi (by decide)

private theorem rows30_2477 {m n : ℕ} (hg : n+30 ≤ m) (hlo : 2477 ≤ m) (hhi : m < 3491) : lcmInterval m 30 ≠ lcmInterval n 30 := by
  exact cover_sound hg [2503, 2531, 2557, 2579, 2609, 2633, 2663, 2693, 2719, 2749, 2777, 2803, 2833, 2861, 2887, 2917, 2939, 2969, 2999, 3023, 3049, 3079, 3109, 3137, 3167, 3191, 3221, 3251, 3271, 3301, 3331, 3361, 3391, 3413, 3433, 3463, 3491] 2477 hlo hhi (by decide)

private theorem rows30 {m n : ℕ} (hg : n+30 ≤ m) (hhi : m < 3480) : lcmInterval m 30 ≠ lcmInterval n 30 := by
  by_cases split1327 : m < 1327
  · exact rows30_30 hg (by omega) (by omega)
  · by_cases split2477 : m < 2477
    · exact rows30_1327 hg (by omega) (by omega)
    · exact rows30_2477 hg (by omega) (by omega)

private theorem rows31_31 {m n : ℕ} (hg : n+31 ≤ m) (hlo : 31 ≤ m) (hhi : m < 1327) : lcmInterval m 31 ≠ lcmInterval n 31 := by
  exact cover_sound hg [61, 89, 113, 139, 167, 197, 227, 257, 283, 313, 337, 367, 397, 421, 449, 479, 509, 523, 547, 577, 607, 631, 661, 691, 719, 743, 773, 797, 827, 857, 887, 911, 941, 971, 997, 1021, 1051, 1069, 1097, 1123, 1153, 1181, 1201, 1231, 1259, 1289, 1319, 1327] 31 hlo hhi (by decide)

private theorem rows31_1327 {m n : ℕ} (hg : n+31 ≤ m) (hlo : 1327 ≤ m) (hhi : m < 2503) : lcmInterval m 31 ≠ lcmInterval n 31 := by
  exact cover_sound hg [677, 677, 677, 1361, 1381, 1409, 1439, 1459, 1489, 1511, 1531, 1559, 1583, 1613, 1637, 1667, 1697, 1723, 1753, 1783, 1811, 1831, 1861, 1889, 1913, 1933, 1951, 1979, 2003, 2029, 2053, 2083, 2113, 2143, 2161, 2179, 2207, 2237, 2267, 2297, 2311, 2341, 2371, 2399, 2423, 2447, 2477, 2503] 1327 hlo hhi (by decide)

private theorem rows31_2503 {m n : ℕ} (hg : n+31 ≤ m) (hlo : 2503 ≤ m) (hhi : m < 3797) : lcmInterval m 31 ≠ lcmInterval n 31 := by
  exact cover_sound hg [2531, 2557, 2579, 2609, 2633, 2663, 2693, 2719, 2749, 2777, 2803, 2833, 2861, 2887, 2917, 2939, 2969, 2999, 3023, 3049, 3079, 3109, 3137, 3167, 3191, 3221, 3251, 3271, 3301, 3331, 3361, 3391, 3413, 3433, 3463, 3491, 3517, 3547, 3571, 3593, 3623, 3643, 3673, 3701, 3727, 3739, 3769, 3797] 2503 hlo hhi (by decide)

private theorem rows31_3797 {m n : ℕ} (hg : n+31 ≤ m) (hlo : 3797 ≤ m) (hhi : m < 3989) : lcmInterval m 31 ≠ lcmInterval n 31 := by
  exact cover_sound hg [3823, 3853, 3881, 3911, 3931, 3947, 3967, 3989] 3797 hlo hhi (by decide)

private theorem rows31 {m n : ℕ} (hg : n+31 ≤ m) (hhi : m < 3988) : lcmInterval m 31 ≠ lcmInterval n 31 := by
  by_cases split2503 : m < 2503
  · by_cases split1327 : m < 1327
    · exact rows31_31 hg (by omega) (by omega)
    · exact rows31_1327 hg (by omega) (by omega)
  · by_cases split3797 : m < 3797
    · exact rows31_2503 hg (by omega) (by omega)
    · exact rows31_3797 hg (by omega) (by omega)

private theorem rows32_32 {m n : ℕ} (hg : n+32 ≤ m) (hlo : 32 ≤ m) (hhi : m < 1329) : lcmInterval m 32 ≠ lcmInterval n 32 := by
  exact cover_sound hg [61, 89, 113, 139, 167, 199, 229, 257, 283, 313, 337, 367, 397, 421, 449, 479, 509, 541, 571, 601, 631, 661, 691, 719, 751, 773, 797, 829, 859, 887, 919, 947, 977, 1009, 1039, 1069, 1097, 1129, 1153, 1181, 1213, 1237, 1259, 1291, 1321, 1327, 677, 677] 32 hlo hhi (by decide)

private theorem rows32_1329 {m n : ℕ} (hg : n+32 ≤ m) (hlo : 1329 ≤ m) (hhi : m < 2633) : lcmInterval m 32 ≠ lcmInterval n 32 := by
  exact cover_sound hg [1361, 1381, 1409, 1439, 1471, 1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699, 1723, 1753, 1783, 1811, 1831, 1861, 1889, 1913, 1933, 1951, 1979, 2011, 2039, 2069, 2099, 2131, 2161, 2179, 2207, 2239, 2269, 2297, 2311, 2341, 2371, 2399, 2423, 2447, 2477, 2503, 2531, 2557, 2579, 2609, 2633] 1329 hlo hhi (by decide)

private theorem rows32_2633 {m n : ℕ} (hg : n+32 ≤ m) (hlo : 2633 ≤ m) (hhi : m < 3733) : lcmInterval m 32 ≠ lcmInterval n 32 := by
  exact cover_sound hg [2663, 2693, 2719, 2749, 2777, 2803, 2833, 2861, 2887, 2917, 2939, 2971, 3001, 3023, 3049, 3079, 3109, 3137, 3169, 3191, 3221, 3253, 3271, 3301, 3331, 3361, 3391, 3413, 3433, 3463, 3491, 3517, 3547, 3571, 3593, 3623, 3643, 3673, 3701, 3733] 2633 hlo hhi (by decide)

private theorem rows32 {m n : ℕ} (hg : n+32 ≤ m) (hhi : m < 3712) : lcmInterval m 32 ≠ lcmInterval n 32 := by
  by_cases split1329 : m < 1329
  · exact rows32_32 hg (by omega) (by omega)
  · by_cases split2633 : m < 2633
    · exact rows32_1329 hg (by omega) (by omega)
    · exact rows32_2633 hg (by omega) (by omega)

private theorem rows33_33 {m n : ℕ} (hg : n+33 ≤ m) (hlo : 33 ≤ m) (hhi : m < 1361) : lcmInterval m 33 ≠ lcmInterval n 33 := by
  exact cover_sound hg [61, 89, 113, 139, 167, 199, 229, 257, 283, 313, 337, 367, 397, 421, 449, 479, 509, 541, 571, 601, 631, 661, 691, 719, 751, 773, 797, 829, 859, 887, 919, 947, 977, 1009, 1039, 1069, 1097, 1129, 1153, 1181, 1213, 1237, 1259, 1291, 1321, 1327, 677, 1361] 33 hlo hhi (by decide)

private theorem rows33_1361 {m n : ℕ} (hg : n+33 ≤ m) (hlo : 1361 ≤ m) (hhi : m < 2663) : lcmInterval m 33 ≠ lcmInterval n 33 := by
  exact cover_sound hg [1381, 1409, 1439, 1471, 1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699, 1723, 1753, 1783, 1811, 1831, 1861, 1889, 1913, 1933, 1951, 1979, 2011, 2039, 2069, 2099, 2131, 2161, 2179, 2207, 2239, 2269, 2297, 2311, 2341, 2371, 2399, 2423, 2447, 2477, 2503, 2531, 2557, 2579, 2609, 2633, 2663] 1361 hlo hhi (by decide)

private theorem rows33_2663 {m n : ℕ} (hg : n+33 ≤ m) (hlo : 2663 ≤ m) (hhi : m < 3853) : lcmInterval m 33 ≠ lcmInterval n 33 := by
  exact cover_sound hg [2693, 2719, 2749, 2777, 2803, 2833, 2861, 2887, 2917, 2939, 2971, 3001, 3023, 3049, 3079, 3109, 3137, 3169, 3191, 3221, 3253, 3271, 3301, 3331, 3361, 3391, 3413, 3433, 3463, 3491, 3517, 3547, 3571, 3593, 3623, 3643, 3673, 3701, 3733, 3761, 3793, 3823, 3853] 2663 hlo hhi (by decide)

private theorem rows33 {m n : ℕ} (hg : n+33 ≤ m) (hhi : m < 3828) : lcmInterval m 33 ≠ lcmInterval n 33 := by
  by_cases split1361 : m < 1361
  · exact rows33_33 hg (by omega) (by omega)
  · by_cases split2663 : m < 2663
    · exact rows33_1361 hg (by omega) (by omega)
    · exact rows33_2663 hg (by omega) (by omega)

private theorem primes34_0 {m n k : ℕ} (hw : 34 ≤ k) (hg : n+k ≤ m) (hlo : 0 ≤ m) (hhi : m < 1409) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [31, 61, 89, 113, 139, 173, 199, 233, 263, 293, 317, 349, 383, 409, 443, 467, 499, 523, 557, 587, 619, 653, 683, 709, 743, 773, 797, 829, 863, 887, 919, 953, 983, 1013, 1039, 1069, 1103, 1129, 1163, 1193, 1223, 1249, 1283, 1307, 1327, 1361, 1381, 1409] 0 hlo hhi (by decide)

private theorem primes34_1409 {m n k : ℕ} (hw : 34 ≤ k) (hg : n+k ≤ m) (hlo : 1409 ≤ m) (hhi : m < 2767) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [1439, 1471, 1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699, 1733, 1759, 1789, 1823, 1847, 1879, 1913, 1933, 1951, 1979, 2011, 2039, 2069, 2099, 2131, 2161, 2179, 2213, 2243, 2273, 2297, 2311, 2341, 2371, 2399, 2423, 2447, 2477, 2503, 2531, 2557, 2591, 2621, 2647, 2677, 2711, 2741, 2767] 1409 hlo hhi (by decide)

private theorem primes34_2767 {m n k : ℕ} (hw : 34 ≤ k) (hg : n+k ≤ m) (hlo : 2767 ≤ m) (hhi : m < 4139) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [2801, 2833, 2861, 2887, 2917, 2939, 2971, 3001, 3023, 3049, 3083, 3109, 3137, 3169, 3203, 3229, 3259, 3271, 3301, 3331, 3361, 3391, 3413, 3433, 3467, 3499, 3533, 3559, 3593, 3623, 3643, 3677, 3709, 3739, 3769, 3803, 3833, 3863, 3889, 3923, 3947, 3967, 4001, 4027, 4057, 4091, 4111, 4139] 2767 hlo hhi (by decide)

private theorem primes34_4139 {m n k : ℕ} (hw : 34 ≤ k) (hg : n+k ≤ m) (hlo : 4139 ≤ m) (hhi : m < 5507) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [4159, 4177, 4211, 4243, 4273, 4297, 4327, 4357, 4391, 4423, 4457, 4483, 4517, 4549, 4583, 4603, 4637, 4663, 4691, 4723, 4751, 4783, 4817, 4831, 4861, 4889, 4919, 4951, 4973, 5003, 5023, 5051, 5081, 5113, 5147, 5179, 5209, 5237, 5261, 5281, 5309, 5333, 5351, 5381, 5413, 5443, 5477, 5507] 4139 hlo hhi (by decide)

private theorem primes34_5507 {m n k : ℕ} (hw : 34 ≤ k) (hg : n+k ≤ m) (hlo : 5507 ≤ m) (hhi : m < 6883) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [5531, 5563, 5591, 5623, 5657, 5689, 5717, 5749, 5783, 5813, 5843, 5869, 5903, 5927, 5953, 5987, 6011, 6043, 6073, 6101, 6133, 6163, 6197, 6229, 6263, 6287, 6317, 6343, 6373, 6397, 6427, 6451, 6481, 6491, 6521, 6553, 6581, 6607, 6637, 6661, 6691, 6719, 6737, 6763, 6793, 6827, 6857, 6883] 5507 hlo hhi (by decide)

private theorem primes34_6883 {m n k : ℕ} (hw : 34 ≤ k) (hg : n+k ≤ m) (hlo : 6883 ≤ m) (hhi : m < 8273) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [6917, 6949, 6983, 7013, 7043, 7069, 7103, 7129, 7159, 7193, 7219, 7253, 7283, 7309, 7333, 7351, 7369, 7393, 7417, 7451, 7481, 7507, 7541, 7573, 7607, 7639, 7673, 7703, 7727, 7759, 7793, 7823, 7853, 7883, 7907, 7937, 7963, 7993, 8017, 8039, 8069, 8101, 8123, 8147, 8179, 8209, 8243, 8273] 6883 hlo hhi (by decide)

private theorem primes34_8273 {m n k : ℕ} (hw : 34 ≤ k) (hg : n+k ≤ m) (hlo : 8273 ≤ m) (hhi : m < 9497) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [8297, 8329, 8363, 8389, 8423, 8447, 8467, 8501, 8527, 8543, 8573, 8599, 8629, 8663, 8693, 8719, 8753, 8783, 8807, 8839, 8867, 8893, 8923, 8951, 8971, 9001, 9029, 9059, 9091, 9109, 9137, 9161, 9187, 9221, 9241, 9257, 9283, 9311, 9343, 9377, 9403, 9437, 9467, 9497] 8273 hlo hhi (by decide)

private theorem primes34 {m n k : ℕ} (hw : 34 ≤ k) (hg : n+k ≤ m) (hhi : m < 9472) : lcmInterval m k ≠ lcmInterval n k := by
  by_cases split4139 : m < 4139
  · by_cases split1409 : m < 1409
    · exact primes34_0 hw hg (by omega) (by omega)
    · by_cases split2767 : m < 2767
      · exact primes34_1409 hw hg (by omega) (by omega)
      · exact primes34_2767 hw hg (by omega) (by omega)
  · by_cases split6883 : m < 6883
    · by_cases split5507 : m < 5507
      · exact primes34_4139 hw hg (by omega) (by omega)
      · exact primes34_5507 hw hg (by omega) (by omega)
    · by_cases split8273 : m < 8273
      · exact primes34_6883 hw hg (by omega) (by omega)
      · exact primes34_8273 hw hg (by omega) (by omega)

private theorem primes38_0 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hlo : 0 ≤ m) (hhi : m < 1637) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [37, 73, 109, 139, 173, 211, 241, 277, 313, 349, 383, 421, 457, 491, 523, 557, 593, 631, 661, 691, 727, 761, 797, 829, 863, 887, 919, 953, 991, 1021, 1051, 1087, 1123, 1153, 1187, 1223, 1259, 1297, 1327, 1361, 1399, 1433, 1471, 1499, 1531, 1567, 1601, 1637] 0 hlo hhi (by decide)

private theorem primes38_1637 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hlo : 1637 ≤ m) (hhi : m < 3169) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [1669, 1699, 1733, 1759, 1789, 1823, 1861, 1889, 1913, 1951, 1987, 2017, 2053, 2089, 2113, 2143, 2179, 2213, 2251, 2287, 2311, 2347, 2383, 2417, 2447, 2477, 2503, 2539, 2557, 2593, 2621, 2659, 2693, 2731, 2767, 2803, 2837, 2861, 2897, 2927, 2963, 3001, 3037, 3067, 3089, 3121, 3137, 3169] 1637 hlo hhi (by decide)

private theorem primes38_3169 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hlo : 3169 ≤ m) (hhi : m < 4657) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [3203, 3229, 3259, 3271, 3307, 3343, 3373, 3407, 3433, 3469, 3499, 3533, 3571, 3607, 3643, 3677, 3709, 3739, 3769, 3803, 3833, 3863, 3889, 3923, 3947, 3967, 4003, 4027, 4057, 4093, 4129, 4159, 4177, 4211, 4243, 4273, 4297, 4327, 4363, 4397, 4423, 4457, 4493, 4523, 4561, 4597, 4621, 4657] 3169 hlo hhi (by decide)

private theorem primes38_4657 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hlo : 4657 ≤ m) (hhi : m < 6211) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [4691, 4729, 4759, 4793, 4831, 4861, 4889, 4919, 4957, 4993, 5023, 5059, 5087, 5119, 5153, 5189, 5227, 5261, 5297, 5333, 5351, 5387, 5419, 5449, 5483, 5521, 5557, 5591, 5623, 5659, 5693, 5717, 5749, 5783, 5821, 5857, 5881, 5903, 5939, 5953, 5987, 6011, 6047, 6079, 6113, 6151, 6173, 6211] 4657 hlo hhi (by decide)

private theorem primes38_6211 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hlo : 6211 ≤ m) (hhi : m < 7687) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [6247, 6277, 6311, 6343, 6379, 6397, 6427, 6451, 6481, 6491, 6529, 6563, 6599, 6637, 6673, 6709, 6737, 6763, 6793, 6829, 6863, 6899, 6917, 6949, 6983, 7019, 7057, 7079, 7109, 7129, 7159, 7193, 7229, 7253, 7283, 7321, 7351, 7369, 7393, 7417, 7451, 7489, 7523, 7561, 7591, 7621, 7649, 7687] 6211 hlo hhi (by decide)

private theorem primes38_7687 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hlo : 7687 ≤ m) (hhi : m < 9241) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [7723, 7759, 7793, 7829, 7867, 7901, 7937, 7963, 7993, 8017, 8053, 8089, 8123, 8161, 8191, 8221, 8243, 8273, 8311, 8329, 8363, 8389, 8423, 8461, 8467, 8501, 8539, 8573, 8609, 8647, 8681, 8719, 8753, 8783, 8821, 8849, 8887, 8923, 8951, 8971, 9007, 9043, 9067, 9103, 9137, 9173, 9209, 9241] 7687 hlo hhi (by decide)

private theorem primes38_9241 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hlo : 9241 ≤ m) (hhi : m < 10799) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [9277, 9311, 9349, 9377, 9413, 9439, 9473, 9511, 9547, 9551, 9587, 9623, 9661, 9697, 9733, 9769, 9803, 9839, 9871, 9907, 9941, 9973, 10009, 10039, 10069, 10103, 10141, 10177, 10211, 10247, 10273, 10303, 10337, 10369, 10399, 10433, 10463, 10501, 10531, 10567, 10601, 10639, 10667, 10691, 10729, 10753, 10789, 10799] 9241 hlo hhi (by decide)

private theorem primes38_10799 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hlo : 10799 ≤ m) (hhi : m < 12347) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [10837, 10867, 10903, 10939, 10973, 11003, 11027, 11059, 11093, 11131, 11161, 11197, 11213, 11251, 11287, 11321, 11353, 11383, 11411, 11447, 11483, 11519, 11551, 11587, 11621, 11657, 11689, 11719, 11743, 11779, 11813, 11839, 11867, 11903, 11941, 11971, 12007, 12043, 12073, 12109, 12143, 12163, 12197, 12227, 12263, 12301, 12329, 12347] 10799 hlo hhi (by decide)

private theorem primes38_12347 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hlo : 12347 ≤ m) (hhi : m < 13879) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [12379, 12413, 12451, 12487, 12517, 12553, 12589, 12619, 12653, 12689, 12721, 12757, 12791, 12829, 12853, 12889, 12923, 12959, 12983, 13009, 13043, 13063, 13099, 13127, 13163, 13187, 13219, 13249, 13267, 13297, 13331, 13367, 13399, 13421, 13457, 13487, 13523, 13553, 13591, 13627, 13649, 13687, 13723, 13759, 13789, 13807, 13841, 13879] 12347 hlo hhi (by decide)

private theorem primes38_13879 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hlo : 13879 ≤ m) (hhi : m < 15451) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [13913, 13933, 13967, 13999, 14033, 14071, 14107, 14143, 14177, 14207, 14243, 14281, 14303, 14341, 14369, 14407, 14437, 14461, 14489, 14519, 14557, 14593, 14629, 14657, 14683, 14717, 14753, 14783, 14821, 14851, 14887, 14923, 14957, 14983, 15017, 15053, 15091, 15121, 15149, 15187, 15217, 15241, 15277, 15313, 15349, 15383, 15413, 15451] 13879 hlo hhi (by decide)

private theorem primes38_15451 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hlo : 15451 ≤ m) (hhi : m < 15643) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [15473, 15511, 15541, 15569, 15607, 15643] 15451 hlo hhi (by decide)

private theorem primes38 {m n k : ℕ} (hw : 38 ≤ k) (hg : n+k ≤ m) (hhi : m < 15616) : lcmInterval m k ≠ lcmInterval n k := by
  by_cases split7687 : m < 7687
  · by_cases split3169 : m < 3169
    · by_cases split1637 : m < 1637
      · exact primes38_0 hw hg (by omega) (by omega)
      · exact primes38_1637 hw hg (by omega) (by omega)
    · by_cases split4657 : m < 4657
      · exact primes38_3169 hw hg (by omega) (by omega)
      · by_cases split6211 : m < 6211
        · exact primes38_4657 hw hg (by omega) (by omega)
        · exact primes38_6211 hw hg (by omega) (by omega)
  · by_cases split12347 : m < 12347
    · by_cases split9241 : m < 9241
      · exact primes38_7687 hw hg (by omega) (by omega)
      · by_cases split10799 : m < 10799
        · exact primes38_9241 hw hg (by omega) (by omega)
        · exact primes38_10799 hw hg (by omega) (by omega)
    · by_cases split13879 : m < 13879
      · exact primes38_12347 hw hg (by omega) (by omega)
      · by_cases split15451 : m < 15451
        · exact primes38_13879 hw hg (by omega) (by omega)
        · exact primes38_15451 hw hg (by omega) (by omega)

private theorem primes62_0 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 0 ≤ m) (hhi : m < 2767) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [61, 113, 173, 233, 293, 353, 409, 467, 523, 577, 631, 691, 751, 811, 863, 919, 977, 1039, 1097, 1153, 1213, 1259, 1321, 1381, 1439, 1499, 1559, 1621, 1669, 1723, 1783, 1831, 1889, 1951, 2011, 2069, 2131, 2179, 2239, 2297, 2357, 2417, 2477, 2539, 2593, 2647, 2707, 2767] 0 hlo hhi (by decide)

private theorem primes62_2767 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 2767 ≤ m) (hhi : m < 5531) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [2819, 2879, 2939, 3001, 3061, 3121, 3181, 3229, 3271, 3331, 3391, 3449, 3511, 3571, 3631, 3691, 3739, 3797, 3853, 3911, 3967, 4027, 4079, 4139, 4201, 4261, 4297, 4357, 4409, 4463, 4523, 4583, 4643, 4703, 4759, 4817, 4877, 4937, 4999, 5059, 5119, 5179, 5237, 5297, 5351, 5413, 5471, 5531] 2767 hlo hhi (by decide)

private theorem primes62_5531 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 5531 ≤ m) (hhi : m < 8293) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [5591, 5653, 5711, 5749, 5807, 5869, 5927, 5987, 6047, 6101, 6163, 6221, 6277, 6337, 6397, 6451, 6491, 6553, 6607, 6661, 6719, 6781, 6841, 6899, 6961, 7019, 7079, 7129, 7187, 7247, 7309, 7369, 7417, 7477, 7537, 7591, 7649, 7703, 7759, 7817, 7879, 7937, 7993, 8053, 8111, 8171, 8233, 8293] 5531 hlo hhi (by decide)

private theorem primes62_8293 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 8293 ≤ m) (hhi : m < 11003) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [8353, 8389, 8447, 8501, 8563, 8623, 8681, 8741, 8803, 8863, 8923, 8971, 9029, 9091, 9151, 9209, 9257, 9319, 9377, 9439, 9497, 9551, 9613, 9661, 9721, 9781, 9839, 9901, 9949, 10009, 10069, 10111, 10169, 10223, 10273, 10333, 10391, 10453, 10513, 10567, 10627, 10687, 10739, 10799, 10861, 10909, 10957, 11003] 8293 hlo hhi (by decide)

private theorem primes62_11003 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 11003 ≤ m) (hhi : m < 13729) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [11059, 11119, 11177, 11239, 11299, 11353, 11411, 11471, 11527, 11587, 11633, 11689, 11743, 11801, 11863, 11923, 11981, 12043, 12101, 12163, 12211, 12269, 12329, 12391, 12451, 12511, 12569, 12619, 12671, 12721, 12781, 12841, 12899, 12959, 13009, 13063, 13121, 13183, 13241, 13297, 13339, 13399, 13457, 13513, 13567, 13627, 13687, 13729] 11003 hlo hhi (by decide)

private theorem primes62_13729 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 13729 ≤ m) (hhi : m < 16481) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [13789, 13841, 13903, 13963, 14011, 14071, 14107, 14159, 14221, 14281, 14341, 14401, 14461, 14519, 14563, 14621, 14683, 14741, 14797, 14851, 14897, 14957, 15017, 15077, 15139, 15199, 15259, 15319, 15377, 15439, 15497, 15559, 15619, 15679, 15739, 15797, 15859, 15919, 15973, 16033, 16091, 16141, 16193, 16253, 16301, 16363, 16421, 16481] 13729 hlo hhi (by decide)

private theorem primes62_16481 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 16481 ≤ m) (hhi : m < 19141) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [16529, 16573, 16633, 16693, 16747, 16787, 16843, 16903, 16963, 17021, 17077, 17137, 17191, 17239, 17299, 17359, 17419, 17477, 17539, 17599, 17659, 17713, 17761, 17807, 17863, 17923, 17981, 18043, 18097, 18149, 18211, 18269, 18329, 18379, 18439, 18493, 18553, 18593, 18637, 18691, 18749, 18803, 18859, 18919, 18979, 19037, 19087, 19141] 16481 hlo hhi (by decide)

private theorem primes62_19141 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 19141 ≤ m) (hhi : m < 21701) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [19183, 19237, 19289, 19333, 19391, 19447, 19507, 19559, 19609, 19661, 19717, 19777, 19819, 19867, 19927, 19979, 20029, 20089, 20149, 20201, 20261, 20323, 20369, 20431, 20483, 20543, 20599, 20641, 20693, 20753, 20809, 20857, 20903, 20963, 21023, 21067, 21121, 21179, 21227, 21283, 21341, 21401, 21433, 21493, 21529, 21589, 21649, 21701] 19141 hlo hhi (by decide)

private theorem primes62_21701 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 21701 ≤ m) (hhi : m < 24337) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [21757, 21817, 21871, 21929, 21991, 22051, 22111, 22171, 22229, 22291, 22349, 22409, 22469, 22531, 22573, 22621, 22679, 22741, 22787, 22817, 22877, 22937, 22993, 23053, 23099, 23159, 23209, 23269, 23327, 23371, 23431, 23473, 23531, 23593, 23633, 23689, 23747, 23801, 23857, 23917, 23977, 24029, 24091, 24151, 24203, 24251, 24281, 24337] 21701 hlo hhi (by decide)

private theorem primes62_24337 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 24337 ≤ m) (hhi : m < 27043) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [24391, 24443, 24499, 24551, 24611, 24671, 24733, 24793, 24851, 24907, 24967, 25013, 25073, 25127, 25189, 25247, 25309, 25367, 25423, 25471, 25523, 25583, 25643, 25703, 25763, 25819, 25873, 25933, 25981, 26041, 26099, 26161, 26209, 26267, 26321, 26371, 26431, 26489, 26539, 26597, 26647, 26701, 26759, 26821, 26881, 26927, 26987, 27043] 24337 hlo hhi (by decide)

private theorem primes62_27043 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 27043 ≤ m) (hhi : m < 29683) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [27103, 27143, 27197, 27259, 27299, 27361, 27409, 27457, 27509, 27551, 27611, 27673, 27733, 27793, 27851, 27901, 27961, 28019, 28081, 28123, 28183, 28229, 28289, 28351, 28411, 28463, 28517, 28579, 28631, 28687, 28729, 28789, 28843, 28901, 28961, 29023, 29077, 29137, 29191, 29251, 29311, 29363, 29423, 29483, 29537, 29599, 29641, 29683] 27043 hlo hhi (by decide)

private theorem primes62_29683 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hlo : 29683 ≤ m) (hhi : m < 31253) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [29741, 29803, 29863, 29921, 29983, 30029, 30091, 30139, 30197, 30259, 30319, 30367, 30427, 30469, 30529, 30577, 30637, 30697, 30757, 30817, 30871, 30931, 30983, 31039, 31091, 31153, 31193, 31253] 29683 hlo hhi (by decide)

private theorem primes62 {m n k : ℕ} (hw : 62 ≤ k) (hg : n+k ≤ m) (hhi : m < 31232) : lcmInterval m k ≠ lcmInterval n k := by
  by_cases split16481 : m < 16481
  · by_cases split8293 : m < 8293
    · by_cases split2767 : m < 2767
      · exact primes62_0 hw hg (by omega) (by omega)
      · by_cases split5531 : m < 5531
        · exact primes62_2767 hw hg (by omega) (by omega)
        · exact primes62_5531 hw hg (by omega) (by omega)
    · by_cases split11003 : m < 11003
      · exact primes62_8293 hw hg (by omega) (by omega)
      · by_cases split13729 : m < 13729
        · exact primes62_11003 hw hg (by omega) (by omega)
        · exact primes62_13729 hw hg (by omega) (by omega)
  · by_cases split24337 : m < 24337
    · by_cases split19141 : m < 19141
      · exact primes62_16481 hw hg (by omega) (by omega)
      · by_cases split21701 : m < 21701
        · exact primes62_19141 hw hg (by omega) (by omega)
        · exact primes62_21701 hw hg (by omega) (by omega)
    · by_cases split27043 : m < 27043
      · exact primes62_24337 hw hg (by omega) (by omega)
      · by_cases split29683 : m < 29683
        · exact primes62_27043 hw hg (by omega) (by omega)
        · exact primes62_29683 hw hg (by omega) (by omega)

private theorem primes123_0 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 0 ≤ m) (hhi : m < 5653) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [113, 233, 353, 467, 587, 709, 829, 947, 1069, 1187, 1307, 1429, 1549, 1669, 1789, 1907, 2029, 2143, 2251, 2371, 2477, 2593, 2713, 2833, 2953, 3067, 3187, 3307, 3413, 3533, 3643, 3761, 3881, 4003, 4111, 4231, 4349, 4463, 4583, 4703, 4817, 4937, 5059, 5179, 5297, 5419, 5531, 5653] 0 hlo hhi (by decide)

private theorem primes123_5653 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 5653 ≤ m) (hhi : m < 11213) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [5749, 5869, 5987, 6101, 6221, 6343, 6451, 6571, 6691, 6803, 6917, 7039, 7159, 7253, 7369, 7489, 7607, 7727, 7841, 7963, 8081, 8191, 8311, 8431, 8543, 8663, 8783, 8893, 9013, 9133, 9241, 9349, 9467, 9587, 9697, 9817, 9931, 10039, 10159, 10273, 10391, 10513, 10631, 10753, 10867, 10987, 11093, 11213] 5653 hlo hhi (by decide)

private theorem primes123_11213 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 11213 ≤ m) (hhi : m < 16763) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [11329, 11447, 11551, 11657, 11779, 11897, 12011, 12119, 12241, 12347, 12457, 12577, 12697, 12809, 12923, 13043, 13163, 13267, 13381, 13499, 13619, 13729, 13841, 13963, 14083, 14197, 14303, 14423, 14543, 14657, 14779, 14897, 15017, 15139, 15259, 15377, 15497, 15619, 15739, 15859, 15973, 16091, 16193, 16301, 16421, 16529, 16651, 16763] 11213 hlo hhi (by decide)

private theorem primes123_16763 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 16763 ≤ m) (hhi : m < 22291) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [16883, 16993, 17107, 17209, 17327, 17449, 17569, 17683, 17791, 17911, 18013, 18133, 18253, 18371, 18493, 18593, 18713, 18803, 18919, 19037, 19157, 19273, 19391, 19507, 19609, 19727, 19843, 19963, 20071, 20183, 20297, 20411, 20533, 20641, 20759, 20879, 21001, 21121, 21227, 21347, 21467, 21589, 21701, 21821, 21943, 22063, 22171, 22291] 16763 hlo hhi (by decide)

private theorem primes123_22291 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 22291 ≤ m) (hhi : m < 27767) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [22409, 22531, 22651, 22769, 22877, 22993, 23099, 23209, 23327, 23447, 23567, 23689, 23801, 23917, 24029, 24151, 24251, 24373, 24481, 24593, 24709, 24821, 24943, 25057, 25171, 25261, 25373, 25471, 25589, 25703, 25819, 25939, 26053, 26171, 26293, 26407, 26513, 26633, 26737, 26849, 26959, 27077, 27197, 27299, 27409, 27529, 27647, 27767] 22291 hlo hhi (by decide)

private theorem primes123_27767 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 27767 ≤ m) (hhi : m < 33311) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [27883, 28001, 28123, 28229, 28351, 28463, 28579, 28697, 28817, 28933, 29033, 29153, 29269, 29389, 29501, 29611, 29723, 29837, 29959, 30071, 30187, 30307, 30427, 30539, 30661, 30781, 30893, 31013, 31123, 31237, 31357, 31477, 31583, 31699, 31817, 31907, 32029, 32143, 32261, 32381, 32503, 32621, 32719, 32839, 32957, 33073, 33191, 33311] 27767 hlo hhi (by decide)

private theorem primes123_33311 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 33311 ≤ m) (hhi : m < 38767) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [33427, 33547, 33647, 33769, 33889, 33997, 34061, 34183, 34303, 34421, 34543, 34651, 34763, 34883, 34981, 35099, 35221, 35339, 35461, 35573, 35677, 35797, 35911, 36017, 36137, 36251, 36373, 36493, 36607, 36721, 36833, 36947, 37061, 37181, 37277, 37397, 37517, 37633, 37747, 37861, 37967, 38083, 38201, 38321, 38431, 38543, 38653, 38767] 33311 hlo hhi (by decide)

private theorem primes123_38767 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 38767 ≤ m) (hhi : m < 44249) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [38873, 38993, 39113, 39233, 39343, 39461, 39581, 39703, 39821, 39937, 40039, 40153, 40253, 40361, 40483, 40597, 40709, 40829, 40949, 41057, 41179, 41299, 41413, 41521, 41641, 41761, 41879, 41999, 42101, 42223, 42337, 42457, 42577, 42697, 42797, 42901, 43019, 43133, 43237, 43331, 43451, 43573, 43691, 43801, 43913, 44029, 44131, 44249] 38767 hlo hhi (by decide)

private theorem primes123_44249 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 44249 ≤ m) (hhi : m < 49801) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [44371, 44491, 44587, 44701, 44819, 44939, 45061, 45181, 45293, 45413, 45533, 45641, 45763, 45869, 45989, 46103, 46219, 46337, 46457, 46573, 46691, 46811, 46933, 47051, 47161, 47279, 47389, 47507, 47629, 47743, 47857, 47977, 48091, 48197, 48313, 48413, 48533, 48649, 48767, 48889, 49009, 49123, 49223, 49339, 49459, 49559, 49681, 49801] 44249 hlo hhi (by decide)

private theorem primes123_49801 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 49801 ≤ m) (hhi : m < 55339) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [49921, 50033, 50153, 50273, 50387, 50503, 50599, 50707, 50821, 50929, 51047, 51169, 51287, 51407, 51521, 51637, 51749, 51871, 51991, 52103, 52223, 52321, 52433, 52553, 52673, 52783, 52903, 53017, 53129, 53239, 53359, 53479, 53597, 53719, 53831, 53951, 54059, 54181, 54293, 54413, 54521, 54631, 54751, 54869, 54983, 55103, 55219, 55339] 49801 hlo hhi (by decide)

private theorem primes123_55339 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 55339 ≤ m) (hhi : m < 60859) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [55457, 55579, 55697, 55819, 55933, 56053, 56171, 56269, 56383, 56503, 56611, 56731, 56843, 56963, 57077, 57193, 57301, 57413, 57529, 57649, 57751, 57859, 57977, 58099, 58217, 58337, 58453, 58573, 58693, 58789, 58909, 59029, 59149, 59263, 59377, 59497, 59617, 59729, 59833, 59951, 60041, 60161, 60271, 60383, 60497, 60617, 60737, 60859] 55339 hlo hhi (by decide)

private theorem primes123_60859 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 60859 ≤ m) (hhi : m < 66301) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [60961, 61057, 61169, 61291, 61409, 61519, 61637, 61757, 61879, 61991, 62099, 62219, 62327, 62423, 62539, 62659, 62773, 62873, 62989, 63103, 63211, 63331, 63443, 63559, 63671, 63793, 63913, 64033, 64153, 64271, 64381, 64499, 64621, 64717, 64817, 64937, 65053, 65173, 65293, 65413, 65521, 65633, 65731, 65851, 65963, 66083, 66191, 66301] 60859 hlo hhi (by decide)

private theorem primes123_66301 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 66301 ≤ m) (hhi : m < 71789) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [66413, 66533, 66653, 66763, 66883, 67003, 67121, 67231, 67349, 67453, 67567, 67679, 67801, 67901, 68023, 68141, 68261, 68371, 68491, 68611, 68729, 68821, 68927, 69031, 69151, 69263, 69383, 69499, 69593, 69709, 69829, 69941, 70061, 70183, 70297, 70393, 70507, 70627, 70729, 70849, 70969, 71089, 71209, 71329, 71443, 71563, 71671, 71789] 66301 hlo hhi (by decide)

private theorem primes123_71789 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 71789 ≤ m) (hhi : m < 77213) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [71909, 72031, 72139, 72253, 72367, 72481, 72577, 72689, 72797, 72911, 73019, 73141, 73259, 73379, 73483, 73597, 73709, 73823, 73943, 74051, 74167, 74287, 74383, 74489, 74611, 74731, 74843, 74959, 75079, 75193, 75307, 75407, 75527, 75641, 75743, 75853, 75967, 76081, 76163, 76283, 76403, 76519, 76631, 76753, 76873, 76991, 77101, 77213] 71789 hlo hhi (by decide)

private theorem primes123_77213 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 77213 ≤ m) (hhi : m < 82651) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [77323, 77431, 77551, 77659, 77773, 77893, 78007, 78121, 78241, 78347, 78467, 78583, 78697, 78809, 78929, 79043, 79159, 79279, 79399, 79493, 79613, 79699, 79817, 79939, 80051, 80173, 80287, 80407, 80527, 80629, 80749, 80863, 80963, 81083, 81203, 81307, 81421, 81533, 81649, 81769, 81883, 82003, 82073, 82193, 82307, 82421, 82531, 82651] 77213 hlo hhi (by decide)

private theorem primes123_82651 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 82651 ≤ m) (hhi : m < 88129) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [82763, 82883, 83003, 83117, 83233, 83341, 83459, 83579, 83701, 83813, 83933, 84053, 84163, 84263, 84377, 84499, 84589, 84701, 84811, 84919, 85037, 85159, 85259, 85381, 85487, 85607, 85717, 85837, 85933, 86029, 86143, 86263, 86381, 86501, 86599, 86719, 86837, 86959, 87071, 87187, 87299, 87421, 87541, 87649, 87767, 87887, 88007, 88129] 82651 hlo hhi (by decide)

private theorem primes123_88129 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 88129 ≤ m) (hhi : m < 93529) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [88241, 88339, 88427, 88547, 88667, 88789, 88903, 89021, 89137, 89237, 89329, 89449, 89567, 89689, 89809, 89923, 90031, 90149, 90271, 90379, 90499, 90619, 90731, 90847, 90947, 91033, 91153, 91253, 91373, 91493, 91591, 91711, 91823, 91943, 92051, 92173, 92269, 92387, 92507, 92627, 92737, 92857, 92959, 93077, 93199, 93319, 93427, 93529] 88129 hlo hhi (by decide)

private theorem primes123_93529 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 93529 ≤ m) (hhi : m < 98963) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [93637, 93739, 93851, 93971, 94079, 94201, 94321, 94441, 94561, 94651, 94771, 94889, 95009, 95131, 95239, 95339, 95461, 95581, 95701, 95819, 95929, 96043, 96157, 96269, 96377, 96497, 96601, 96703, 96823, 96931, 97039, 97159, 97259, 97381, 97501, 97613, 97729, 97849, 97967, 98081, 98179, 98299, 98419, 98533, 98641, 98737, 98849, 98963] 93529 hlo hhi (by decide)

private theorem primes123_98963 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 98963 ≤ m) (hhi : m < 104459) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [99083, 99191, 99289, 99409, 99529, 99643, 99761, 99881, 100003, 100109, 100213, 100333, 100447, 100559, 100673, 100787, 100907, 101027, 101149, 101267, 101383, 101503, 101611, 101723, 101839, 101957, 102079, 102199, 102317, 102437, 102559, 102679, 102797, 102913, 103007, 103123, 103237, 103357, 103471, 103591, 103703, 103813, 103919, 104033, 104149, 104243, 104347, 104459] 98963 hlo hhi (by decide)

private theorem primes123_104459 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 104459 ≤ m) (hhi : m < 109873) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [104579, 104701, 104803, 104917, 105037, 105143, 105263, 105379, 105499, 105619, 105733, 105829, 105943, 106033, 106129, 106243, 106363, 106453, 106543, 106663, 106783, 106903, 107021, 107137, 107251, 107357, 107473, 107581, 107699, 107791, 107903, 108023, 108139, 108247, 108359, 108463, 108571, 108677, 108799, 108917, 109037, 109159, 109279, 109397, 109519, 109639, 109751, 109873] 104459 hlo hhi (by decide)

private theorem primes123_109873 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 109873 ≤ m) (hhi : m < 115249) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [109987, 110083, 110183, 110291, 110359, 110479, 110597, 110711, 110821, 110939, 111053, 111149, 111271, 111373, 111493, 111611, 111733, 111847, 111959, 112069, 112181, 112303, 112403, 112507, 112621, 112741, 112859, 112979, 113093, 113213, 113329, 113437, 113557, 113657, 113779, 113899, 114013, 114113, 114229, 114343, 114451, 114571, 114691, 114809, 114913, 115021, 115133, 115249] 109873 hlo hhi (by decide)

private theorem primes123_115249 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 115249 ≤ m) (hhi : m < 120671) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [115363, 115471, 115589, 115693, 115811, 115933, 116047, 116167, 116279, 116387, 116507, 116593, 116707, 116827, 116933, 117053, 117167, 117281, 117389, 117511, 117619, 117731, 117851, 117973, 118093, 118213, 118297, 118411, 118529, 118633, 118751, 118873, 118973, 119089, 119191, 119311, 119429, 119551, 119671, 119783, 119891, 120011, 120121, 120233, 120349, 120431, 120551, 120671] 115249 hlo hhi (by decide)

private theorem primes123_120671 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 120671 ≤ m) (hhi : m < 126199) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [120779, 120899, 121021, 121139, 121259, 121379, 121501, 121621, 121727, 121843, 121963, 122081, 122203, 122323, 122443, 122561, 122663, 122777, 122891, 123007, 123127, 123239, 123341, 123457, 123553, 123667, 123787, 123887, 124001, 124123, 124231, 124351, 124471, 124577, 124699, 124819, 124919, 125029, 125149, 125269, 125387, 125509, 125627, 125743, 125863, 125963, 126079, 126199] 120671 hlo hhi (by decide)

private theorem primes123_126199 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 126199 ≤ m) (hhi : m < 131617) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [126317, 126433, 126551, 126653, 126761, 126859, 126967, 127081, 127189, 127301, 127423, 127541, 127663, 127781, 127877, 127997, 128119, 128239, 128351, 128473, 128591, 128693, 128813, 128923, 129037, 129127, 129229, 129347, 129469, 129589, 129707, 129803, 129919, 130027, 130147, 130267, 130379, 130489, 130589, 130699, 130817, 130927, 131041, 131149, 131267, 131381, 131501, 131617] 126199 hlo hhi (by decide)

private theorem primes123_131617 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 131617 ≤ m) (hhi : m < 136999) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [131731, 131849, 131969, 132071, 132173, 132287, 132409, 132529, 132647, 132763, 132863, 132971, 133087, 133201, 133321, 133439, 133559, 133673, 133781, 133877, 133999, 134093, 134213, 134333, 134443, 134513, 134609, 134731, 134851, 134951, 135059, 135181, 135301, 135409, 135511, 135623, 135743, 135859, 135979, 136099, 136217, 136337, 136453, 136573, 136693, 136813, 136897, 136999] 131617 hlo hhi (by decide)

private theorem primes123_136999 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 136999 ≤ m) (hhi : m < 142501) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [137119, 137239, 137359, 137477, 137597, 137713, 137831, 137947, 138059, 138181, 138289, 138407, 138517, 138637, 138739, 138841, 138959, 139079, 139201, 139313, 139429, 139547, 139663, 139759, 139871, 139991, 140111, 140227, 140339, 140453, 140557, 140677, 140797, 140909, 141023, 141131, 141241, 141359, 141481, 141601, 141719, 141833, 141941, 142061, 142183, 142297, 142403, 142501] 136999 hlo hhi (by decide)

private theorem primes123_142501 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 142501 ≤ m) (hhi : m < 147919) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [142619, 142733, 142841, 142963, 143063, 143177, 143291, 143413, 143527, 143629, 143743, 143833, 143953, 144073, 144173, 144289, 144409, 144511, 144629, 144751, 144847, 144967, 145069, 145177, 145289, 145399, 145517, 145637, 145759, 145879, 145991, 146099, 146221, 146323, 146437, 146543, 146647, 146767, 146857, 146977, 147097, 147211, 147331, 147451, 147571, 147689, 147811, 147919] 142501 hlo hhi (by decide)

private theorem primes123_147919 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 147919 ≤ m) (hhi : m < 153313) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [148021, 148139, 148249, 148367, 148483, 148579, 148693, 148793, 148913, 149033, 149153, 149269, 149381, 149503, 149623, 149731, 149839, 149953, 150067, 150169, 150287, 150407, 150523, 150617, 150721, 150833, 150929, 151051, 151171, 151289, 151397, 151517, 151637, 151733, 151849, 151969, 152083, 152203, 152311, 152429, 152539, 152657, 152777, 152899, 153001, 153113, 153191, 153313] 147919 hlo hhi (by decide)

private theorem primes123_153313 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 153313 ≤ m) (hhi : m < 158777) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [153427, 153533, 153649, 153763, 153877, 153997, 154111, 154229, 154351, 154459, 154579, 154699, 154807, 154927, 155047, 155167, 155269, 155387, 155509, 155627, 155747, 155863, 155921, 156041, 156157, 156269, 156371, 156493, 156601, 156719, 156841, 156943, 157061, 157181, 157303, 157411, 157523, 157639, 157747, 157867, 157951, 158071, 158189, 158303, 158419, 158537, 158657, 158777] 153313 hlo hhi (by decide)

private theorem primes123_158777 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 158777 ≤ m) (hhi : m < 164149) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [158881, 158993, 159113, 159233, 159349, 159469, 159589, 159707, 159811, 159931, 160049, 160169, 160253, 160373, 160483, 160603, 160723, 160841, 160933, 161053, 161167, 161281, 161387, 161507, 161627, 161743, 161839, 161957, 162079, 162143, 162263, 162359, 162473, 162593, 162713, 162829, 162947, 163063, 163181, 163259, 163367, 163487, 163601, 163697, 163819, 163927, 164039, 164149] 158777 hlo hhi (by decide)

private theorem primes123_164149 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 164149 ≤ m) (hhi : m < 169607) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [164267, 164387, 164503, 164623, 164743, 164839, 164953, 165059, 165181, 165293, 165397, 165511, 165617, 165721, 165833, 165947, 166063, 166183, 166303, 166417, 166487, 166609, 166723, 166843, 166949, 167071, 167191, 167311, 167429, 167543, 167663, 167779, 167899, 168013, 168127, 168247, 168353, 168463, 168559, 168677, 168781, 168901, 169019, 169129, 169249, 169369, 169489, 169607] 164149 hlo hhi (by decide)

private theorem primes123_169607 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 169607 ≤ m) (hhi : m < 175061) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [169709, 169831, 169951, 170063, 170179, 170299, 170413, 170509, 170627, 170749, 170857, 170971, 171091, 171203, 171317, 171439, 171559, 171679, 171799, 171917, 172031, 172153, 172259, 172373, 172489, 172607, 172721, 172829, 172933, 173053, 173149, 173267, 173359, 173473, 173573, 173687, 173807, 173923, 174019, 174137, 174259, 174367, 174487, 174599, 174721, 174829, 174943, 175061] 169607 hlo hhi (by decide)

private theorem primes123_175061 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 175061 ≤ m) (hhi : m < 180511) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [175141, 175261, 175361, 175481, 175601, 175723, 175843, 175963, 176081, 176201, 176321, 176431, 176551, 176651, 176753, 176857, 176977, 177091, 177211, 177323, 177433, 177553, 177647, 177763, 177883, 178001, 178117, 178231, 178351, 178469, 178571, 178693, 178813, 178933, 179051, 179173, 179287, 179407, 179527, 179633, 179749, 179849, 179969, 180077, 180181, 180289, 180391, 180511] 175061 hlo hhi (by decide)

private theorem primes123_180511 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 180511 ≤ m) (hhi : m < 185873) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [180629, 180751, 180871, 180959, 181081, 181201, 181303, 181421, 181537, 181639, 181759, 181873, 181981, 182101, 182209, 182309, 182431, 182549, 182659, 182779, 182899, 182999, 183119, 183203, 183319, 183439, 183527, 183637, 183713, 183829, 183949, 184057, 184157, 184279, 184369, 184489, 184609, 184727, 184843, 184957, 185077, 185189, 185309, 185429, 185551, 185651, 185767, 185873] 180511 hlo hhi (by decide)

private theorem primes123_185873 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 185873 ≤ m) (hhi : m < 191353) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [185993, 186113, 186229, 186343, 186451, 186569, 186689, 186799, 186917, 187027, 187141, 187237, 187349, 187471, 187573, 187687, 187793, 187909, 188029, 188147, 188261, 188369, 188491, 188609, 188729, 188843, 188957, 189067, 189187, 189307, 189421, 189529, 189643, 189757, 189877, 189997, 190097, 190207, 190321, 190409, 190529, 190649, 190769, 190891, 190997, 191119, 191237, 191353] 185873 hlo hhi (by decide)

private theorem primes123_191353 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 191353 ≤ m) (hhi : m < 196837) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [191473, 191579, 191699, 191803, 191911, 192029, 192149, 192271, 192391, 192499, 192617, 192737, 192859, 192979, 193093, 193201, 193301, 193423, 193541, 193663, 193771, 193891, 194003, 194119, 194239, 194353, 194471, 194591, 194713, 194827, 194933, 195053, 195163, 195281, 195401, 195511, 195599, 195709, 195817, 195931, 196051, 196171, 196291, 196387, 196501, 196613, 196727, 196837] 191353 hlo hhi (by decide)

private theorem primes123_196837 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 196837 ≤ m) (hhi : m < 202187) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [196927, 197033, 197147, 197269, 197389, 197507, 197621, 197741, 197837, 197959, 198073, 198193, 198313, 198427, 198533, 198647, 198769, 198859, 198977, 199081, 199193, 199313, 199429, 199523, 199637, 199753, 199873, 199967, 200087, 200201, 200323, 200443, 200513, 200609, 200731, 200843, 200929, 201049, 201167, 201287, 201403, 201517, 201629, 201743, 201847, 201961, 202067, 202187] 196837 hlo hhi (by decide)

private theorem primes123_202187 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 202187 ≤ m) (hhi : m < 207643) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [202309, 202409, 202529, 202639, 202757, 202879, 202999, 203117, 203233, 203353, 203461, 203579, 203669, 203789, 203911, 204023, 204143, 204251, 204371, 204487, 204601, 204719, 204821, 204931, 205043, 205157, 205267, 205357, 205477, 205589, 205703, 205823, 205937, 206051, 206153, 206273, 206383, 206501, 206623, 206699, 206821, 206939, 207061, 207169, 207287, 207409, 207523, 207643] 202187 hlo hhi (by decide)

private theorem primes123_207643 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 207643 ≤ m) (hhi : m < 213149) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [207763, 207877, 207997, 208111, 208231, 208337, 208459, 208577, 208699, 208807, 208927, 209039, 209159, 209269, 209381, 209497, 209597, 209719, 209837, 209959, 210071, 210193, 210299, 210421, 210533, 210643, 210761, 210869, 210967, 211073, 211193, 211313, 211433, 211543, 211663, 211781, 211891, 211997, 212117, 212239, 212353, 212467, 212587, 212701, 212801, 212923, 213043, 213149] 207643 hlo hhi (by decide)

private theorem primes123_213149 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 213149 ≤ m) (hhi : m < 218599) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [213263, 213383, 213491, 213613, 213727, 213847, 213953, 214069, 214189, 214309, 214399, 214519, 214639, 214759, 214867, 214987, 215087, 215197, 215317, 215417, 215531, 215653, 215771, 215893, 215983, 216103, 216217, 216329, 216451, 216571, 216679, 216791, 216911, 217033, 217121, 217241, 217363, 217463, 217579, 217697, 217793, 217909, 218021, 218143, 218249, 218371, 218479, 218599] 213149 hlo hhi (by decide)

private theorem primes123_218599 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 218599 ≤ m) (hhi : m < 223939) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [218719, 218839, 218947, 219059, 219169, 219281, 219389, 219503, 219619, 219731, 219851, 219971, 220063, 220177, 220291, 220411, 220529, 220613, 220721, 220841, 220939, 221059, 221173, 221281, 221401, 221509, 221623, 221737, 221849, 221957, 222073, 222193, 222311, 222419, 222533, 222647, 222731, 222841, 222953, 223063, 223151, 223273, 223381, 223493, 223589, 223711, 223831, 223939] 218599 hlo hhi (by decide)

private theorem primes123_223939 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 223939 ≤ m) (hhi : m < 229321) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [224057, 224177, 224299, 224401, 224513, 224633, 224743, 224863, 224977, 225089, 225167, 225289, 225383, 225503, 225619, 225733, 225839, 225961, 226063, 226183, 226283, 226397, 226511, 226631, 226753, 226871, 226991, 227113, 227233, 227303, 227419, 227537, 227653, 227743, 227849, 227951, 228061, 228181, 228301, 228421, 228539, 228647, 228757, 228869, 228989, 229093, 229213, 229321] 223939 hlo hhi (by decide)

private theorem primes123_229321 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 229321 ≤ m) (hhi : m < 234659) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [229433, 229553, 229639, 229759, 229849, 229963, 230081, 230203, 230311, 230431, 230551, 230663, 230779, 230891, 231001, 231109, 231223, 231331, 231443, 231563, 231677, 231799, 231919, 232013, 232129, 232217, 232333, 232451, 232571, 232681, 232801, 232919, 233021, 233143, 233251, 233371, 233489, 233609, 233713, 233777, 233881, 233993, 234103, 234217, 234331, 234431, 234547, 234659] 229321 hlo hhi (by decide)

private theorem primes123_234659 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 234659 ≤ m) (hhi : m < 240089) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [234781, 234893, 235013, 235117, 235231, 235349, 235447, 235559, 235679, 235793, 235901, 236021, 236143, 236261, 236381, 236503, 236609, 236729, 236813, 236917, 237019, 237137, 237257, 237379, 237487, 237607, 237707, 237821, 237929, 238039, 238159, 238267, 238373, 238481, 238591, 238709, 238829, 238949, 239069, 239179, 239297, 239417, 239539, 239641, 239753, 239873, 239977, 240089] 234659 hlo hhi (by decide)

private theorem primes123_240089 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 240089 ≤ m) (hhi : m < 245533) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [240209, 240319, 240437, 240551, 240659, 240769, 240883, 240997, 241117, 241229, 241343, 241463, 241567, 241687, 241807, 241921, 242009, 242129, 242243, 242357, 242479, 242591, 242713, 242819, 242927, 243031, 243149, 243263, 243367, 243487, 243589, 243709, 243829, 243931, 244043, 244159, 244261, 244381, 244493, 244603, 244721, 244843, 244957, 245071, 245183, 245299, 245419, 245533] 240089 hlo hhi (by decide)

private theorem primes123_245533 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 245533 ≤ m) (hhi : m < 250871) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [245653, 245771, 245881, 245989, 246097, 246217, 246329, 246439, 246557, 246661, 246781, 246899, 247007, 247099, 247201, 247309, 247421, 247531, 247651, 247771, 247889, 247999, 248119, 248231, 248351, 248473, 248593, 248707, 248827, 248909, 249017, 249133, 249253, 249367, 249463, 249583, 249703, 249811, 249923, 250043, 250153, 250267, 250361, 250451, 250543, 250643, 250753, 250871] 245533 hlo hhi (by decide)

private theorem primes123_250871 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 250871 ≤ m) (hhi : m < 256313) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [250993, 251099, 251221, 251323, 251443, 251561, 251677, 251791, 251903, 252017, 252139, 252253, 252359, 252481, 252589, 252709, 252829, 252949, 253063, 253159, 253273, 253387, 253507, 253613, 253733, 253853, 253969, 254083, 254197, 254299, 254413, 254519, 254627, 254747, 254869, 254987, 255107, 255217, 255329, 255443, 255551, 255667, 255767, 255887, 255989, 256093, 256211, 256313] 250871 hlo hhi (by decide)

private theorem primes123_256313 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 256313 ≤ m) (hhi : m < 261707) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [256423, 256541, 256661, 256771, 256889, 257003, 257123, 257239, 257353, 257473, 257591, 257713, 257797, 257903, 258023, 258143, 258253, 258373, 258491, 258613, 258733, 258847, 258967, 259033, 259151, 259271, 259387, 259507, 259627, 259733, 259841, 259949, 260047, 260137, 260231, 260339, 260461, 260581, 260677, 260791, 260893, 261013, 261127, 261241, 261353, 261467, 261587, 261707] 256313 hlo hhi (by decide)

private theorem primes123_261707 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hlo : 261707 ≤ m) (hhi : m < 262147) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [261823, 261917, 262027, 262147] 261707 hlo hhi (by decide)

private theorem primes123 {m n k : ℕ} (hw : 123 ≤ k) (hg : n+k ≤ m) (hhi : m < 262144) : lcmInterval m k ≠ lcmInterval n k := by
  by_cases split131617 : m < 131617
  · by_cases split66301 : m < 66301
    · by_cases split33311 : m < 33311
      · by_cases split16763 : m < 16763
        · by_cases split5653 : m < 5653
          · exact primes123_0 hw hg (by omega) (by omega)
          · by_cases split11213 : m < 11213
            · exact primes123_5653 hw hg (by omega) (by omega)
            · exact primes123_11213 hw hg (by omega) (by omega)
        · by_cases split22291 : m < 22291
          · exact primes123_16763 hw hg (by omega) (by omega)
          · by_cases split27767 : m < 27767
            · exact primes123_22291 hw hg (by omega) (by omega)
            · exact primes123_27767 hw hg (by omega) (by omega)
      · by_cases split49801 : m < 49801
        · by_cases split38767 : m < 38767
          · exact primes123_33311 hw hg (by omega) (by omega)
          · by_cases split44249 : m < 44249
            · exact primes123_38767 hw hg (by omega) (by omega)
            · exact primes123_44249 hw hg (by omega) (by omega)
        · by_cases split55339 : m < 55339
          · exact primes123_49801 hw hg (by omega) (by omega)
          · by_cases split60859 : m < 60859
            · exact primes123_55339 hw hg (by omega) (by omega)
            · exact primes123_60859 hw hg (by omega) (by omega)
    · by_cases split98963 : m < 98963
      · by_cases split82651 : m < 82651
        · by_cases split71789 : m < 71789
          · exact primes123_66301 hw hg (by omega) (by omega)
          · by_cases split77213 : m < 77213
            · exact primes123_71789 hw hg (by omega) (by omega)
            · exact primes123_77213 hw hg (by omega) (by omega)
        · by_cases split88129 : m < 88129
          · exact primes123_82651 hw hg (by omega) (by omega)
          · by_cases split93529 : m < 93529
            · exact primes123_88129 hw hg (by omega) (by omega)
            · exact primes123_93529 hw hg (by omega) (by omega)
      · by_cases split115249 : m < 115249
        · by_cases split104459 : m < 104459
          · exact primes123_98963 hw hg (by omega) (by omega)
          · by_cases split109873 : m < 109873
            · exact primes123_104459 hw hg (by omega) (by omega)
            · exact primes123_109873 hw hg (by omega) (by omega)
        · by_cases split120671 : m < 120671
          · exact primes123_115249 hw hg (by omega) (by omega)
          · by_cases split126199 : m < 126199
            · exact primes123_120671 hw hg (by omega) (by omega)
            · exact primes123_126199 hw hg (by omega) (by omega)
  · by_cases split196837 : m < 196837
    · by_cases split164149 : m < 164149
      · by_cases split147919 : m < 147919
        · by_cases split136999 : m < 136999
          · exact primes123_131617 hw hg (by omega) (by omega)
          · by_cases split142501 : m < 142501
            · exact primes123_136999 hw hg (by omega) (by omega)
            · exact primes123_142501 hw hg (by omega) (by omega)
        · by_cases split153313 : m < 153313
          · exact primes123_147919 hw hg (by omega) (by omega)
          · by_cases split158777 : m < 158777
            · exact primes123_153313 hw hg (by omega) (by omega)
            · exact primes123_158777 hw hg (by omega) (by omega)
      · by_cases split180511 : m < 180511
        · by_cases split169607 : m < 169607
          · exact primes123_164149 hw hg (by omega) (by omega)
          · by_cases split175061 : m < 175061
            · exact primes123_169607 hw hg (by omega) (by omega)
            · exact primes123_175061 hw hg (by omega) (by omega)
        · by_cases split185873 : m < 185873
          · exact primes123_180511 hw hg (by omega) (by omega)
          · by_cases split191353 : m < 191353
            · exact primes123_185873 hw hg (by omega) (by omega)
            · exact primes123_191353 hw hg (by omega) (by omega)
    · by_cases split229321 : m < 229321
      · by_cases split213149 : m < 213149
        · by_cases split202187 : m < 202187
          · exact primes123_196837 hw hg (by omega) (by omega)
          · by_cases split207643 : m < 207643
            · exact primes123_202187 hw hg (by omega) (by omega)
            · exact primes123_207643 hw hg (by omega) (by omega)
        · by_cases split218599 : m < 218599
          · exact primes123_213149 hw hg (by omega) (by omega)
          · by_cases split223939 : m < 223939
            · exact primes123_218599 hw hg (by omega) (by omega)
            · exact primes123_223939 hw hg (by omega) (by omega)
      · by_cases split245533 : m < 245533
        · by_cases split234659 : m < 234659
          · exact primes123_229321 hw hg (by omega) (by omega)
          · by_cases split240089 : m < 240089
            · exact primes123_234659 hw hg (by omega) (by omega)
            · exact primes123_240089 hw hg (by omega) (by omega)
        · by_cases split256313 : m < 256313
          · by_cases split250871 : m < 250871
            · exact primes123_245533 hw hg (by omega) (by omega)
            · exact primes123_250871 hw hg (by omega) (by omega)
          · by_cases split261707 : m < 261707
            · exact primes123_256313 hw hg (by omega) (by omega)
            · exact primes123_261707 hw hg (by omega) (by omega)

private theorem remainingCore_0 {m n k : ℕ} (hw : 1025 ≤ k) (hg : n+k ≤ m) (hlo : 0 ≤ m) (hhi : m < 48809) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [1021, 2039, 3061, 4079, 5101, 6121, 7129, 8147, 9161, 10181, 11197, 12211, 13229, 14251, 15271, 16273, 17293, 18313, 19333, 20357, 21379, 22397, 23417, 24439, 25463, 26479, 27487, 28499, 29501, 30517, 31541, 32563, 33587, 34607, 35617, 36637, 37657, 38677, 39679, 40699, 41719, 42743, 43759, 44777, 45779, 46771, 47791, 48809] 0 hlo hhi (by decide)

private theorem remainingCore_48809 {m n k : ℕ} (hw : 1025 ≤ k) (hg : n+k ≤ m) (hlo : 48809 ≤ m) (hhi : m < 97613) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [49831, 50849, 51871, 52889, 53899, 54919, 55933, 56957, 57977, 58997, 60017, 61031, 62053, 63073, 64091, 65111, 66109, 67129, 68147, 69163, 70183, 71191, 72211, 73189, 74209, 75227, 76249, 77269, 78283, 79301, 80317, 81331, 82351, 83357, 84377, 85381, 86399, 87421, 88427, 89449, 90473, 91493, 92507, 93529, 94547, 95569, 96589, 97613] 48809 hlo hhi (by decide)

private theorem remainingCore_97613 {m n k : ℕ} (hw : 1025 ≤ k) (hg : n+k ≤ m) (hlo : 97613 ≤ m) (hhi : m < 146309) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [98627, 99643, 100649, 101663, 102679, 103703, 104723, 105733, 106753, 107777, 108799, 109819, 110821, 111833, 112843, 113843, 114859, 115883, 116903, 117917, 118931, 119953, 120977, 121997, 123017, 124021, 125029, 126047, 127051, 128053, 129061, 130079, 131101, 132113, 133121, 134129, 135151, 136163, 137183, 138197, 139201, 140221, 141241, 142237, 143261, 144271, 145289, 146309] 97613 hlo hhi (by decide)

private theorem remainingCore_146309 {m n k : ℕ} (hw : 1025 ≤ k) (hg : n+k ≤ m) (hlo : 146309 ≤ m) (hhi : m < 195089) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [147331, 148339, 149351, 150373, 151397, 152419, 153443, 154459, 155473, 156493, 157513, 158537, 159553, 160553, 161573, 162593, 163613, 164627, 165617, 166631, 167641, 168643, 169667, 170689, 171713, 172721, 173743, 174767, 175783, 176807, 177823, 178831, 179849, 180871, 181891, 182899, 183919, 184913, 185923, 186947, 187963, 188983, 189997, 191021, 192043, 193057, 194071, 195089] 146309 hlo hhi (by decide)

private theorem remainingCore_195089 {m n k : ℕ} (hw : 1025 ≤ k) (hg : n+k ≤ m) (hlo : 195089 ≤ m) (hhi : m < 243839) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [196111, 197123, 198139, 199153, 200177, 201193, 202201, 203221, 204233, 205253, 206273, 207293, 208309, 209333, 210347, 211369, 212383, 213407, 214399, 215417, 216431, 217439, 218461, 219467, 220471, 221489, 222511, 223529, 224527, 225529, 226553, 227569, 228593, 229613, 230611, 231631, 232643, 233663, 234683, 235699, 236723, 237737, 238759, 239783, 240797, 241817, 242819, 243839] 195089 hlo hhi (by decide)

private theorem remainingCore_243839 {m n k : ℕ} (hw : 1025 ≤ k) (hg : n+k ≤ m) (hlo : 243839 ≤ m) (hhi : m < 292631) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [244861, 245881, 246899, 247913, 248909, 249923, 250919, 251941, 252949, 253969, 254993, 255989, 257003, 258023, 259033, 260047, 261071, 262079, 263101, 264113, 265129, 266153, 267167, 268189, 269209, 270229, 271253, 272269, 273289, 274301, 275323, 276347, 277363, 278387, 279407, 280411, 281431, 282439, 283463, 284483, 285497, 286519, 287537, 288559, 289577, 290597, 291619, 292631] 243839 hlo hhi (by decide)

private theorem remainingCore_292631 {m n k : ℕ} (hw : 1025 ≤ k) (hg : n+k ≤ m) (hlo : 292631 ≤ m) (hhi : m < 341339) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [293651, 294673, 295693, 296713, 297727, 298733, 299749, 300761, 301759, 302779, 303803, 304813, 305821, 306829, 307843, 308857, 309877, 310901, 311897, 312899, 313921, 314933, 315949, 316961, 317983, 319001, 320011, 321031, 322051, 323053, 324073, 325093, 326113, 327133, 328129, 329143, 330167, 331183, 332207, 333227, 334247, 335261, 336263, 337283, 338297, 339307, 340321, 341339] 292631 hlo hhi (by decide)

private theorem remainingCore_341339 {m n k : ℕ} (hw : 1025 ≤ k) (hg : n+k ≤ m) (hlo : 341339 ≤ m) (hhi : m < 389957) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [342359, 343381, 344371, 345379, 346399, 347411, 348433, 349423, 350447, 351469, 352493, 353501, 354479, 355501, 356509, 357517, 358541, 359563, 360551, 361561, 362581, 363589, 364607, 365627, 366631, 367651, 368653, 369673, 370693, 371699, 372719, 373721, 374741, 375761, 376769, 377789, 378809, 379817, 380839, 381859, 382883, 383891, 384913, 385927, 386927, 387917, 388937, 389957] 341339 hlo hhi (by decide)

private theorem remainingCore_389957 {m n k : ℕ} (hw : 1025 ≤ k) (hg : n+k ≤ m) (hlo : 389957 ≤ m) (hhi : m < 397073) : lcmInterval m k ≠ lcmInterval n k := by
  exact primeChain_sound hw hg [390967, 391987, 393007, 394019, 395039, 396061, 397073] 389957 hlo hhi (by decide)

private theorem remainingCore {m n k : ℕ} (hw : 1025 ≤ k) (hg : n+k ≤ m) (hhi : m < 396738) : lcmInterval m k ≠ lcmInterval n k := by
  by_cases split195089 : m < 195089
  · by_cases split97613 : m < 97613
    · by_cases split48809 : m < 48809
      · exact remainingCore_0 hw hg (by omega) (by omega)
      · exact remainingCore_48809 hw hg (by omega) (by omega)
    · by_cases split146309 : m < 146309
      · exact remainingCore_97613 hw hg (by omega) (by omega)
      · exact remainingCore_146309 hw hg (by omega) (by omega)
  · by_cases split292631 : m < 292631
    · by_cases split243839 : m < 243839
      · exact remainingCore_195089 hw hg (by omega) (by omega)
      · exact remainingCore_243839 hw hg (by omega) (by omega)
    · by_cases split341339 : m < 341339
      · exact remainingCore_292631 hw hg (by omega) (by omega)
      · by_cases split389957 : m < 389957
        · exact remainingCore_341339 hw hg (by omega) (by omega)
        · exact remainingCore_389957 hw hg (by omega) (by omega)

private def enough (k H : ℕ) : Prop :=
  fastLcm 0 k * 10^k ≤ k * 29^k ∧ 116*k ≤ H ∧
  2^((k-2)/2) * ((k-2)/2).factorial * fastLcm 0 (3*(k-1)) < (H+1)^((k-2)/2+1)

private instance (k H : ℕ) : Decidable (enough k H) := by unfold enough; infer_instance

private theorem num2 : enough 2 232 := by decide

private theorem num3 : enough 3 348 := by decide

private theorem num4 : enough 4 464 := by decide

private theorem num5 : enough 5 580 := by decide

private theorem num6 : enough 6 696 := by decide

private theorem num7 : enough 7 812 := by decide

private theorem num8 : enough 8 928 := by decide

private theorem num9 : enough 9 1044 := by decide

private theorem num10 : enough 10 1160 := by decide

private theorem num11 : enough 11 1276 := by decide

private theorem num12 : enough 12 1392 := by decide

private theorem num13 : enough 13 1508 := by decide

private theorem num14 : enough 14 1624 := by decide

private theorem num15 : enough 15 1740 := by decide

private theorem num16 : enough 16 1856 := by decide

private theorem num17 : enough 17 2027 := by decide

private theorem num18 : enough 18 2088 := by decide

private theorem num19 : enough 19 2284 := by decide

private theorem num20 : enough 20 2320 := by decide

private theorem num21 : enough 21 2436 := by decide

private theorem num22 : enough 22 2552 := by decide

private theorem num23 : enough 23 2668 := by decide

private theorem num24 : enough 24 2784 := by decide

private theorem num25 : enough 25 2963 := by decide

private theorem num26 : enough 26 3016 := by decide

private theorem num27 : enough 27 3132 := by decide

private theorem num28 : enough 28 3248 := by decide

private theorem num29 : enough 29 4124 := by decide

private theorem num30 : enough 30 3480 := by decide

private theorem num31 : enough 31 3988 := by decide

private theorem num32 : enough 32 3712 := by decide

private theorem num33 : enough 33 3828 := by decide

private theorem numBand34 : ∀ i : Fin 12, enough (34+i.val) (256*(34+i.val)) := by decide

private theorem numBand46 : ∀ i : Fin 12, enough (46+i.val) (256*(46+i.val)) := by decide

private theorem numBand58 : ∀ i : Fin 12, enough (58+i.val) (256*(58+i.val)) := by decide

private theorem numBand70 : ∀ i : Fin 12, enough (70+i.val) (256*(70+i.val)) := by decide

private theorem numBand82 : ∀ i : Fin 12, enough (82+i.val) (256*(82+i.val)) := by decide

private theorem numBand94 : ∀ i : Fin 12, enough (94+i.val) (256*(94+i.val)) := by decide

private theorem numBand106 : ∀ i : Fin 12, enough (106+i.val) (256*(106+i.val)) := by decide

private theorem numBand118 : ∀ i : Fin 12, enough (118+i.val) (256*(118+i.val)) := by decide

private theorem numBand130 : ∀ i : Fin 12, enough (130+i.val) (256*(130+i.val)) := by decide

private theorem numBand142 : ∀ i : Fin 12, enough (142+i.val) (256*(142+i.val)) := by decide

private theorem numBand154 : ∀ i : Fin 12, enough (154+i.val) (256*(154+i.val)) := by decide

private theorem numBand166 : ∀ i : Fin 12, enough (166+i.val) (256*(166+i.val)) := by decide

private theorem numBand178 : ∀ i : Fin 12, enough (178+i.val) (256*(178+i.val)) := by decide

private theorem numBand190 : ∀ i : Fin 12, enough (190+i.val) (256*(190+i.val)) := by decide

private theorem numBand202 : ∀ i : Fin 12, enough (202+i.val) (256*(202+i.val)) := by decide

private theorem numBand214 : ∀ i : Fin 12, enough (214+i.val) (256*(214+i.val)) := by decide

private theorem numBand226 : ∀ i : Fin 12, enough (226+i.val) (256*(226+i.val)) := by decide

private theorem numBand238 : ∀ i : Fin 12, enough (238+i.val) (256*(238+i.val)) := by decide

private theorem numBand250 : ∀ i : Fin 12, enough (250+i.val) (256*(250+i.val)) := by decide

private theorem numBand262 : ∀ i : Fin 12, enough (262+i.val) (256*(262+i.val)) := by decide

private theorem numBand274 : ∀ i : Fin 12, enough (274+i.val) (256*(274+i.val)) := by decide

private theorem numBand286 : ∀ i : Fin 12, enough (286+i.val) (256*(286+i.val)) := by decide

private theorem numBand298 : ∀ i : Fin 12, enough (298+i.val) (256*(298+i.val)) := by decide

private theorem numBand310 : ∀ i : Fin 12, enough (310+i.val) (256*(310+i.val)) := by decide

private theorem numBand322 : ∀ i : Fin 12, enough (322+i.val) (256*(322+i.val)) := by decide

private theorem numBand334 : ∀ i : Fin 12, enough (334+i.val) (256*(334+i.val)) := by decide

private theorem numBand346 : ∀ i : Fin 12, enough (346+i.val) (256*(346+i.val)) := by decide

private theorem numBand358 : ∀ i : Fin 12, enough (358+i.val) (256*(358+i.val)) := by decide

private theorem numBand370 : ∀ i : Fin 12, enough (370+i.val) (256*(370+i.val)) := by decide

private theorem numBand382 : ∀ i : Fin 12, enough (382+i.val) (256*(382+i.val)) := by decide

private theorem numBand394 : ∀ i : Fin 12, enough (394+i.val) (256*(394+i.val)) := by decide

private theorem numBand406 : ∀ i : Fin 12, enough (406+i.val) (256*(406+i.val)) := by decide

private theorem numBand418 : ∀ i : Fin 12, enough (418+i.val) (256*(418+i.val)) := by decide

private theorem numBand430 : ∀ i : Fin 12, enough (430+i.val) (256*(430+i.val)) := by decide

private theorem numBand442 : ∀ i : Fin 12, enough (442+i.val) (256*(442+i.val)) := by decide

private theorem numBand454 : ∀ i : Fin 12, enough (454+i.val) (256*(454+i.val)) := by decide

private theorem numBand466 : ∀ i : Fin 12, enough (466+i.val) (256*(466+i.val)) := by decide

private theorem numBand478 : ∀ i : Fin 12, enough (478+i.val) (256*(478+i.val)) := by decide

private theorem numBand490 : ∀ i : Fin 12, enough (490+i.val) (256*(490+i.val)) := by decide

private theorem numBand502 : ∀ i : Fin 12, enough (502+i.val) (256*(502+i.val)) := by decide

private theorem numBand514 : ∀ i : Fin 12, enough (514+i.val) (256*(514+i.val)) := by decide

private theorem numBand526 : ∀ i : Fin 12, enough (526+i.val) (256*(526+i.val)) := by decide

private theorem numBand538 : ∀ i : Fin 12, enough (538+i.val) (256*(538+i.val)) := by decide

private theorem numBand550 : ∀ i : Fin 12, enough (550+i.val) (256*(550+i.val)) := by decide

private theorem numBand562 : ∀ i : Fin 12, enough (562+i.val) (256*(562+i.val)) := by decide

private theorem numBand574 : ∀ i : Fin 12, enough (574+i.val) (256*(574+i.val)) := by decide

private theorem numBand586 : ∀ i : Fin 12, enough (586+i.val) (256*(586+i.val)) := by decide

private theorem numBand598 : ∀ i : Fin 12, enough (598+i.val) (256*(598+i.val)) := by decide

private theorem numBand610 : ∀ i : Fin 12, enough (610+i.val) (256*(610+i.val)) := by decide

private theorem numBand622 : ∀ i : Fin 12, enough (622+i.val) (256*(622+i.val)) := by decide

private theorem numBand634 : ∀ i : Fin 12, enough (634+i.val) (256*(634+i.val)) := by decide

private theorem numBand646 : ∀ i : Fin 12, enough (646+i.val) (256*(646+i.val)) := by decide

private theorem numBand658 : ∀ i : Fin 12, enough (658+i.val) (256*(658+i.val)) := by decide

private theorem numBand670 : ∀ i : Fin 12, enough (670+i.val) (256*(670+i.val)) := by decide

private theorem numBand682 : ∀ i : Fin 12, enough (682+i.val) (256*(682+i.val)) := by decide

private theorem numBand694 : ∀ i : Fin 12, enough (694+i.val) (256*(694+i.val)) := by decide

private theorem numBand706 : ∀ i : Fin 12, enough (706+i.val) (256*(706+i.val)) := by decide

private theorem numBand718 : ∀ i : Fin 12, enough (718+i.val) (256*(718+i.val)) := by decide

private theorem numBand730 : ∀ i : Fin 12, enough (730+i.val) (256*(730+i.val)) := by decide

private theorem numBand742 : ∀ i : Fin 12, enough (742+i.val) (256*(742+i.val)) := by decide

private theorem numBand754 : ∀ i : Fin 12, enough (754+i.val) (256*(754+i.val)) := by decide

private theorem numBand766 : ∀ i : Fin 12, enough (766+i.val) (256*(766+i.val)) := by decide

private theorem numBand778 : ∀ i : Fin 12, enough (778+i.val) (256*(778+i.val)) := by decide

private theorem numBand790 : ∀ i : Fin 12, enough (790+i.val) (256*(790+i.val)) := by decide

private theorem numBand802 : ∀ i : Fin 12, enough (802+i.val) (256*(802+i.val)) := by decide

private theorem numBand814 : ∀ i : Fin 12, enough (814+i.val) (256*(814+i.val)) := by decide

private theorem numBand826 : ∀ i : Fin 12, enough (826+i.val) (256*(826+i.val)) := by decide

private theorem numBand838 : ∀ i : Fin 12, enough (838+i.val) (256*(838+i.val)) := by decide

private theorem numBand850 : ∀ i : Fin 12, enough (850+i.val) (256*(850+i.val)) := by decide

private theorem numBand862 : ∀ i : Fin 12, enough (862+i.val) (256*(862+i.val)) := by decide

private theorem numBand874 : ∀ i : Fin 12, enough (874+i.val) (256*(874+i.val)) := by decide

private theorem numBand886 : ∀ i : Fin 12, enough (886+i.val) (256*(886+i.val)) := by decide

private theorem numBand898 : ∀ i : Fin 12, enough (898+i.val) (256*(898+i.val)) := by decide

private theorem numBand910 : ∀ i : Fin 12, enough (910+i.val) (256*(910+i.val)) := by decide

private theorem numBand922 : ∀ i : Fin 12, enough (922+i.val) (256*(922+i.val)) := by decide

private theorem numBand934 : ∀ i : Fin 12, enough (934+i.val) (256*(934+i.val)) := by decide

private theorem numBand946 : ∀ i : Fin 12, enough (946+i.val) (256*(946+i.val)) := by decide

private theorem numBand958 : ∀ i : Fin 12, enough (958+i.val) (256*(958+i.val)) := by decide

private theorem numBand970 : ∀ i : Fin 12, enough (970+i.val) (256*(970+i.val)) := by decide

private theorem numBand982 : ∀ i : Fin 12, enough (982+i.val) (256*(982+i.val)) := by decide

private theorem numBand994 : ∀ i : Fin 12, enough (994+i.val) (256*(994+i.val)) := by decide

private theorem numBand1006 : ∀ i : Fin 12, enough (1006+i.val) (256*(1006+i.val)) := by decide

private theorem numBand1018 : ∀ i : Fin 7, enough (1018+i.val) (256*(1018+i.val)) := by decide

private theorem numLarge {k : ℕ} (h₁ : 34 ≤ k) (h₂ : k ≤ 1024) : enough k (256*k) := by
  by_cases split526 : k < 526
  · by_cases split274 : k < 274
    · by_cases split154 : k < 154
      · by_cases split94 : k < 94
        · by_cases split58 : k < 58
          · by_cases split46 : k < 46
            · have h := numBand34 ⟨k-34, by omega⟩
              simpa only [show 34+(k-34)=k by omega] using h
            · have h := numBand46 ⟨k-46, by omega⟩
              simpa only [show 46+(k-46)=k by omega] using h
          · by_cases split70 : k < 70
            · have h := numBand58 ⟨k-58, by omega⟩
              simpa only [show 58+(k-58)=k by omega] using h
            · by_cases split82 : k < 82
              · have h := numBand70 ⟨k-70, by omega⟩
                simpa only [show 70+(k-70)=k by omega] using h
              · have h := numBand82 ⟨k-82, by omega⟩
                simpa only [show 82+(k-82)=k by omega] using h
        · by_cases split118 : k < 118
          · by_cases split106 : k < 106
            · have h := numBand94 ⟨k-94, by omega⟩
              simpa only [show 94+(k-94)=k by omega] using h
            · have h := numBand106 ⟨k-106, by omega⟩
              simpa only [show 106+(k-106)=k by omega] using h
          · by_cases split130 : k < 130
            · have h := numBand118 ⟨k-118, by omega⟩
              simpa only [show 118+(k-118)=k by omega] using h
            · by_cases split142 : k < 142
              · have h := numBand130 ⟨k-130, by omega⟩
                simpa only [show 130+(k-130)=k by omega] using h
              · have h := numBand142 ⟨k-142, by omega⟩
                simpa only [show 142+(k-142)=k by omega] using h
      · by_cases split214 : k < 214
        · by_cases split178 : k < 178
          · by_cases split166 : k < 166
            · have h := numBand154 ⟨k-154, by omega⟩
              simpa only [show 154+(k-154)=k by omega] using h
            · have h := numBand166 ⟨k-166, by omega⟩
              simpa only [show 166+(k-166)=k by omega] using h
          · by_cases split190 : k < 190
            · have h := numBand178 ⟨k-178, by omega⟩
              simpa only [show 178+(k-178)=k by omega] using h
            · by_cases split202 : k < 202
              · have h := numBand190 ⟨k-190, by omega⟩
                simpa only [show 190+(k-190)=k by omega] using h
              · have h := numBand202 ⟨k-202, by omega⟩
                simpa only [show 202+(k-202)=k by omega] using h
        · by_cases split238 : k < 238
          · by_cases split226 : k < 226
            · have h := numBand214 ⟨k-214, by omega⟩
              simpa only [show 214+(k-214)=k by omega] using h
            · have h := numBand226 ⟨k-226, by omega⟩
              simpa only [show 226+(k-226)=k by omega] using h
          · by_cases split250 : k < 250
            · have h := numBand238 ⟨k-238, by omega⟩
              simpa only [show 238+(k-238)=k by omega] using h
            · by_cases split262 : k < 262
              · have h := numBand250 ⟨k-250, by omega⟩
                simpa only [show 250+(k-250)=k by omega] using h
              · have h := numBand262 ⟨k-262, by omega⟩
                simpa only [show 262+(k-262)=k by omega] using h
    · by_cases split394 : k < 394
      · by_cases split334 : k < 334
        · by_cases split298 : k < 298
          · by_cases split286 : k < 286
            · have h := numBand274 ⟨k-274, by omega⟩
              simpa only [show 274+(k-274)=k by omega] using h
            · have h := numBand286 ⟨k-286, by omega⟩
              simpa only [show 286+(k-286)=k by omega] using h
          · by_cases split310 : k < 310
            · have h := numBand298 ⟨k-298, by omega⟩
              simpa only [show 298+(k-298)=k by omega] using h
            · by_cases split322 : k < 322
              · have h := numBand310 ⟨k-310, by omega⟩
                simpa only [show 310+(k-310)=k by omega] using h
              · have h := numBand322 ⟨k-322, by omega⟩
                simpa only [show 322+(k-322)=k by omega] using h
        · by_cases split358 : k < 358
          · by_cases split346 : k < 346
            · have h := numBand334 ⟨k-334, by omega⟩
              simpa only [show 334+(k-334)=k by omega] using h
            · have h := numBand346 ⟨k-346, by omega⟩
              simpa only [show 346+(k-346)=k by omega] using h
          · by_cases split370 : k < 370
            · have h := numBand358 ⟨k-358, by omega⟩
              simpa only [show 358+(k-358)=k by omega] using h
            · by_cases split382 : k < 382
              · have h := numBand370 ⟨k-370, by omega⟩
                simpa only [show 370+(k-370)=k by omega] using h
              · have h := numBand382 ⟨k-382, by omega⟩
                simpa only [show 382+(k-382)=k by omega] using h
      · by_cases split454 : k < 454
        · by_cases split418 : k < 418
          · by_cases split406 : k < 406
            · have h := numBand394 ⟨k-394, by omega⟩
              simpa only [show 394+(k-394)=k by omega] using h
            · have h := numBand406 ⟨k-406, by omega⟩
              simpa only [show 406+(k-406)=k by omega] using h
          · by_cases split430 : k < 430
            · have h := numBand418 ⟨k-418, by omega⟩
              simpa only [show 418+(k-418)=k by omega] using h
            · by_cases split442 : k < 442
              · have h := numBand430 ⟨k-430, by omega⟩
                simpa only [show 430+(k-430)=k by omega] using h
              · have h := numBand442 ⟨k-442, by omega⟩
                simpa only [show 442+(k-442)=k by omega] using h
        · by_cases split490 : k < 490
          · by_cases split466 : k < 466
            · have h := numBand454 ⟨k-454, by omega⟩
              simpa only [show 454+(k-454)=k by omega] using h
            · by_cases split478 : k < 478
              · have h := numBand466 ⟨k-466, by omega⟩
                simpa only [show 466+(k-466)=k by omega] using h
              · have h := numBand478 ⟨k-478, by omega⟩
                simpa only [show 478+(k-478)=k by omega] using h
          · by_cases split502 : k < 502
            · have h := numBand490 ⟨k-490, by omega⟩
              simpa only [show 490+(k-490)=k by omega] using h
            · by_cases split514 : k < 514
              · have h := numBand502 ⟨k-502, by omega⟩
                simpa only [show 502+(k-502)=k by omega] using h
              · have h := numBand514 ⟨k-514, by omega⟩
                simpa only [show 514+(k-514)=k by omega] using h
  · by_cases split778 : k < 778
    · by_cases split646 : k < 646
      · by_cases split586 : k < 586
        · by_cases split550 : k < 550
          · by_cases split538 : k < 538
            · have h := numBand526 ⟨k-526, by omega⟩
              simpa only [show 526+(k-526)=k by omega] using h
            · have h := numBand538 ⟨k-538, by omega⟩
              simpa only [show 538+(k-538)=k by omega] using h
          · by_cases split562 : k < 562
            · have h := numBand550 ⟨k-550, by omega⟩
              simpa only [show 550+(k-550)=k by omega] using h
            · by_cases split574 : k < 574
              · have h := numBand562 ⟨k-562, by omega⟩
                simpa only [show 562+(k-562)=k by omega] using h
              · have h := numBand574 ⟨k-574, by omega⟩
                simpa only [show 574+(k-574)=k by omega] using h
        · by_cases split610 : k < 610
          · by_cases split598 : k < 598
            · have h := numBand586 ⟨k-586, by omega⟩
              simpa only [show 586+(k-586)=k by omega] using h
            · have h := numBand598 ⟨k-598, by omega⟩
              simpa only [show 598+(k-598)=k by omega] using h
          · by_cases split622 : k < 622
            · have h := numBand610 ⟨k-610, by omega⟩
              simpa only [show 610+(k-610)=k by omega] using h
            · by_cases split634 : k < 634
              · have h := numBand622 ⟨k-622, by omega⟩
                simpa only [show 622+(k-622)=k by omega] using h
              · have h := numBand634 ⟨k-634, by omega⟩
                simpa only [show 634+(k-634)=k by omega] using h
      · by_cases split706 : k < 706
        · by_cases split670 : k < 670
          · by_cases split658 : k < 658
            · have h := numBand646 ⟨k-646, by omega⟩
              simpa only [show 646+(k-646)=k by omega] using h
            · have h := numBand658 ⟨k-658, by omega⟩
              simpa only [show 658+(k-658)=k by omega] using h
          · by_cases split682 : k < 682
            · have h := numBand670 ⟨k-670, by omega⟩
              simpa only [show 670+(k-670)=k by omega] using h
            · by_cases split694 : k < 694
              · have h := numBand682 ⟨k-682, by omega⟩
                simpa only [show 682+(k-682)=k by omega] using h
              · have h := numBand694 ⟨k-694, by omega⟩
                simpa only [show 694+(k-694)=k by omega] using h
        · by_cases split742 : k < 742
          · by_cases split718 : k < 718
            · have h := numBand706 ⟨k-706, by omega⟩
              simpa only [show 706+(k-706)=k by omega] using h
            · by_cases split730 : k < 730
              · have h := numBand718 ⟨k-718, by omega⟩
                simpa only [show 718+(k-718)=k by omega] using h
              · have h := numBand730 ⟨k-730, by omega⟩
                simpa only [show 730+(k-730)=k by omega] using h
          · by_cases split754 : k < 754
            · have h := numBand742 ⟨k-742, by omega⟩
              simpa only [show 742+(k-742)=k by omega] using h
            · by_cases split766 : k < 766
              · have h := numBand754 ⟨k-754, by omega⟩
                simpa only [show 754+(k-754)=k by omega] using h
              · have h := numBand766 ⟨k-766, by omega⟩
                simpa only [show 766+(k-766)=k by omega] using h
    · by_cases split898 : k < 898
      · by_cases split838 : k < 838
        · by_cases split802 : k < 802
          · by_cases split790 : k < 790
            · have h := numBand778 ⟨k-778, by omega⟩
              simpa only [show 778+(k-778)=k by omega] using h
            · have h := numBand790 ⟨k-790, by omega⟩
              simpa only [show 790+(k-790)=k by omega] using h
          · by_cases split814 : k < 814
            · have h := numBand802 ⟨k-802, by omega⟩
              simpa only [show 802+(k-802)=k by omega] using h
            · by_cases split826 : k < 826
              · have h := numBand814 ⟨k-814, by omega⟩
                simpa only [show 814+(k-814)=k by omega] using h
              · have h := numBand826 ⟨k-826, by omega⟩
                simpa only [show 826+(k-826)=k by omega] using h
        · by_cases split862 : k < 862
          · by_cases split850 : k < 850
            · have h := numBand838 ⟨k-838, by omega⟩
              simpa only [show 838+(k-838)=k by omega] using h
            · have h := numBand850 ⟨k-850, by omega⟩
              simpa only [show 850+(k-850)=k by omega] using h
          · by_cases split874 : k < 874
            · have h := numBand862 ⟨k-862, by omega⟩
              simpa only [show 862+(k-862)=k by omega] using h
            · by_cases split886 : k < 886
              · have h := numBand874 ⟨k-874, by omega⟩
                simpa only [show 874+(k-874)=k by omega] using h
              · have h := numBand886 ⟨k-886, by omega⟩
                simpa only [show 886+(k-886)=k by omega] using h
      · by_cases split958 : k < 958
        · by_cases split922 : k < 922
          · by_cases split910 : k < 910
            · have h := numBand898 ⟨k-898, by omega⟩
              simpa only [show 898+(k-898)=k by omega] using h
            · have h := numBand910 ⟨k-910, by omega⟩
              simpa only [show 910+(k-910)=k by omega] using h
          · by_cases split934 : k < 934
            · have h := numBand922 ⟨k-922, by omega⟩
              simpa only [show 922+(k-922)=k by omega] using h
            · by_cases split946 : k < 946
              · have h := numBand934 ⟨k-934, by omega⟩
                simpa only [show 934+(k-934)=k by omega] using h
              · have h := numBand946 ⟨k-946, by omega⟩
                simpa only [show 946+(k-946)=k by omega] using h
        · by_cases split994 : k < 994
          · by_cases split970 : k < 970
            · have h := numBand958 ⟨k-958, by omega⟩
              simpa only [show 958+(k-958)=k by omega] using h
            · by_cases split982 : k < 982
              · have h := numBand970 ⟨k-970, by omega⟩
                simpa only [show 970+(k-970)=k by omega] using h
              · have h := numBand982 ⟨k-982, by omega⟩
                simpa only [show 982+(k-982)=k by omega] using h
          · by_cases split1006 : k < 1006
            · have h := numBand994 ⟨k-994, by omega⟩
              simpa only [show 994+(k-994)=k by omega] using h
            · by_cases split1018 : k < 1018
              · have h := numBand1006 ⟨k-1006, by omega⟩
                simpa only [show 1006+(k-1006)=k by omega] using h
              · have h := numBand1018 ⟨k-1018, by omega⟩
                simpa only [show 1018+(k-1018)=k by omega] using h

private lemma boundOfEnough {m n k p e H : ℕ} (hk : 2 ≤ k) (hg : n+k ≤ m)
    (hp : p.Prime) (he : 0 < e) (hu : p^e ∈ Ioc n (n+k)) (eq : lcmInterval m k = lcmInterval n k)
    (h : enough k H) : m < H := height_at_scale hk hg hp he hu eq h.1 h.2.1 h.2.2

private theorem finite_windows {m n k : ℕ} (hk : 2 ≤ k) (hK : k ≤ 1024)
    (hg : n+k ≤ m) (bound : ∀ H, enough k H → m < H) :
    lcmInterval m k ≠ lcmInterval n k := by
  by_cases hs : k < 34
  · by_cases split18 : k < 18
    · by_cases split10 : k < 10
      · by_cases split6 : k < 6
        · by_cases split4 : k < 4
          · by_cases split3 : k < 3
            · obtain rfl : k = 2 := by omega
              exact rows2 hg (bound _ num2)
            · obtain rfl : k = 3 := by omega
              exact rows3 hg (bound _ num3)
          · by_cases split5 : k < 5
            · obtain rfl : k = 4 := by omega
              exact rows4 hg (bound _ num4)
            · obtain rfl : k = 5 := by omega
              exact rows5 hg (bound _ num5)
        · by_cases split8 : k < 8
          · by_cases split7 : k < 7
            · obtain rfl : k = 6 := by omega
              exact rows6 hg (bound _ num6)
            · obtain rfl : k = 7 := by omega
              exact rows7 hg (bound _ num7)
          · by_cases split9 : k < 9
            · obtain rfl : k = 8 := by omega
              exact rows8 hg (bound _ num8)
            · obtain rfl : k = 9 := by omega
              exact rows9 hg (bound _ num9)
      · by_cases split14 : k < 14
        · by_cases split12 : k < 12
          · by_cases split11 : k < 11
            · obtain rfl : k = 10 := by omega
              exact rows10 hg (bound _ num10)
            · obtain rfl : k = 11 := by omega
              exact rows11 hg (bound _ num11)
          · by_cases split13 : k < 13
            · obtain rfl : k = 12 := by omega
              exact rows12 hg (bound _ num12)
            · obtain rfl : k = 13 := by omega
              exact rows13 hg (bound _ num13)
        · by_cases split16 : k < 16
          · by_cases split15 : k < 15
            · obtain rfl : k = 14 := by omega
              exact rows14 hg (bound _ num14)
            · obtain rfl : k = 15 := by omega
              exact rows15 hg (bound _ num15)
          · by_cases split17 : k < 17
            · obtain rfl : k = 16 := by omega
              exact rows16 hg (bound _ num16)
            · obtain rfl : k = 17 := by omega
              exact rows17 hg (bound _ num17)
    · by_cases split26 : k < 26
      · by_cases split22 : k < 22
        · by_cases split20 : k < 20
          · by_cases split19 : k < 19
            · obtain rfl : k = 18 := by omega
              exact rows18 hg (bound _ num18)
            · obtain rfl : k = 19 := by omega
              exact rows19 hg (bound _ num19)
          · by_cases split21 : k < 21
            · obtain rfl : k = 20 := by omega
              exact rows20 hg (bound _ num20)
            · obtain rfl : k = 21 := by omega
              exact rows21 hg (bound _ num21)
        · by_cases split24 : k < 24
          · by_cases split23 : k < 23
            · obtain rfl : k = 22 := by omega
              exact rows22 hg (bound _ num22)
            · obtain rfl : k = 23 := by omega
              exact rows23 hg (bound _ num23)
          · by_cases split25 : k < 25
            · obtain rfl : k = 24 := by omega
              exact rows24 hg (bound _ num24)
            · obtain rfl : k = 25 := by omega
              exact rows25 hg (bound _ num25)
      · by_cases split30 : k < 30
        · by_cases split28 : k < 28
          · by_cases split27 : k < 27
            · obtain rfl : k = 26 := by omega
              exact rows26 hg (bound _ num26)
            · obtain rfl : k = 27 := by omega
              exact rows27 hg (bound _ num27)
          · by_cases split29 : k < 29
            · obtain rfl : k = 28 := by omega
              exact rows28 hg (bound _ num28)
            · obtain rfl : k = 29 := by omega
              exact rows29 hg (bound _ num29)
        · by_cases split32 : k < 32
          · by_cases split31 : k < 31
            · obtain rfl : k = 30 := by omega
              exact rows30 hg (bound _ num30)
            · obtain rfl : k = 31 := by omega
              exact rows31 hg (bound _ num31)
          · by_cases split33 : k < 33
            · obtain rfl : k = 32 := by omega
              exact rows32 hg (bound _ num32)
            · obtain rfl : k = 33 := by omega
              exact rows33 hg (bound _ num33)
  · have hm := bound _ (numLarge (by omega) hK)
    by_cases split62 : k < 62
    · by_cases split38 : k < 38
      · exact primes34 (by omega) hg (by omega)
      · exact primes38 (by omega) hg (by omega)
    · by_cases split123 : k < 123
      · exact primes62 (by omega) hg (by omega)
      · exact primes123 (by omega) hg (by omega)

theorem early_prime_power_core {m n k p e : ℕ} (hk : 2 ≤ k) (hK : k ≤ 1024)
    (hg : n+k ≤ m) (hp : p.Prime) (he : 0 < e) (hu : p^e ∈ Ioc n (n+k)) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro eq
  exact finite_windows hk hK hg (fun _ h ↦ boundOfEnough hk hg hp he hu eq h) eq

theorem doubled_core {m n k u : ℕ} (hk : 2 ≤ k) (hK : k ≤ 1024)
    (hg : n+k ≤ m) (hu : u ∈ Ioc n (n+k)) (hv : 2*u ∈ Ioc m (m+k)) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro eq
  exact finite_windows hk hK hg (fun _ h ↦ doubled_numeric hk hu hv eq h.2.2) eq


theorem large_length_finite_core {m n k : ℕ} (hk : 1024 < k) (hm : m < 396738)
    (hg : n+k ≤ m) : lcmInterval m k ≠ lcmInterval n k := remainingCore (by omega) hg hm

end Erdos677
