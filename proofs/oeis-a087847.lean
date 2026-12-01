import OMAStatements.S_oeis_a087847
import Mathlib

open OMA.S_oeis_a087847 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087847.main := by
  have e0 : a 0 = 1 := by rw [a]; simp
  have e1 : a 1 = 1 := by rw [a]; simp
  have e2 : a 2 = 1 := by rw [a]; simp
  have e3 : a 3 = 1 := by rw [a]; simp
  have e4 : a 4 = 1 := by rw [a]; simp
  have e5 : a 5 = 2 := by rw [a]; simp [e1, e4]
  have e6 : a 6 = 2 := by rw [a]; simp [e1, e2, e4, e5]
  have e7 : a 7 = 3 := by rw [a]; simp [e1, e2, e3, e5, e6]
  have e8 : a 8 = 3 := by rw [a]; simp [e1, e3, e4, e5, e7]
  have e9 : a 9 = 3 := by rw [a]; simp [e1, e3, e5, e6, e7, e8]
  have e10 : a 10 = 4 := by rw [a]; simp [e1, e3, e6, e7, e8, e9]
  have e11 : a 11 = 4 := by rw [a]; simp [e1, e3, e7, e8, e10]
  have e12 : a 12 = 4 := by rw [a]; simp [e1, e3, e8, e9, e11]
  have e13 : a 13 = 4 := by rw [a]; simp [e1, e4, e9, e10, e12]
  have e14 : a 14 = 5 := by rw [a]; simp [e1, e4, e10, e13]
  have e15 : a 15 = 5 := by rw [a]; simp [e1, e4, e10, e11, e14]
  have e16 : a 16 = 5 := by rw [a]; simp [e1, e4, e11, e12, e15]
  have e17 : a 17 = 5 := by rw [a]; simp [e1, e4, e12, e13, e16]
  have e18 : a 18 = 5 := by rw [a]; simp [e1, e4, e13, e14, e17]
  have e19 : a 19 = 6 := by rw [a]; simp [e2, e5, e14, e15, e18]
  have e20 : a 20 = 6 := by rw [a]; simp [e2, e5, e14, e15, e16, e19]
  have e21 : a 21 = 6 := by rw [a]; simp [e2, e5, e15, e16, e17, e20]
  have e22 : a 22 = 6 := by rw [a]; simp [e2, e5, e16, e17, e18, e21]
  have e23 : a 23 = 6 := by rw [a]; simp [e2, e5, e17, e19, e22]
  have e24 : a 24 = 6 := by rw [a]; simp [e2, e5, e18, e20, e23]
  have e25 : a 25 = 7 := by rw [a]; simp [e2, e6, e19, e21, e24]
  have e26 : a 26 = 7 := by rw [a]; simp [e2, e6, e19, e20, e22, e25]
  have e27 : a 27 = 7 := by rw [a]; simp [e2, e6, e20, e21, e23, e26]
  have e28 : a 28 = 7 := by rw [a]; simp [e2, e6, e21, e22, e24, e27]
  have e29 : a 29 = 7 := by rw [a]; simp [e2, e6, e22, e25, e28]
  have e30 : a 30 = 7 := by rw [a]; simp [e2, e6, e23, e26, e29]
  have e31 : a 31 = 7 := by rw [a]; simp [e2, e6, e24, e27, e30]
  have e32 : a 32 = 8 := by rw [a]; simp [e3, e7, e25, e28, e31]
  have e33 : a 33 = 8 := by rw [a]; simp [e3, e7, e25, e26, e29, e32]
  have e34 : a 34 = 8 := by rw [a]; simp [e3, e7, e26, e27, e30, e33]
  have e35 : a 35 = 8 := by rw [a]; simp [e3, e7, e27, e28, e31, e34]
  have e36 : a 36 = 8 := by rw [a]; simp [e3, e7, e28, e32, e35]
  have e37 : a 37 = 8 := by rw [a]; simp [e3, e7, e29, e33, e36]
  have e38 : a 38 = 8 := by rw [a]; simp [e3, e7, e30, e34, e37]
  have e39 : a 39 = 8 := by rw [a]; simp [e3, e7, e31, e35, e38]
  have e40 : a 40 = 9 := by rw [a]; simp [e3, e8, e32, e36, e39]
  have e41 : a 41 = 9 := by rw [a]; simp [e3, e8, e32, e33, e37, e40]
  have e42 : a 42 = 9 := by rw [a]; simp [e3, e8, e33, e34, e38, e41]
  have e43 : a 43 = 9 := by rw [a]; simp [e3, e8, e34, e35, e39, e42]
  have e44 : a 44 = 9 := by rw [a]; simp [e3, e8, e35, e40, e43]
  have e45 : a 45 = 9 := by rw [a]; simp [e3, e8, e36, e41, e44]
  have e46 : a 46 = 9 := by rw [a]; simp [e3, e8, e37, e42, e45]
  have e47 : a 47 = 9 := by rw [a]; simp [e3, e8, e38, e43, e46]
  have e48 : a 48 = 9 := by rw [a]; simp [e3, e8, e39, e44, e47]
  have e49 : a 49 = 10 := by rw [a]; simp [e3, e9, e40, e45, e48]
  have e50 : a 50 = 10 := by rw [a]; simp [e3, e9, e40, e41, e46, e49]
  have e51 : a 51 = 10 := by rw [a]; simp [e3, e9, e41, e42, e47, e50]
  have e52 : a 52 = 10 := by rw [a]; simp [e3, e9, e42, e43, e48, e51]
  have e53 : a 53 = 10 := by rw [a]; simp [e3, e9, e43, e49, e52]
  have e54 : a 54 = 10 := by rw [a]; simp [e3, e9, e44, e50, e53]
  have e55 : a 55 = 10 := by rw [a]; simp [e3, e9, e45, e51, e54]
  have e56 : a 56 = 10 := by rw [a]; simp [e3, e9, e46, e52, e55]
  have e57 : a 57 = 10 := by rw [a]; simp [e3, e9, e47, e53, e56]
  have e58 : a 58 = 10 := by rw [a]; simp [e3, e9, e48, e54, e57]
  have e59 : a 59 = 11 := by rw [a]; simp [e4, e10, e49, e55, e58]
  have e60 : a 60 = 11 := by rw [a]; simp [e4, e10, e49, e50, e56, e59]
  have e61 : a 61 = 11 := by rw [a]; simp [e4, e10, e50, e51, e57, e60]
  have e62 : a 62 = 11 := by rw [a]; simp [e4, e10, e51, e52, e58, e61]
  have e63 : a 63 = 11 := by rw [a]; simp [e4, e10, e52, e59, e62]
  have e64 : a 64 = 11 := by rw [a]; simp [e4, e10, e53, e60, e63]
  have e65 : a 65 = 11 := by rw [a]; simp [e4, e10, e54, e61, e64]
  have e66 : a 66 = 11 := by rw [a]; simp [e4, e10, e55, e62, e65]
  have e67 : a 67 = 11 := by rw [a]; simp [e4, e10, e56, e63, e66]
  have e68 : a 68 = 11 := by rw [a]; simp [e4, e10, e57, e64, e67]
  have e69 : a 69 = 11 := by rw [a]; simp [e4, e10, e58, e65, e68]
  have e70 : a 70 = 12 := by rw [a]; simp [e4, e11, e59, e66, e69]
  have e71 : a 71 = 12 := by rw [a]; simp [e4, e11, e59, e60, e67, e70]
  have e72 : a 72 = 12 := by rw [a]; simp [e4, e11, e60, e61, e68, e71]
  have e73 : a 73 = 12 := by rw [a]; simp [e4, e11, e61, e62, e69, e72]
  have e74 : a 74 = 12 := by rw [a]; simp [e4, e11, e62, e70, e73]
  have e75 : a 75 = 12 := by rw [a]; simp [e4, e11, e63, e71, e74]
  have e76 : a 76 = 12 := by rw [a]; simp [e4, e11, e64, e72, e75]
  have e77 : a 77 = 12 := by rw [a]; simp [e4, e11, e65, e73, e76]
  have e78 : a 78 = 12 := by rw [a]; simp [e4, e11, e66, e74, e77]
  have e79 : a 79 = 12 := by rw [a]; simp [e4, e11, e67, e75, e78]
  have e80 : a 80 = 12 := by rw [a]; simp [e4, e11, e68, e76, e79]
  have e81 : a 81 = 12 := by rw [a]; simp [e4, e11, e69, e77, e80]
  have e82 : a 82 = 13 := by rw [a]; simp [e4, e12, e70, e78, e81]
  have e83 : a 83 = 13 := by rw [a]; simp [e4, e12, e70, e71, e79, e82]
  have e84 : a 84 = 13 := by rw [a]; simp [e4, e12, e71, e72, e80, e83]
  have e85 : a 85 = 13 := by rw [a]; simp [e4, e12, e72, e73, e81, e84]
  have e86 : a 86 = 13 := by rw [a]; simp [e4, e12, e73, e82, e85]
  have e87 : a 87 = 13 := by rw [a]; simp [e4, e12, e74, e83, e86]
  have e88 : a 88 = 13 := by rw [a]; simp [e4, e12, e75, e84, e87]
  have e89 : a 89 = 13 := by rw [a]; simp [e4, e12, e76, e85, e88]
  have e90 : a 90 = 13 := by rw [a]; simp [e4, e12, e77, e86, e89]
  have e91 : a 91 = 13 := by rw [a]; simp [e4, e12, e78, e87, e90]
  have e92 : a 92 = 13 := by rw [a]; simp [e4, e12, e79, e88, e91]
  have e93 : a 93 = 13 := by rw [a]; simp [e4, e12, e80, e89, e92]
  have e94 : a 94 = 13 := by rw [a]; simp [e4, e12, e81, e90, e93]
  have e95 : a 95 = 14 := by rw [a]; simp [e4, e13, e82, e91, e94]
  have e96 : a 96 = 14 := by rw [a]; simp [e4, e13, e82, e83, e92, e95]
  have e97 : a 97 = 14 := by rw [a]; simp [e4, e13, e83, e84, e93, e96]
  have e98 : a 98 = 14 := by rw [a]; simp [e4, e13, e84, e85, e94, e97]
  have e99 : a 99 = 14 := by rw [a]; simp [e4, e13, e85, e95, e98]
  have e100 : a 100 = 14 := by rw [a]; simp [e4, e13, e86, e96, e99]
  have e101 : a 101 = 14 := by rw [a]; simp [e4, e13, e87, e97, e100]
  have e102 : a 102 = 14 := by rw [a]; simp [e4, e13, e88, e98, e101]
  have e103 : a 103 = 14 := by rw [a]; simp [e4, e13, e89, e99, e102]
  have e104 : a 104 = 14 := by rw [a]; simp [e4, e13, e90, e100, e103]
  have e105 : a 105 = 14 := by rw [a]; simp [e4, e13, e91, e101, e104]
  have e106 : a 106 = 14 := by rw [a]; simp [e4, e13, e92, e102, e105]
  have e107 : a 107 = 14 := by rw [a]; simp [e4, e13, e93, e103, e106]
  have e108 : a 108 = 14 := by rw [a]; simp [e4, e13, e94, e104, e107]
  have e109 : a 109 = 16 := by rw [a]; simp [e5, e14, e95, e105, e108]
  have s4 : Nat.sqrt 8 = 2 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s5 : Nat.sqrt 16 = 4 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s6 : Nat.sqrt 24 = 4 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s7 : Nat.sqrt 32 = 5 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s8 : Nat.sqrt 40 = 6 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s9 : Nat.sqrt 48 = 6 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s10 : Nat.sqrt 56 = 7 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s11 : Nat.sqrt 64 = 8 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s12 : Nat.sqrt 72 = 8 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s13 : Nat.sqrt 80 = 8 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s14 : Nat.sqrt 88 = 9 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s15 : Nat.sqrt 96 = 9 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s16 : Nat.sqrt 104 = 10 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s17 : Nat.sqrt 112 = 10 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s18 : Nat.sqrt 120 = 10 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s19 : Nat.sqrt 128 = 11 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s20 : Nat.sqrt 136 = 11 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s21 : Nat.sqrt 144 = 12 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s22 : Nat.sqrt 152 = 12 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s23 : Nat.sqrt 160 = 12 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s24 : Nat.sqrt 168 = 12 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s25 : Nat.sqrt 176 = 13 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s26 : Nat.sqrt 184 = 13 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s27 : Nat.sqrt 192 = 13 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s28 : Nat.sqrt 200 = 14 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s29 : Nat.sqrt 208 = 14 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s30 : Nat.sqrt 216 = 14 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s31 : Nat.sqrt 224 = 14 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s32 : Nat.sqrt 232 = 15 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s33 : Nat.sqrt 240 = 15 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s34 : Nat.sqrt 248 = 15 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s35 : Nat.sqrt 256 = 16 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s36 : Nat.sqrt 264 = 16 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s37 : Nat.sqrt 272 = 16 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s38 : Nat.sqrt 280 = 16 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s39 : Nat.sqrt 288 = 16 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s40 : Nat.sqrt 296 = 17 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s41 : Nat.sqrt 304 = 17 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s42 : Nat.sqrt 312 = 17 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s43 : Nat.sqrt 320 = 17 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s44 : Nat.sqrt 328 = 18 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s45 : Nat.sqrt 336 = 18 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s46 : Nat.sqrt 344 = 18 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s47 : Nat.sqrt 352 = 18 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s48 : Nat.sqrt 360 = 18 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s49 : Nat.sqrt 368 = 19 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s50 : Nat.sqrt 376 = 19 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s51 : Nat.sqrt 384 = 19 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s52 : Nat.sqrt 392 = 19 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s53 : Nat.sqrt 400 = 20 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s54 : Nat.sqrt 408 = 20 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s55 : Nat.sqrt 416 = 20 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s56 : Nat.sqrt 424 = 20 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s57 : Nat.sqrt 432 = 20 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s58 : Nat.sqrt 440 = 20 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s59 : Nat.sqrt 448 = 21 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s60 : Nat.sqrt 456 = 21 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s61 : Nat.sqrt 464 = 21 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s62 : Nat.sqrt 472 = 21 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s63 : Nat.sqrt 480 = 21 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s64 : Nat.sqrt 488 = 22 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s65 : Nat.sqrt 496 = 22 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s66 : Nat.sqrt 504 = 22 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s67 : Nat.sqrt 512 = 22 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s68 : Nat.sqrt 520 = 22 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s69 : Nat.sqrt 528 = 22 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s70 : Nat.sqrt 536 = 23 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s71 : Nat.sqrt 544 = 23 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s72 : Nat.sqrt 552 = 23 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s73 : Nat.sqrt 560 = 23 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s74 : Nat.sqrt 568 = 23 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s75 : Nat.sqrt 576 = 24 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s76 : Nat.sqrt 584 = 24 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s77 : Nat.sqrt 592 = 24 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s78 : Nat.sqrt 600 = 24 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s79 : Nat.sqrt 608 = 24 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s80 : Nat.sqrt 616 = 24 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s81 : Nat.sqrt 624 = 24 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s82 : Nat.sqrt 632 = 25 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s83 : Nat.sqrt 640 = 25 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s84 : Nat.sqrt 648 = 25 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s85 : Nat.sqrt 656 = 25 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s86 : Nat.sqrt 664 = 25 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s87 : Nat.sqrt 672 = 25 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s88 : Nat.sqrt 680 = 26 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s89 : Nat.sqrt 688 = 26 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s90 : Nat.sqrt 696 = 26 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s91 : Nat.sqrt 704 = 26 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s92 : Nat.sqrt 712 = 26 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s93 : Nat.sqrt 720 = 26 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s94 : Nat.sqrt 728 = 26 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s95 : Nat.sqrt 736 = 27 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s96 : Nat.sqrt 744 = 27 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s97 : Nat.sqrt 752 = 27 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s98 : Nat.sqrt 760 = 27 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s99 : Nat.sqrt 768 = 27 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s100 : Nat.sqrt 776 = 27 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s101 : Nat.sqrt 784 = 28 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s102 : Nat.sqrt 792 = 28 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s103 : Nat.sqrt 800 = 28 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s104 : Nat.sqrt 808 = 28 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s105 : Nat.sqrt 816 = 28 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s106 : Nat.sqrt 824 = 28 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s107 : Nat.sqrt 832 = 28 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s108 : Nat.sqrt 840 = 28 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  have s109 : Nat.sqrt 848 = 29 := (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · rw [e109]; simp only [A002024]; norm_num [s109]
  · rintro n ⟨hn3, hne⟩
    by_contra hlt
    push Not at hlt
    apply hne
    interval_cases n <;> simp only [A002024] <;> norm_num [e4, e5, s5, e6, s6, e7, s7, e8, s8, e9, s9, e10, s10, e11, s11, e12, s12, e13, s13, e14, s14, e15, s15, e16, s16, e17, s17, e18, s18, e19, s19, e20, s20, e21, s21, e22, s22, e23, s23, e24, s24, e25, s25, e26, s26, e27, s27, e28, s28, e29, s29, e30, s30, e31, s31, e32, s32, e33, s33, e34, s34, e35, s35, e36, s36, e37, s37, e38, s38, e39, s39, e40, s40, e41, s41, e42, s42, e43, s43, e44, s44, e45, s45, e46, s46, e47, s47, e48, s48, e49, s49, e50, s50, e51, s51, e52, s52, e53, s53, e54, s54, e55, s55, e56, s56, e57, s57, e58, s58, e59, s59, e60, s60, e61, s61, e62, s62, e63, s63, e64, s64, e65, s65, e66, s66, e67, s67, e68, s68, e69, s69, e70, s70, e71, s71, e72, s72, e73, s73, e74, s74, e75, s75, e76, s76, e77, s77, e78, s78, e79, s79, e80, s80, e81, s81, e82, s82, e83, s83, e84, s84, e85, s85, e86, s86, e87, s87, e88, s88, e89, s89, e90, s90, e91, s91, e92, s92, e93, s93, e94, s94, e95, s95, e96, s96, e97, s97, e98, s98, e99, s99, e100, s100, e101, s101, e102, s102, e103, s103, e104, s104, e105, s105, e106, s106, e107, s107, e108, s108, s4]
