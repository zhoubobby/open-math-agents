import OMAStatements.S_mo_471767
import Mathlib

open OMA.S_mo_471767

theorem OMA.solution : type_of% @OMA.S_mo_471767.main := by
  intro a h0 hrec
  have h1 : a 1 = 1 := by
    have e := hrec 0 0
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h0] at e
    linarith only [e]
  have h2 : a 2 = 3 := by
    have e := hrec 1 0
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h0] at e
    linarith only [e]
  have h3 : a 3 = 1 := by
    have e := hrec 0 1
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h1] at e
    linarith only [e]
  have h4 : a 4 = 7 := by
    have e := hrec 2 0
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h0] at e
    linarith only [e]
  have h5 : a 5 = 3 := by
    have e := hrec 0 2
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h2] at e
    linarith only [e]
  have h6 : a 6 = 7 := by
    have e := hrec 1 1
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h1, h2] at e
    linarith only [e]
  have h7 : a 7 = 1 := by
    have e := hrec 0 3
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h3] at e
    linarith only [e]
  have h8 : a 8 = 15 := by
    have e := hrec 3 0
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h0] at e
    linarith only [e]
  have h9 : a 9 = 7 := by
    have e := hrec 0 4
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h4] at e
    linarith only [e]
  have h10 : a 10 = 17 := by
    have e := hrec 1 2
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h2, h4] at e
    linarith only [e]
  have h11 : a 11 = 3 := by
    have e := hrec 0 5
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h5] at e
    linarith only [e]
  have h12 : a 12 = 31 := by
    have e := hrec 2 1
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h1, h2, h4] at e
    linarith only [e]
  have h13 : a 13 = 7 := by
    have e := hrec 0 6
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h6] at e
    linarith only [e]
  have h14 : a 14 = 15 := by
    have e := hrec 1 3
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h3, h6] at e
    linarith only [e]
  have h15 : a 15 = 1 := by
    have e := hrec 0 7
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h7] at e
    linarith only [e]
  have h16 : a 16 = 31 := by
    have e := hrec 4 0
    norm_num [Finset.sum_range_succ, (show Nat.choose 5 0 = 1 from rfl), (show Nat.choose 5 1 = 5 from rfl), (show Nat.choose 5 2 = 10 from rfl), (show Nat.choose 5 3 = 10 from rfl), (show Nat.choose 5 4 = 5 from rfl), h0] at e
    linarith only [e]
  have h17 : a 17 = 15 := by
    have e := hrec 0 8
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h8] at e
    linarith only [e]
  have h18 : a 18 = 37 := by
    have e := hrec 1 4
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h4, h8] at e
    linarith only [e]
  have h19 : a 19 = 7 := by
    have e := hrec 0 9
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h9] at e
    linarith only [e]
  have h20 : a 20 = 69 := by
    have e := hrec 2 2
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h2, h4, h8] at e
    linarith only [e]
  have h21 : a 21 = 17 := by
    have e := hrec 0 10
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h10] at e
    linarith only [e]
  have h22 : a 22 = 37 := by
    have e := hrec 1 5
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h5, h10] at e
    linarith only [e]
  have h23 : a 23 = 3 := by
    have e := hrec 0 11
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h11] at e
    linarith only [e]
  have h24 : a 24 = 115 := by
    have e := hrec 3 1
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h1, h2, h4, h8] at e
    linarith only [e]
  have h25 : a 25 = 31 := by
    have e := hrec 0 12
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h12] at e
    linarith only [e]
  have h26 : a 26 = 69 := by
    have e := hrec 1 6
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h6, h12] at e
    linarith only [e]
  have h27 : a 27 = 7 := by
    have e := hrec 0 13
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h13] at e
    linarith only [e]
  have h28 : a 28 = 115 := by
    have e := hrec 2 3
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h3, h6, h12] at e
    linarith only [e]
  have h29 : a 29 = 15 := by
    have e := hrec 0 14
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h14] at e
    linarith only [e]
  have h30 : a 30 = 31 := by
    have e := hrec 1 7
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h7, h14] at e
    linarith only [e]
  have h31 : a 31 = 1 := by
    have e := hrec 0 15
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h15] at e
    linarith only [e]
  have h32 : a 32 = 63 := by
    have e := hrec 5 0
    norm_num [Finset.sum_range_succ, (show Nat.choose 6 0 = 1 from rfl), (show Nat.choose 6 1 = 6 from rfl), (show Nat.choose 6 2 = 15 from rfl), (show Nat.choose 6 3 = 20 from rfl), (show Nat.choose 6 4 = 15 from rfl), (show Nat.choose 6 5 = 6 from rfl), h0] at e
    linarith only [e]
  have h33 : a 33 = 31 := by
    have e := hrec 0 16
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h16] at e
    linarith only [e]
  have h34 : a 34 = 77 := by
    have e := hrec 1 8
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h8, h16] at e
    linarith only [e]
  have h35 : a 35 = 15 := by
    have e := hrec 0 17
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h17] at e
    linarith only [e]
  have h36 : a 36 = 145 := by
    have e := hrec 2 4
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h4, h8, h16] at e
    linarith only [e]
  have h37 : a 37 = 37 := by
    have e := hrec 0 18
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h18] at e
    linarith only [e]
  have h38 : a 38 = 81 := by
    have e := hrec 1 9
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h9, h18] at e
    linarith only [e]
  have h39 : a 39 = 7 := by
    have e := hrec 0 19
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h19] at e
    linarith only [e]
  have h40 : a 40 = 245 := by
    have e := hrec 3 2
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h2, h4, h8, h16] at e
    linarith only [e]
  have h41 : a 41 = 69 := by
    have e := hrec 0 20
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h20] at e
    linarith only [e]
  have h42 : a 42 = 155 := by
    have e := hrec 1 10
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h10, h20] at e
    linarith only [e]
  have h43 : a 43 = 17 := by
    have e := hrec 0 21
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h21] at e
    linarith only [e]
  have h44 : a 44 = 261 := by
    have e := hrec 2 5
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h5, h10, h20] at e
    linarith only [e]
  have h45 : a 45 = 37 := by
    have e := hrec 0 22
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h22] at e
    linarith only [e]
  have h46 : a 46 = 77 := by
    have e := hrec 1 11
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h11, h22] at e
    linarith only [e]
  have h47 : a 47 = 3 := by
    have e := hrec 0 23
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h23] at e
    linarith only [e]
  have h48 : a 48 = 391 := by
    have e := hrec 4 1
    norm_num [Finset.sum_range_succ, (show Nat.choose 5 0 = 1 from rfl), (show Nat.choose 5 1 = 5 from rfl), (show Nat.choose 5 2 = 10 from rfl), (show Nat.choose 5 3 = 10 from rfl), (show Nat.choose 5 4 = 5 from rfl), h1, h2, h4, h8, h16] at e
    linarith only [e]
  have h49 : a 49 = 115 := by
    have e := hrec 0 24
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h24] at e
    linarith only [e]
  have h50 : a 50 = 261 := by
    have e := hrec 1 12
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h12, h24] at e
    linarith only [e]
  have h51 : a 51 = 31 := by
    have e := hrec 0 25
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h25] at e
    linarith only [e]
  have h52 : a 52 = 445 := by
    have e := hrec 2 6
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h6, h12, h24] at e
    linarith only [e]
  have h53 : a 53 = 69 := by
    have e := hrec 0 26
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h26] at e
    linarith only [e]
  have h54 : a 54 = 145 := by
    have e := hrec 1 13
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h13, h26] at e
    linarith only [e]
  have h55 : a 55 = 7 := by
    have e := hrec 0 27
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h27] at e
    linarith only [e]
  have h56 : a 56 = 675 := by
    have e := hrec 3 3
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h3, h6, h12, h24] at e
    linarith only [e]
  have h57 : a 57 = 115 := by
    have e := hrec 0 28
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h28] at e
    linarith only [e]
  have h58 : a 58 = 245 := by
    have e := hrec 1 14
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h14, h28] at e
    linarith only [e]
  have h59 : a 59 = 15 := by
    have e := hrec 0 29
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h29] at e
    linarith only [e]
  have h60 : a 60 = 391 := by
    have e := hrec 2 7
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h7, h14, h28] at e
    linarith only [e]
  have h61 : a 61 = 31 := by
    have e := hrec 0 30
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h30] at e
    linarith only [e]
  have h62 : a 62 = 63 := by
    have e := hrec 1 15
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h15, h30] at e
    linarith only [e]
  have h63 : a 63 = 1 := by
    have e := hrec 0 31
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h31] at e
    linarith only [e]
  have h64 : a 64 = 127 := by
    have e := hrec 6 0
    norm_num [Finset.sum_range_succ, (show Nat.choose 7 0 = 1 from rfl), (show Nat.choose 7 1 = 7 from rfl), (show Nat.choose 7 2 = 21 from rfl), (show Nat.choose 7 3 = 35 from rfl), (show Nat.choose 7 4 = 35 from rfl), (show Nat.choose 7 5 = 21 from rfl), (show Nat.choose 7 6 = 7 from rfl), h0] at e
    linarith only [e]
  have h65 : a 65 = 63 := by
    have e := hrec 0 32
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h32] at e
    linarith only [e]
  have h66 : a 66 = 157 := by
    have e := hrec 1 16
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h16, h32] at e
    linarith only [e]
  have h67 : a 67 = 31 := by
    have e := hrec 0 33
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h33] at e
    linarith only [e]
  have h68 : a 68 = 297 := by
    have e := hrec 2 8
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h8, h16, h32] at e
    linarith only [e]
  have h69 : a 69 = 77 := by
    have e := hrec 0 34
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h34] at e
    linarith only [e]
  have h70 : a 70 = 169 := by
    have e := hrec 1 17
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h17, h34] at e
    linarith only [e]
  have h71 : a 71 = 15 := by
    have e := hrec 0 35
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h35] at e
    linarith only [e]
  have h72 : a 72 = 505 := by
    have e := hrec 3 4
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h4, h8, h16, h32] at e
    linarith only [e]
  have h73 : a 73 = 145 := by
    have e := hrec 0 36
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h36] at e
    linarith only [e]
  have h74 : a 74 = 327 := by
    have e := hrec 1 18
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h18, h36] at e
    linarith only [e]
  have h75 : a 75 = 37 := by
    have e := hrec 0 37
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h37] at e
    linarith only [e]
  have h76 : a 76 = 553 := by
    have e := hrec 2 9
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h9, h18, h36] at e
    linarith only [e]
  have h77 : a 77 = 81 := by
    have e := hrec 0 38
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h38] at e
    linarith only [e]
  have h78 : a 78 = 169 := by
    have e := hrec 1 19
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h19, h38] at e
    linarith only [e]
  have h79 : a 79 = 7 := by
    have e := hrec 0 39
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h39] at e
    linarith only [e]
  have h80 : a 80 = 813 := by
    have e := hrec 4 2
    norm_num [Finset.sum_range_succ, (show Nat.choose 5 0 = 1 from rfl), (show Nat.choose 5 1 = 5 from rfl), (show Nat.choose 5 2 = 10 from rfl), (show Nat.choose 5 3 = 10 from rfl), (show Nat.choose 5 4 = 5 from rfl), h2, h4, h8, h16, h32] at e
    linarith only [e]
  have h81 : a 81 = 245 := by
    have e := hrec 0 40
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h40] at e
    linarith only [e]
  have h82 : a 82 = 559 := by
    have e := hrec 1 20
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h20, h40] at e
    linarith only [e]
  have h83 : a 83 = 69 := by
    have e := hrec 0 41
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h41] at e
    linarith only [e]
  have h84 : a 84 = 959 := by
    have e := hrec 2 10
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h10, h20, h40] at e
    linarith only [e]
  have h85 : a 85 = 155 := by
    have e := hrec 0 42
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h42] at e
    linarith only [e]
  have h86 : a 86 = 327 := by
    have e := hrec 1 21
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h21, h42] at e
    linarith only [e]
  have h87 : a 87 = 17 := by
    have e := hrec 0 43
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h43] at e
    linarith only [e]
  have h88 : a 88 = 1465 := by
    have e := hrec 3 5
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h5, h10, h20, h40] at e
    linarith only [e]
  have h89 : a 89 = 261 := by
    have e := hrec 0 44
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h44] at e
    linarith only [e]
  have h90 : a 90 = 559 := by
    have e := hrec 1 22
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h22, h44] at e
    linarith only [e]
  have h91 : a 91 = 37 := by
    have e := hrec 0 45
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h45] at e
    linarith only [e]
  have h92 : a 92 = 897 := by
    have e := hrec 2 11
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h11, h22, h44] at e
    linarith only [e]
  have h93 : a 93 = 77 := by
    have e := hrec 0 46
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h46] at e
    linarith only [e]
  have h94 : a 94 = 157 := by
    have e := hrec 1 23
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h23, h46] at e
    linarith only [e]
  have h95 : a 95 = 3 := by
    have e := hrec 0 47
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h47] at e
    linarith only [e]
  have h96 : a 96 = 1267 := by
    have e := hrec 5 1
    norm_num [Finset.sum_range_succ, (show Nat.choose 6 0 = 1 from rfl), (show Nat.choose 6 1 = 6 from rfl), (show Nat.choose 6 2 = 15 from rfl), (show Nat.choose 6 3 = 20 from rfl), (show Nat.choose 6 4 = 15 from rfl), (show Nat.choose 6 5 = 6 from rfl), h1, h2, h4, h8, h16, h32] at e
    linarith only [e]
  have h97 : a 97 = 391 := by
    have e := hrec 0 48
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h48] at e
    linarith only [e]
  have h98 : a 98 = 897 := by
    have e := hrec 1 24
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h24, h48] at e
    linarith only [e]
  have h99 : a 99 = 115 := by
    have e := hrec 0 49
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h49] at e
    linarith only [e]
  have h100 : a 100 = 1549 := by
    have e := hrec 2 12
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h12, h24, h48] at e
    linarith only [e]
  have h101 : a 101 = 261 := by
    have e := hrec 0 50
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h50] at e
    linarith only [e]
  have h102 : a 102 = 553 := by
    have e := hrec 1 25
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h25, h50] at e
    linarith only [e]
  have h103 : a 103 = 31 := by
    have e := hrec 0 51
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h51] at e
    linarith only [e]
  have h104 : a 104 = 2385 := by
    have e := hrec 3 6
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h6, h12, h24, h48] at e
    linarith only [e]
  have h105 : a 105 = 445 := by
    have e := hrec 0 52
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h52] at e
    linarith only [e]
  have h106 : a 106 = 959 := by
    have e := hrec 1 26
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h26, h52] at e
    linarith only [e]
  have h107 : a 107 = 69 := by
    have e := hrec 0 53
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h53] at e
    linarith only [e]
  have h108 : a 108 = 1549 := by
    have e := hrec 2 13
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h13, h26, h52] at e
    linarith only [e]
  have h109 : a 109 = 145 := by
    have e := hrec 0 54
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h54] at e
    linarith only [e]
  have h110 : a 110 = 297 := by
    have e := hrec 1 27
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h27, h54] at e
    linarith only [e]
  have h111 : a 111 = 7 := by
    have e := hrec 0 55
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h55] at e
    linarith only [e]
  have h112 : a 112 = 3451 := by
    have e := hrec 4 3
    norm_num [Finset.sum_range_succ, (show Nat.choose 5 0 = 1 from rfl), (show Nat.choose 5 1 = 5 from rfl), (show Nat.choose 5 2 = 10 from rfl), (show Nat.choose 5 3 = 10 from rfl), (show Nat.choose 5 4 = 5 from rfl), h3, h6, h12, h24, h48] at e
    linarith only [e]
  have h113 : a 113 = 675 := by
    have e := hrec 0 56
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h56] at e
    linarith only [e]
  have h114 : a 114 = 1465 := by
    have e := hrec 1 28
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h28, h56] at e
    linarith only [e]
  have h115 : a 115 = 115 := by
    have e := hrec 0 57
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h57] at e
    linarith only [e]
  have h116 : a 116 = 2385 := by
    have e := hrec 2 14
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h14, h28, h56] at e
    linarith only [e]
  have h117 : a 117 = 245 := by
    have e := hrec 0 58
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h58] at e
    linarith only [e]
  have h118 : a 118 = 505 := by
    have e := hrec 1 29
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h29, h58] at e
    linarith only [e]
  have h119 : a 119 = 15 := by
    have e := hrec 0 59
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h59] at e
    linarith only [e]
  have h120 : a 120 = 3451 := by
    have e := hrec 3 7
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h7, h14, h28, h56] at e
    linarith only [e]
  have h121 : a 121 = 391 := by
    have e := hrec 0 60
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h60] at e
    linarith only [e]
  have h122 : a 122 = 813 := by
    have e := hrec 1 30
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h30, h60] at e
    linarith only [e]
  have h123 : a 123 = 31 := by
    have e := hrec 0 61
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h61] at e
    linarith only [e]
  have h124 : a 124 = 1267 := by
    have e := hrec 2 15
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h15, h30, h60] at e
    linarith only [e]
  have h125 : a 125 = 63 := by
    have e := hrec 0 62
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h62] at e
    linarith only [e]
  have h126 : a 126 = 127 := by
    have e := hrec 1 31
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h31, h62] at e
    linarith only [e]
  have h127 : a 127 = 1 := by
    have e := hrec 0 63
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h63] at e
    linarith only [e]
  have h128 : a 128 = 255 := by
    have e := hrec 7 0
    norm_num [Finset.sum_range_succ, (show Nat.choose 8 0 = 1 from rfl), (show Nat.choose 8 1 = 8 from rfl), (show Nat.choose 8 2 = 28 from rfl), (show Nat.choose 8 3 = 56 from rfl), (show Nat.choose 8 4 = 70 from rfl), (show Nat.choose 8 5 = 56 from rfl), (show Nat.choose 8 6 = 28 from rfl), (show Nat.choose 8 7 = 8 from rfl), h0] at e
    linarith only [e]
  have h129 : a 129 = 127 := by
    have e := hrec 0 64
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h64] at e
    linarith only [e]
  have h130 : a 130 = 317 := by
    have e := hrec 1 32
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h32, h64] at e
    linarith only [e]
  have h131 : a 131 = 63 := by
    have e := hrec 0 65
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h65] at e
    linarith only [e]
  have h132 : a 132 = 601 := by
    have e := hrec 2 16
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h16, h32, h64] at e
    linarith only [e]
  have h133 : a 133 = 157 := by
    have e := hrec 0 66
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h66] at e
    linarith only [e]
  have h134 : a 134 = 345 := by
    have e := hrec 1 33
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h33, h66] at e
    linarith only [e]
  have h135 : a 135 = 31 := by
    have e := hrec 0 67
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h67] at e
    linarith only [e]
  have h136 : a 136 = 1025 := by
    have e := hrec 3 8
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h8, h16, h32, h64] at e
    linarith only [e]
  have h137 : a 137 = 297 := by
    have e := hrec 0 68
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h68] at e
    linarith only [e]
  have h138 : a 138 = 671 := by
    have e := hrec 1 34
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h34, h68] at e
    linarith only [e]
  have h139 : a 139 = 77 := by
    have e := hrec 0 69
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h69] at e
    linarith only [e]
  have h140 : a 140 = 1137 := by
    have e := hrec 2 17
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h17, h34, h68] at e
    linarith only [e]
  have h141 : a 141 = 169 := by
    have e := hrec 0 70
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h70] at e
    linarith only [e]
  have h142 : a 142 = 353 := by
    have e := hrec 1 35
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h35, h70] at e
    linarith only [e]
  have h143 : a 143 = 15 := by
    have e := hrec 0 71
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h71] at e
    linarith only [e]
  have h144 : a 144 = 1657 := by
    have e := hrec 4 4
    norm_num [Finset.sum_range_succ, (show Nat.choose 5 0 = 1 from rfl), (show Nat.choose 5 1 = 5 from rfl), (show Nat.choose 5 2 = 10 from rfl), (show Nat.choose 5 3 = 10 from rfl), (show Nat.choose 5 4 = 5 from rfl), h4, h8, h16, h32, h64] at e
    linarith only [e]
  have h145 : a 145 = 505 := by
    have e := hrec 0 72
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h72] at e
    linarith only [e]
  have h146 : a 146 = 1155 := by
    have e := hrec 1 36
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h36, h72] at e
    linarith only [e]
  have h147 : a 147 = 145 := by
    have e := hrec 0 73
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h73] at e
    linarith only [e]
  have h148 : a 148 = 1987 := by
    have e := hrec 2 18
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h18, h36, h72] at e
    linarith only [e]
  have h149 : a 149 = 327 := by
    have e := hrec 0 74
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h74] at e
    linarith only [e]
  have h150 : a 150 = 691 := by
    have e := hrec 1 37
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h37, h74] at e
    linarith only [e]
  have h151 : a 151 = 37 := by
    have e := hrec 0 75
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h75] at e
    linarith only [e]
  have h152 : a 152 = 3045 := by
    have e := hrec 3 9
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h9, h18, h36, h72] at e
    linarith only [e]
  have h153 : a 153 = 553 := by
    have e := hrec 0 76
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h76] at e
    linarith only [e]
  have h154 : a 154 = 1187 := by
    have e := hrec 1 38
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h38, h76] at e
    linarith only [e]
  have h155 : a 155 = 81 := by
    have e := hrec 0 77
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h77] at e
    linarith only [e]
  have h156 : a 156 = 1909 := by
    have e := hrec 2 19
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h19, h38, h76] at e
    linarith only [e]
  have h157 : a 157 = 169 := by
    have e := hrec 0 78
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h78] at e
    linarith only [e]
  have h158 : a 158 = 345 := by
    have e := hrec 1 39
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h39, h78] at e
    linarith only [e]
  have h159 : a 159 = 7 := by
    have e := hrec 0 79
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h79] at e
    linarith only [e]
  have h160 : a 160 = 2597 := by
    have e := hrec 5 2
    norm_num [Finset.sum_range_succ, (show Nat.choose 6 0 = 1 from rfl), (show Nat.choose 6 1 = 6 from rfl), (show Nat.choose 6 2 = 15 from rfl), (show Nat.choose 6 3 = 20 from rfl), (show Nat.choose 6 4 = 15 from rfl), (show Nat.choose 6 5 = 6 from rfl), h2, h4, h8, h16, h32, h64] at e
    linarith only [e]
  have h161 : a 161 = 813 := by
    have e := hrec 0 80
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h80] at e
    linarith only [e]
  have h162 : a 162 = 1871 := by
    have e := hrec 1 40
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h40, h80] at e
    linarith only [e]
  have h163 : a 163 = 245 := by
    have e := hrec 0 81
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h81] at e
    linarith only [e]
  have h164 : a 164 = 3243 := by
    have e := hrec 2 20
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h20, h40, h80] at e
    linarith only [e]
  have h165 : a 165 = 559 := by
    have e := hrec 0 82
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h82] at e
    linarith only [e]
  have h166 : a 166 = 1187 := by
    have e := hrec 1 41
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h41, h82] at e
    linarith only [e]
  have h167 : a 167 = 69 := by
    have e := hrec 0 83
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h83] at e
    linarith only [e]
  have h168 : a 168 = 5015 := by
    have e := hrec 3 10
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h10, h20, h40, h80] at e
    linarith only [e]
  have h169 : a 169 = 959 := by
    have e := hrec 0 84
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h84] at e
    linarith only [e]
  have h170 : a 170 = 2073 := by
    have e := hrec 1 42
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h42, h84] at e
    linarith only [e]
  have h171 : a 171 = 155 := by
    have e := hrec 0 85
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h85] at e
    linarith only [e]
  have h172 : a 172 = 3359 := by
    have e := hrec 2 21
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h21, h42, h84] at e
    linarith only [e]
  have h173 : a 173 = 327 := by
    have e := hrec 0 86
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h86] at e
    linarith only [e]
  have h174 : a 174 = 671 := by
    have e := hrec 1 43
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h43, h86] at e
    linarith only [e]
  have h175 : a 175 = 17 := by
    have e := hrec 0 87
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h87] at e
    linarith only [e]
  have h176 : a 176 = 7293 := by
    have e := hrec 4 5
    norm_num [Finset.sum_range_succ, (show Nat.choose 5 0 = 1 from rfl), (show Nat.choose 5 1 = 5 from rfl), (show Nat.choose 5 2 = 10 from rfl), (show Nat.choose 5 3 = 10 from rfl), (show Nat.choose 5 4 = 5 from rfl), h5, h10, h20, h40, h80] at e
    linarith only [e]
  have h177 : a 177 = 1465 := by
    have e := hrec 0 88
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h88] at e
    linarith only [e]
  have h178 : a 178 = 3191 := by
    have e := hrec 1 44
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h44, h88] at e
    linarith only [e]
  have h179 : a 179 = 261 := by
    have e := hrec 0 89
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h89] at e
    linarith only [e]
  have h180 : a 180 = 5215 := by
    have e := hrec 2 22
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h22, h44, h88] at e
    linarith only [e]
  have h181 : a 181 = 559 := by
    have e := hrec 0 90
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h90] at e
    linarith only [e]
  have h182 : a 182 = 1155 := by
    have e := hrec 1 45
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h45, h90] at e
    linarith only [e]
  have h183 : a 183 = 37 := by
    have e := hrec 0 91
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h91] at e
    linarith only [e]
  have h184 : a 184 = 7577 := by
    have e := hrec 3 11
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h11, h22, h44, h88] at e
    linarith only [e]
  have h185 : a 185 = 897 := by
    have e := hrec 0 92
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h92] at e
    linarith only [e]
  have h186 : a 186 = 1871 := by
    have e := hrec 1 46
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h46, h92] at e
    linarith only [e]
  have h187 : a 187 = 77 := by
    have e := hrec 0 93
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h93] at e
    linarith only [e]
  have h188 : a 188 = 2925 := by
    have e := hrec 2 23
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h23, h46, h92] at e
    linarith only [e]
  have h189 : a 189 = 157 := by
    have e := hrec 0 94
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h94] at e
    linarith only [e]
  have h190 : a 190 = 317 := by
    have e := hrec 1 47
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h47, h94] at e
    linarith only [e]
  have h191 : a 191 = 3 := by
    have e := hrec 0 95
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h95] at e
    linarith only [e]
  have h192 : a 192 = 3991 := by
    have e := hrec 6 1
    norm_num [Finset.sum_range_succ, (show Nat.choose 7 0 = 1 from rfl), (show Nat.choose 7 1 = 7 from rfl), (show Nat.choose 7 2 = 21 from rfl), (show Nat.choose 7 3 = 35 from rfl), (show Nat.choose 7 4 = 35 from rfl), (show Nat.choose 7 5 = 21 from rfl), (show Nat.choose 7 6 = 7 from rfl), h1, h2, h4, h8, h16, h32, h64] at e
    linarith only [e]
  have h193 : a 193 = 1267 := by
    have e := hrec 0 96
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h96] at e
    linarith only [e]
  have h194 : a 194 = 2925 := by
    have e := hrec 1 48
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h48, h96] at e
    linarith only [e]
  have h195 : a 195 = 391 := by
    have e := hrec 0 97
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h97] at e
    linarith only [e]
  have h196 : a 196 = 5089 := by
    have e := hrec 2 24
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h24, h48, h96] at e
    linarith only [e]
  have h197 : a 197 = 897 := by
    have e := hrec 0 98
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h98] at e
    linarith only [e]
  have h198 : a 198 = 1909 := by
    have e := hrec 1 49
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h49, h98] at e
    linarith only [e]
  have h199 : a 199 = 115 := by
    have e := hrec 0 99
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h99] at e
    linarith only [e]
  have h200 : a 200 = 7905 := by
    have e := hrec 3 12
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h12, h24, h48, h96] at e
    linarith only [e]
  have h201 : a 201 = 1549 := by
    have e := hrec 0 100
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h100] at e
    linarith only [e]
  have h202 : a 202 = 3359 := by
    have e := hrec 1 50
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h50, h100] at e
    linarith only [e]
  have h203 : a 203 = 261 := by
    have e := hrec 0 101
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h101] at e
    linarith only [e]
  have h204 : a 204 = 5461 := by
    have e := hrec 2 25
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h25, h50, h100] at e
    linarith only [e]
  have h205 : a 205 = 553 := by
    have e := hrec 0 102
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h102] at e
    linarith only [e]
  have h206 : a 206 = 1137 := by
    have e := hrec 1 51
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h51, h102] at e
    linarith only [e]
  have h207 : a 207 = 31 := by
    have e := hrec 0 103
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h103] at e
    linarith only [e]
  have h208 : a 208 = 11557 := by
    have e := hrec 4 6
    norm_num [Finset.sum_range_succ, (show Nat.choose 5 0 = 1 from rfl), (show Nat.choose 5 1 = 5 from rfl), (show Nat.choose 5 2 = 10 from rfl), (show Nat.choose 5 3 = 10 from rfl), (show Nat.choose 5 4 = 5 from rfl), h6, h12, h24, h48, h96] at e
    linarith only [e]
  have h209 : a 209 = 2385 := by
    have e := hrec 0 104
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h104] at e
    linarith only [e]
  have h210 : a 210 = 5215 := by
    have e := hrec 1 52
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h52, h104] at e
    linarith only [e]
  have h211 : a 211 = 445 := by
    have e := hrec 0 105
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h105] at e
    linarith only [e]
  have h212 : a 212 = 8559 := by
    have e := hrec 2 26
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h26, h52, h104] at e
    linarith only [e]
  have h213 : a 213 = 959 := by
    have e := hrec 0 106
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h106] at e
    linarith only [e]
  have h214 : a 214 = 1987 := by
    have e := hrec 1 53
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h53, h106] at e
    linarith only [e]
  have h215 : a 215 = 69 := by
    have e := hrec 0 107
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h107] at e
    linarith only [e]
  have h216 : a 216 = 12493 := by
    have e := hrec 3 13
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h13, h26, h52, h104] at e
    linarith only [e]
  have h217 : a 217 = 1549 := by
    have e := hrec 0 108
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h108] at e
    linarith only [e]
  have h218 : a 218 = 3243 := by
    have e := hrec 1 54
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h54, h108] at e
    linarith only [e]
  have h219 : a 219 = 145 := by
    have e := hrec 0 109
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h109] at e
    linarith only [e]
  have h220 : a 220 = 5089 := by
    have e := hrec 2 27
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h27, h54, h108] at e
    linarith only [e]
  have h221 : a 221 = 297 := by
    have e := hrec 0 110
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h110] at e
    linarith only [e]
  have h222 : a 222 = 601 := by
    have e := hrec 1 55
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h55, h110] at e
    linarith only [e]
  have h223 : a 223 = 7 := by
    have e := hrec 0 111
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h111] at e
    linarith only [e]
  have h224 : a 224 = 16275 := by
    have e := hrec 5 3
    norm_num [Finset.sum_range_succ, (show Nat.choose 6 0 = 1 from rfl), (show Nat.choose 6 1 = 6 from rfl), (show Nat.choose 6 2 = 15 from rfl), (show Nat.choose 6 3 = 20 from rfl), (show Nat.choose 6 4 = 15 from rfl), (show Nat.choose 6 5 = 6 from rfl), h3, h6, h12, h24, h48, h96] at e
    linarith only [e]
  have h225 : a 225 = 3451 := by
    have e := hrec 0 112
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h112] at e
    linarith only [e]
  have h226 : a 226 = 7577 := by
    have e := hrec 1 56
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h56, h112] at e
    linarith only [e]
  have h227 : a 227 = 675 := by
    have e := hrec 0 113
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h113] at e
    linarith only [e]
  have h228 : a 228 = 12493 := by
    have e := hrec 2 28
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h28, h56, h112] at e
    linarith only [e]
  have h229 : a 229 = 1465 := by
    have e := hrec 0 114
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h114] at e
    linarith only [e]
  have h230 : a 230 = 3045 := by
    have e := hrec 1 57
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h57, h114] at e
    linarith only [e]
  have h231 : a 231 = 115 := by
    have e := hrec 0 115
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h115] at e
    linarith only [e]
  have h232 : a 232 = 18329 := by
    have e := hrec 3 14
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h14, h28, h56, h112] at e
    linarith only [e]
  have h233 : a 233 = 2385 := by
    have e := hrec 0 116
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h116] at e
    linarith only [e]
  have h234 : a 234 = 5015 := by
    have e := hrec 1 58
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h58, h116] at e
    linarith only [e]
  have h235 : a 235 = 245 := by
    have e := hrec 0 117
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h117] at e
    linarith only [e]
  have h236 : a 236 = 7905 := by
    have e := hrec 2 29
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h29, h58, h116] at e
    linarith only [e]
  have h237 : a 237 = 505 := by
    have e := hrec 0 118
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h118] at e
    linarith only [e]
  have h238 : a 238 = 1025 := by
    have e := hrec 1 59
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h59, h118] at e
    linarith only [e]
  have h239 : a 239 = 15 := by
    have e := hrec 0 119
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h119] at e
    linarith only [e]
  have h240 : a 240 = 25231 := by
    have e := hrec 4 7
    norm_num [Finset.sum_range_succ, (show Nat.choose 5 0 = 1 from rfl), (show Nat.choose 5 1 = 5 from rfl), (show Nat.choose 5 2 = 10 from rfl), (show Nat.choose 5 3 = 10 from rfl), (show Nat.choose 5 4 = 5 from rfl), h7, h14, h28, h56, h112] at e
    linarith only [e]
  have h241 : a 241 = 3451 := by
    have e := hrec 0 120
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h120] at e
    linarith only [e]
  have h242 : a 242 = 7293 := by
    have e := hrec 1 60
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h60, h120] at e
    linarith only [e]
  have h243 : a 243 = 391 := by
    have e := hrec 0 121
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h121] at e
    linarith only [e]
  have h244 : a 244 = 11557 := by
    have e := hrec 2 30
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h30, h60, h120] at e
    linarith only [e]
  have h245 : a 245 = 813 := by
    have e := hrec 0 122
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h122] at e
    linarith only [e]
  have h246 : a 246 = 1657 := by
    have e := hrec 1 61
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h61, h122] at e
    linarith only [e]
  have h247 : a 247 = 31 := by
    have e := hrec 0 123
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h123] at e
    linarith only [e]
  have h248 : a 248 = 16275 := by
    have e := hrec 3 15
    norm_num [Finset.sum_range_succ, (show Nat.choose 4 0 = 1 from rfl), (show Nat.choose 4 1 = 4 from rfl), (show Nat.choose 4 2 = 6 from rfl), (show Nat.choose 4 3 = 4 from rfl), h15, h30, h60, h120] at e
    linarith only [e]
  have h249 : a 249 = 1267 := by
    have e := hrec 0 124
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h124] at e
    linarith only [e]
  have h250 : a 250 = 2597 := by
    have e := hrec 1 62
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h62, h124] at e
    linarith only [e]
  have h251 : a 251 = 63 := by
    have e := hrec 0 125
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h125] at e
    linarith only [e]
  have h252 : a 252 = 3991 := by
    have e := hrec 2 31
    norm_num [Finset.sum_range_succ, (show Nat.choose 3 0 = 1 from rfl), (show Nat.choose 3 1 = 3 from rfl), (show Nat.choose 3 2 = 3 from rfl), h31, h62, h124] at e
    linarith only [e]
  have h253 : a 253 = 127 := by
    have e := hrec 0 126
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h126] at e
    linarith only [e]
  have h254 : a 254 = 255 := by
    have e := hrec 1 63
    norm_num [Finset.sum_range_succ, (show Nat.choose 2 0 = 1 from rfl), (show Nat.choose 2 1 = 2 from rfl), h63, h126] at e
    linarith only [e]
  have h255 : a 255 = 1 := by
    have e := hrec 0 127
    norm_num [Finset.sum_range_succ, (show Nat.choose 1 0 = 1 from rfl), h127] at e
    linarith only [e]
  intro n hn
  interval_cases n <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255] <;> decide +kernel
