import Std
set_option maxHeartbeats 5000000
namespace CutCertificates

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width4_3_7_13 (v : Nat → Int)
    (h0 : v 0 + v 2 = 0) -- (3, 3, 13)
    (h1 : v 2 + v 13 = 0) -- (3, 9, 13)
    (h2 : v 0 + v 13 = 0) -- (1, 7, 13)
    : v 0 = 0 := by
  omega
#print axioms width4_3_7_13

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width4_3_7_13_14 (v : Nat → Int)
    (h0 : v 0 + v 1 = 0) -- (3, 3, 13, 14)
    (h1 : v 1 + v 9 = 0) -- (3, 10, 13, 14)
    (h2 : v 0 + v 9 = 0) -- (2, 7, 13, 14)
    : v 0 = 0 := by
  omega
#print axioms width4_3_7_13_14

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width5_3_5_10_20 (v : Nat → Int)
    (h0 : v 0 + v 31 = 0) -- (1, 5, 10, 20)
    (h1 : v 30 + v 31 = 0) -- (5, 9, 10, 16)
    (h2 : v 30 + v 35 = 0) -- (5, 8, 10, 18)
    (h3 : v 35 + v 38 = 0) -- (4, 5, 10, 18)
    (h4 : v 0 + v 38 = 0) -- (2, 5, 10, 20)
    : v 0 = 0 := by
  omega
#print axioms width5_3_5_10_20

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width5_3_7_24 (v : Nat → Int)
    (h0 : v 0 + v 6 = 0) -- (1, 7, 24)
    (h1 : v 6 + v 12 = 0) -- (4, 7, 24)
    (h2 : v 0 + v 12 = 0) -- (2, 7, 24)
    : v 0 = 0 := by
  omega
#print axioms width5_3_7_24

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width5_3_12_23 (v : Nat → Int)
    (h0 : v 0 + v 54 = 0) -- (1, 12, 23)
    (h1 : v 54 + v 57 = 0) -- (12, 16, 23)
    (h2 : v 0 + v 57 = 0) -- (2, 12, 23)
    : v 0 = 0 := by
  omega
#print axioms width5_3_12_23

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width5_3_13_21 (v : Nat → Int)
    (h0 : v 1 + v 4 + v 7 + v 10 = 0) -- (3, 5, 25)
    (h1 : v 10 + v 54 = 0) -- (4, 19, 25)
    (h2 : v 4 + v 54 = 0) -- (3, 20, 25)
    (h3 : v 7 + v 38 = 0) -- (4, 11, 25)
    (h4 : v 1 + v 38 = 0) -- (3, 12, 25)
    (h5 : v 0 + v 4 + v 19 + v 32 = 0) -- (3, 9, 21)
    (h6 : v 32 + v 56 = 0) -- (8, 19, 21)
    (h7 : v 4 + v 56 = 0) -- (3, 21, 24)
    (h8 : v 14 + v 19 = 0) -- (6, 9, 21)
    (h9 : v 0 + v 14 = 0) -- (2, 13, 21)
    (h10 : v 0 + v 1 + v 26 + v 40 = 0) -- (3, 13, 17)
    (h11 : v 34 + v 40 = 0) -- (10, 13, 17)
    (h12 : v 1 + v 34 = 0) -- (2, 13, 25)
    (h13 : v 14 + v 26 = 0) -- (6, 13, 17)
    : v 0 = 0 := by
  omega
#print axioms width5_3_13_21

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width5_3_13_22 (v : Nat → Int)
    (h0 : v 0 + v 48 = 0) -- (1, 13, 22)
    (h1 : v 40 + v 48 = 0) -- (9, 17, 22)
    (h2 : v 6 + v 40 = 0) -- (1, 11, 22)
    (h3 : v 6 + v 35 = 0) -- (5, 10, 22)
    (h4 : v 0 + v 35 = 0) -- (2, 13, 22)
    : v 0 = 0 := by
  omega
#print axioms width5_3_13_22

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width5_3_13_23 (v : Nat → Int)
    (h0 : v 0 + v 5 = 0) -- (3, 13, 22)
    (h1 : v 2 + v 5 = 0) -- (3, 14, 22)
    (h2 : v 0 + v 2 = 0) -- (3, 12, 23)
    : v 0 = 0 := by
  omega
#print axioms width5_3_13_23

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width5_3_13_28 (v : Nat → Int)
    (h0 : v 0 + v 2 = 0) -- (3, 5, 28)
    (h1 : v 2 + v 4 = 0) -- (3, 17, 28)
    (h2 : v 0 + v 4 = 0) -- (3, 9, 28)
    : v 0 = 0 := by
  omega
#print axioms width5_3_13_28

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width5_7_15_27 (v : Nat → Int)
    (h0 : v 0 + v 13 = 0) -- (5, 15, 27)
    (h1 : v 13 + v 19 = 0) -- (12, 15, 27)
    (h2 : v 0 + v 19 = 0) -- (6, 15, 27)
    : v 0 = 0 := by
  omega
#print axioms width5_7_15_27

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width5_7_15_27_29 (v : Nat → Int)
    (h0 : v 0 + v 3 = 0) -- (7, 7, 27, 29)
    (h1 : v 3 + v 30 = 0) -- (7, 21, 27, 29)
    (h2 : v 0 + v 30 = 0) -- (5, 15, 27, 29)
    : v 0 = 0 := by
  omega
#print axioms width5_7_15_27_29

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width6_7_25_43 (v : Nat → Int)
    (h0 : v 181 + v 190 + v 322 = 0) -- (19, 37, 56)
    (h1 : v 214 + v 322 = 0) -- (5, 51, 56)
    (h2 : v 192 + v 214 = 0) -- (21, 24, 51)
    (h3 : v 6 + v 192 = 0) -- (5, 26, 51)
    (h4 : v 168 + v 190 = 0) -- (19, 24, 53)
    (h5 : v 61 + v 181 = 0) -- (3, 37, 57)
    (h6 : v 14 + v 168 = 0) -- (3, 28, 53)
    (h7 : v 39 + v 61 = 0) -- (5, 11, 57)
    (h8 : v 39 + v 55 + v 199 = 0) -- (11, 21, 56)
    (h9 : v 91 + v 199 = 0) -- (5, 27, 56)
    (h10 : v 89 + v 91 = 0) -- (13, 27, 40)
    (h11 : v 9 + v 89 = 0) -- (5, 27, 42)
    (h12 : v 53 + v 55 = 0) -- (11, 29, 40)
    (h13 : v 17 + v 53 = 0) -- (3, 29, 44)
    (h14 : v 3 + v 14 = 0) -- (7, 24, 53)
    (h15 : v 36 + v 45 + v 149 = 0) -- (11, 21, 38)
    (h16 : v 24 + v 29 + v 336 = 0) -- (7, 41, 50)
    (h17 : v 65 + v 336 = 0) -- (9, 39, 50)
    (h18 : v 40 + v 65 = 0) -- (11, 18, 39)
    (h19 : v 36 + v 40 = 0) -- (11, 20, 39)
    (h20 : v 4 + v 29 = 0) -- (7, 18, 43)
    (h21 : v 2 + v 24 = 0) -- (7, 9, 51)
    (h22 : v 2 + v 6 = 0) -- (7, 24, 51)
    (h23 : v 0 + v 4 = 0) -- (7, 24, 43)
    (h24 : v 3 + v 19 + v 243 = 0) -- (7, 25, 52)
    (h25 : v 83 + v 243 = 0) -- (9, 23, 52)
    (h26 : v 81 + v 83 = 0) -- (13, 23, 36)
    (h27 : v 45 + v 81 = 0) -- (9, 23, 38)
    (h28 : v 17 + v 19 = 0) -- (7, 29, 36)
    (h29 : v 145 + v 149 = 0) -- (15, 17, 38)
    (h30 : v 0 + v 9 + v 158 = 0) -- (7, 25, 42)
    (h31 : v 147 + v 158 = 0) -- (15, 17, 42)
    (h32 : v 145 + v 147 = 0) -- (15, 19, 34)
    (h33 : v 61 + v 69 + v 317 = 0) -- (11, 37, 56)
    (h34 : v 105 + v 317 = 0) -- (5, 43, 56)
    (h35 : v 84 + v 105 = 0) -- (13, 24, 43)
    (h36 : v 4 + v 84 = 0) -- (5, 26, 43)
    (h37 : v 48 + v 69 = 0) -- (11, 24, 45)
    (h38 : v 12 + v 48 = 0) -- (3, 28, 45)
    (h39 : v 1 + v 12 = 0) -- (7, 24, 45)
    (h40 : v 25 + v 33 + v 337 = 0) -- (7, 41, 52)
    (h41 : v 101 + v 337 = 0) -- (9, 39, 52)
    (h42 : v 76 + v 101 = 0) -- (13, 20, 39)
    (h43 : v 40 + v 76 = 0) -- (9, 22, 39)
    (h44 : v 12 + v 33 = 0) -- (7, 20, 45)
    (h45 : v 3 + v 25 = 0) -- (7, 9, 53)
    (h46 : v 2 + v 11 + v 242 = 0) -- (7, 25, 50)
    (h47 : v 47 + v 242 = 0) -- (9, 23, 50)
    (h48 : v 45 + v 47 = 0) -- (11, 23, 34)
    (h49 : v 1 + v 17 + v 159 = 0) -- (7, 25, 44)
    (h50 : v 151 + v 159 = 0) -- (15, 17, 44)
    (h51 : v 149 + v 151 = 0) -- (15, 21, 36)
    (h52 : v 9 + v 11 = 0) -- (7, 27, 34)
    : v 0 = 0 := by
  omega
#print axioms width6_7_25_43

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width6_7_27_43 (v : Nat → Int)
    (h0 : v 0 + v 20 = 0) -- (5, 27, 43)
    (h1 : v 20 + v 29 = 0) -- (12, 27, 43)
    (h2 : v 0 + v 29 = 0) -- (6, 27, 43)
    : v 0 = 0 := by
  omega
#print axioms width6_7_27_43

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width6_7_27_45 (v : Nat → Int)
    (h0 : v 0 + v 163 = 0) -- (7, 25, 45)
    (h1 : v 18 + v 163 = 0) -- (9, 23, 45)
    (h2 : v 18 + v 55 = 0) -- (10, 23, 45)
    (h3 : v 55 + v 59 = 0) -- (14, 19, 45)
    (h4 : v 0 + v 59 = 0) -- (6, 27, 45)
    : v 0 = 0 := by
  omega
#print axioms width6_7_27_45

-- Columns are sorted placements indexed from zero. Each comment is a residual multiset.
theorem width6_7_27_60 (v : Nat → Int)
    (h0 : v 0 + v 107 = 0) -- (7, 25, 60)
    (h1 : v 107 + v 126 = 0) -- (25, 38, 60)
    (h2 : v 0 + v 126 = 0) -- (6, 27, 60)
    : v 0 = 0 := by
  omega
#print axioms width6_7_27_60

end CutCertificates
