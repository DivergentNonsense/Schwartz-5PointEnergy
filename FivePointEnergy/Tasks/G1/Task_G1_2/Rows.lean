module

public import FivePointEnergy.Tasks.G1.Task_G1_2.Cells

/-! # G1-2: the coefficient rows

Each row lists `⟨a₀, a₁, b₀, b₁, c₀⟩` for `(a₀ + a₁ s) + (b₀ + b₁ s)(2/3)^{s/2} + c₀(1/2)^{s/2}`.
For a row `(r₀, …, r₄)` of `Case.inverseRows`, taken against
`rhs s = (2^{-s/2}, 3^{-s/2}, 4^{-s/2}, s 2^{-s/2}, s 3^{-s/2})`, the entry is
`⟨r₀, r₃, r₁, r₄, r₂⟩`. The last Case 1 row is `11 P_s(4)` after the same factorization.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G1.Task_G1_2.Cells

def lowA1 : Row := ⟨792, -54, 1152, -288, -1944⟩
def lowA2 : Row := ⟨-1254, 87, -96, 376, 1350⟩
def lowA3 : Row := ⟨528, -39, -312, -98, -216⟩
def lowP4 : Row := ⟨-2112, 219, 1664, 288, 459⟩
def middleA1 : Row := ⟨88440, -4254, 503040, -65728, -591480⟩
def middleA2 : Row := ⟨-77586, 2361, -249648, 65896, 327234⟩
def middleA3 : Row := ⟨41808, -2430, -19440, -9076, -22368⟩
def middleA4 : Row := ⟨-402, 33, 264, 68, 138⟩
def highA1 : Row := ⟨982890, -52629, 116040, -267128, -1098930⟩
def highA2 : Row := ⟨-91254, 3483, -240672, 68208, 331926⟩
def highA3 : Row := ⟨35778, -1935, -15480, -8056, -20298⟩
def highA4 : Row := ⟨-402, 33, 264, 68, 138⟩

def lowRows : List Row := [lowA1, lowA2, lowA3]
def p4Rows : List Row := [lowP4]
def middleRows : List Row := [middleA1, middleA2, middleA3, middleA4]
def highRows : List Row := [highA1, highA2, highA3, highA4]

end FivePointEnergy.Tasks.G1.Task_G1_2.Cells
