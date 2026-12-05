module

public import FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.Checker
public import FivePointEnergy.Tasks.G4.Task_G4_4.RegionalExponent

/-! Generated upper-triangle cover for the lower slice. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Certificate

open FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent.Certificate (Box)

def numericBox (i : Fin 10) : Box :=
  ![⟨13, 57 / 4, 43 / 64, 43 / 64, 12 / 64⟩,
    ⟨13, 57 / 4, 43 / 64, 55 / 64, 9 / 64⟩,
    ⟨13, 57 / 4, 56 / 64, 56 / 64, 8 / 64⟩,
    ⟨13, 57 / 4, 52 / 64, 58 / 64, 4 / 64⟩,
    ⟨13, 57 / 4, 52 / 64, 55 / 64, 2 / 64⟩,
    ⟨13, 57 / 4, 52 / 64, 62 / 64, 2 / 64⟩,
    ⟨13, 57 / 4, 54 / 64, 62 / 64, 2 / 64⟩,
    ⟨13, 57 / 4, 52 / 64, 57 / 64, 1 / 64⟩,
    ⟨13, 57 / 4, 54 / 64, 55 / 64, 1 / 64⟩,
    ⟨13, 57 / 4, 55 / 64, 57 / 64, 1 / 64⟩] i

inductive Tile where
  | critical
  | regional (i : Fin 4)
  | numeric (i : Fin 10)

def Tile.box : Tile → Box
  | .critical => ⟨13, 57 / 4, 55 / 64, 55 / 64, 1 / 64⟩
  | .regional i => ⟨13, 57 / 4, RegionalExponent.xLo i, RegionalExponent.yLo i, 1 / 64⟩
  | .numeric i => numericBox i

def cellTile (i j : Fin 21) : Tile :=
  let representatives : Array (Array Tile) := #[
    #[.numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1],
    #[.critical, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1],
    #[.critical, .critical, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1],
    #[.critical, .critical, .critical, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1],
    #[.critical, .critical, .critical, .critical, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1],
    #[.critical, .critical, .critical, .critical, .critical, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 0, .numeric 0, .numeric 0, .numeric 0, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1, .numeric 1],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 0, .numeric 0, .numeric 0, .numeric 4, .numeric 4, .numeric 7, .numeric 3, .numeric 3, .numeric 3, .numeric 3, .numeric 5, .numeric 5],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 0, .numeric 0, .numeric 4, .numeric 4, .regional 3, .numeric 3, .numeric 3, .numeric 3, .numeric 3, .numeric 5, .numeric 5],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 0, .numeric 8, .regional 0, .regional 2, .numeric 3, .numeric 3, .numeric 3, .numeric 3, .numeric 6, .numeric 6],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .regional 1, .numeric 9, .numeric 3, .numeric 3, .numeric 3, .numeric 3, .numeric 6, .numeric 6],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 2, .numeric 2, .numeric 2, .numeric 2, .numeric 2, .numeric 2, .numeric 2, .numeric 2],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 2, .numeric 2, .numeric 2, .numeric 2, .numeric 2, .numeric 2, .numeric 2],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 2, .numeric 2, .numeric 2, .numeric 2, .numeric 2, .numeric 2],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 2, .numeric 2, .numeric 2, .numeric 2, .numeric 2],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 2, .numeric 2, .numeric 2, .numeric 2],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 2, .numeric 2, .numeric 2],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 2, .numeric 2],
    #[.critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .critical, .numeric 2]
  ]
  (representatives.getD i.val #[]).getD j.val .critical

end FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent.Certificate
