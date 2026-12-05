module

public import FivePointEnergy.Tasks.G2.Task_G2_3.TaylorEnergy
public import FivePointEnergy.Tasks.G2.Task_G2_3.JetCertificates

/-! Soundness of the degree-six centre derivative evaluator after replaying the coefficient tables. -/

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2

public theorem taylorEnergyQ_eq (a : LocalPotential) {m : ℕ} (I : Fin m → Fin 7) :
    taylorEnergyQ a I = centerEnergyQ a I :=
  taylorEnergyQ_eq_of_realizes realizesNorthPower realizesPairPower a I

end FivePointEnergy.Tasks.G2.Task_G2_3
