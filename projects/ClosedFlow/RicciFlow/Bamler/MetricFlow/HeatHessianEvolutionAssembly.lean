/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatHessianEvolutionIdentity
import RicciFlow.Bamler.MetricFlow.HeatHessianEvolutionStatement
import RicciFlow.Bamler.MetricFlow.HeatHessianJointSmooth
import RicciFlow.Geometry.Operator.Hessian.LaplacianCommutatorProof

/-! # Lemma 9.15(b) at order two, unconditionally

The commutator `Δ∇²f - ∇²Δf` (`hessianLaplacianCommutator`) closes the exact evolution identity
of `|∇²u|²`, hence `HessianEvolutionStatement`; with joint smoothness (`hessianJointSmooth`) this
gives the interior order-two model `StdParabolicInteriorModelAt 2`.
-/

set_option autoImplicit false
universe u uE
namespace Bamler.StdParabolic

/-- **The exact evolution identity of `|∇²u|²` under Ricci flow.** -/
theorem hessianEvolutionIdentity : HessianEvolutionIdentityStatement.{u, uE} :=
  hessianEvolutionIdentity_of_commutator
    RicciFlow.Geometry.HessianEvolution.hessianLaplacianCommutator

/-- **The evolution inequality of `|∇²u|²` under Ricci flow.** -/
theorem hessianEvolution : HessianEvolutionStatement.{u, uE} :=
  hessianEvolutionStatement_of_identity hessianEvolutionIdentity

/-- **The interior Lemma 9.15(b) at order two.** -/
theorem stdParabolicInteriorModelAt_two : StdParabolicInteriorModelAt.{u, uE} 2 :=
  stdParabolicInteriorModelAt_two_of_identity hessianJointSmooth hessianEvolutionIdentity

end Bamler.StdParabolic
