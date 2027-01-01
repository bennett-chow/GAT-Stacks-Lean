/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatHessianEvolution
import RicciFlow.Bamler.Structure.StdParabolicInteriorOrderThree

/-!
# `HessianEvolutionStatement` from the exact evolution identity

The child `HessianEvolutionStatement` of the interior Lemma 9.15(b) at orders two and three,
`□ |∇²u|² ≤ -2 |∇³u|² + 4 |Rm| |∇²u|²` with the dimension-free constant `4`, follows from the
exact identity `□ |∇²u|² = -2 |∇³u|² + 4 Σ R_{kijl} h_{kl} h_{ij}`
(`HessianEvolutionIdentityStatement`) and Cauchy-Schwarz (`abs_hessRmPairing_le`).

* `hessianEvolutionStatement_of_identity`: the reduction.
* `stdParabolicInteriorModelAt_two_of_identity`, `stdParabolicInteriorModelAt_three_of_identity`:
  the interior Lemma 9.15(b) at orders two and three with the identity in place of the
  inequality.
-/

open DifferentialGeometry
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.StdParabolic

universe u uE

/-- **Child (the evolution identity of `|∇²u|²`).** On every manifold modelled on a
finite-dimensional inner product space, for every Ricci flow and every solution `u` of the heat
equation, `∂_t |∇²u|² = Δ|∇²u|² - 2 |∇³u|² + 4 Σ R_{kijl} h_{kl} h_{ij}`, `h = ∇²u`, at every
time regular for both. -/
def HessianEvolutionIdentityStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M], HessianEvolutionIdentityOn 𝓘(ℝ, E) M

/-- The exact evolution identity implies `HessianEvolutionStatement`. -/
theorem hessianEvolutionStatement_of_identity
    (hId : HessianEvolutionIdentityStatement.{u, uE}) : HessianEvolutionStatement.{u, uE} :=
  fun E _ _ _ M _ _ _ _ _ => hessianEvolutionOn_of_identity (hId E M)

/-- **The interior Lemma 9.15(b) at order two** from joint smoothness and the exact evolution
identity of `|∇²u|²`. -/
theorem stdParabolicInteriorModelAt_two_of_identity (hJ : HessianJointSmoothStatement.{u, uE})
    (hId : HessianEvolutionIdentityStatement.{u, uE}) : StdParabolicInteriorModelAt.{u, uE} 2 :=
  stdParabolicInteriorModelAt_two_of hJ (hessianEvolutionStatement_of_identity hId)

/-- **The interior Lemma 9.15(b) at order three** from joint smoothness, the exact evolution
identity of `|∇²u|²` and the third-order child. -/
theorem stdParabolicInteriorModelAt_three_of_identity (hJ : HessianJointSmoothStatement.{u, uE})
    (hId : HessianEvolutionIdentityStatement.{u, uE}) (h3 : ThirdOrderHeatStatement.{u, uE}) :
    StdParabolicInteriorModelAt.{u, uE} 3 :=
  stdParabolicInteriorModelAt_three_of hJ (hessianEvolutionStatement_of_identity hId) h3

end Bamler.StdParabolic
