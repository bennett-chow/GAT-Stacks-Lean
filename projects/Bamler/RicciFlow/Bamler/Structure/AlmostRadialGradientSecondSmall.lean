/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialGradientSecond
import RicciFlow.Bamler.Structure.AlmostRadialGradientSecondParameters

/-! # Small second radial-gradient moment in full splitting dimension

The second-gradient smallness step in Bamler III after `eq_int_chi_X_small`.
The threshold depends only on tangent dimension and the target band parameter.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In full splitting dimension, the second moment of the actual radial gradient
is epsilon-small with its homogeneous quartic radius degree. -/
theorem IsStrongSplittingMap.almostRadial_gradient_energy_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialGradientSecondThreshold (Module.finrank ℝ E) ε) :
    let F := fun t => ∫ x,
      normGradSqFun (S.base.metric t) (almostRadialPotential S.base.metric K T r p y t) x
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 4 := by
  have hspec := almostRadialGradientSecondThreshold_spec (Module.finrank ℝ E) hε.1
  have hacc := almostRadialGradientSecondAccuracy_spec (Module.finrank ℝ E) hε.1
  have hb := hy.almostRadial_gradient_energy_interpolation_bound hss hst hS hK hg ha hTb
    hflow hε hacc.2.1 hacc.2.2.1 hacc.1 (hsmall.trans hspec.2.1)
      (hsmall.trans hspec.2.2)
  refine ⟨hb.1, hb.2.trans ?_⟩
  simpa only [almostRadialGradientFourthBound] using
    mul_le_mul_of_nonneg_right hacc.2.2.2 (pow_nonneg hss.radius_pos.le 4)

end RicciFlow.Bamler.Structure
