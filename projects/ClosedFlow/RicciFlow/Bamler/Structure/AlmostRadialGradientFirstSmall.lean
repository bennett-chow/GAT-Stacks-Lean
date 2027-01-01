/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialGradientFirst
import RicciFlow.Bamler.Structure.AlmostRadialGradientFirstParameters

/-! # Small first radial-gradient moment in full splitting dimension

The first-gradient smallness step in Bamler III after `eq_int_chi_X_small`.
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

/-- In full splitting dimension, the first moment of the actual radial gradient
is epsilon-small with its homogeneous cubic radius degree. -/
theorem IsStrongSplittingMap.almostRadial_gradient_l1_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialGradientFirstThreshold (Module.finrank ℝ E) ε) :
    let F := fun t => ∫ x, Real.sqrt
      (normGradSqFun (S.base.metric t) (almostRadialPotential S.base.metric K T r p y t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 3 := by
  have hspec := almostRadialGradientFirstThreshold_spec (Module.finrank ℝ E) hε.1
  have hγ0 : 0 < ε / 4 := div_pos hε.1 (by norm_num)
  have hγε : ε / 4 ≤ ε := by linarith only [hε.1]
  have hb := hy.almostRadial_gradient_l1_quantitative_bound hss hst hS hK hg ha hTb hflow
    hε hγ0 hγε (hsmall.trans hspec.2.1) (hsmall.trans hspec.2.2.1)
  have hsqrt : Real.sqrt (2 : ℝ) ≤ 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hhalf := mul_le_mul_of_nonneg_right hsqrt hγ0.le
  have he := hspec.2.2.2 δ ⟨hss.epsilon_pos, hsmall⟩
  have hcoef : Real.sqrt 2 * (ε / 4) +
      almostRadialGradientFirstError (Module.finrank ℝ E) ε δ ≤ ε := by
    linarith only [hhalf, he]
  refine ⟨hb.1, hb.2.trans ?_⟩
  simpa only [almostRadialGradientFirstError] using
    mul_le_mul_of_nonneg_right hcoef (pow_nonneg hss.radius_pos.le 3)

end RicciFlow.Bamler.Structure
