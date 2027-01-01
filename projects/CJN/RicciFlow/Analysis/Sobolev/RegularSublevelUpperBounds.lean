/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RegularSublevelDirichletRestriction
import RicciFlow.MeasureTheory.Function.LpUpperBounds

/-!
# Upper bounds under actual regular-sublevel restriction and zero extension

The adjoint restriction and ambient zero-extension isometry preserve the stated
constant bounds, using their exact representative and measure-transport laws.
-/
noncomputable section
open Manifold Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
local notation "J" => modelWithCornersEuclideanHalfSpace (m + 1)


open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.WithBoundary
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (SublevelSpace f a) := borel (SublevelSpace f a)
private local instance : BorelSpace (SublevelSpace f a) := ⟨rfl⟩



theorem sublevelL2ZeroExtend_adjoint_le_const [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (c : ℝ) (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≤ c) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : SigmaCompactSpace (SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    ∀ᵐ x ∂riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg),
      (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.adjoint F x ≤ c := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : SigmaCompactSpace (SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  let ν := riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)
  have hclosed : IsClosed (sublevel f a) := isClosed_le hf.continuous continuous_const
  have he : MeasurableEmbedding (Subtype.val : SublevelSpace f a → M) :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding (mα := borel (SublevelSpace f a))
  have hmap : ∀ᵐ x ∂Measure.map (Subtype.val : SublevelSpace f a → M) ν, F x ≤ c := by
    rw [map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt I g f a hf hreg]
    exact ae_restrict_of_ae hF
  have hpull := he.ae_map_iff.mp hmap
  filter_upwards [coeFn_sublevelL2ZeroExtend_adjoint I f a hf hreg g F, hpull]
    with x hx hpx
  exact hx.symm ▸ hpx

theorem sublevelL2ZeroExtend_le_const [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 ≤ c) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : SigmaCompactSpace (SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    ∀ u : Lp ℝ 2
      (riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)),
      (∀ᵐ x ∂riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg),
        u x ≤ c) →
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, sublevelL2ZeroExtend I f a hf hreg g u x ≤ c := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : SigmaCompactSpace (SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  intro u hu
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)
  have hclosed : IsClosed (sublevel f a) := isClosed_le hf.continuous continuous_const
  have he : MeasurableEmbedding (Subtype.val : SublevelSpace f a → M) :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding (mα := borel (SublevelSpace f a))
  have hmp : MeasurePreserving (Subtype.val : SublevelSpace f a → M) ν
      (μ.restrict {x | f x < a}) :=
    ⟨he.measurable, map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt I g f a hf hreg⟩
  change ∀ᵐ x ∂μ, Lp.zeroExtend
    (isOpen_lt hf.continuous continuous_const).measurableSet
      ((he.lpEquiv (𝕜 := ℝ) hmp).symm u) x ≤ c
  exact Lp.zeroExtend_ae_le_const _ c hc _
    (he.lpEquiv_symm_ae_le_const hmp c u hu)

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
