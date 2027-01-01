/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RegularSublevelDirichletExtension
import RicciFlow.MeasureTheory.Function.LpZeroExtensionAdjoint
import RicciFlow.MeasureTheory.Function.LpPositivity

/-!
# L² restriction and positive transport for regular sublevels

The adjoint of the actual ambient zero-extension isometry is restriction of
representatives. Both maps preserve the nonnegative cone. These laws connect
ambient forcing to the original Dirichlet variational resolvent on each domain.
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


/-- The adjoint of ambient L² zero extension is restriction along the sublevel inclusion. -/
theorem coeFn_sublevelL2ZeroExtend_adjoint [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : SigmaCompactSpace (SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    (((sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.adjoint F) :
      SublevelSpace f a → ℝ) =ᵐ[
        riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)]
      (F : M → ℝ) ∘ Subtype.val := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : SigmaCompactSpace (SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)
  have hclosed : IsClosed (sublevel f a) := isClosed_le hf.continuous continuous_const
  have he : MeasurableEmbedding (Subtype.val : SublevelSpace f a → M) :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding (mα := borel (SublevelSpace f a))
  have hmp : MeasurePreserving (Subtype.val : SublevelSpace f a → M) ν
      (μ.restrict {x | f x < a}) :=
    ⟨he.measurable, map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt I g f a hf hreg⟩
  let e := he.lpEquiv (𝕜 := ℝ) (E := ℝ) (p := 2) hmp
  have hs : MeasurableSet {x | f x < a} :=
    (isOpen_lt hf.continuous continuous_const).measurableSet
  let Z := Lp.zeroExtendₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (μ := μ) hs
  have hE : (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap =
      Z.toContinuousLinearMap.comp
        (e.symm : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 (μ.restrict {x | f x < a})) := rfl
  have hAD : (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.adjoint F =
      e (Z.toContinuousLinearMap.adjoint F) := by
    rw [hE, ContinuousLinearMap.adjoint_comp, e.symm.adjoint_eq_symm]
    rfl
  rw [hAD]
  have hco := he.coeFn_lpEquiv (𝕜 := ℝ) hmp (Z.toContinuousLinearMap.adjoint F)
  have hres := Lp.coeFn_zeroExtend_adjoint hs F
  have hmap : (Z.toContinuousLinearMap.adjoint F : M → ℝ) =ᵐ[Measure.map Subtype.val ν] F := by
    simpa only [hmp.map_eq] using hres
  have hcomp := he.ae_map_iff.mp hmap
  exact hco.trans hcomp

/-- Restriction to a regular sublevel preserves almost-everywhere nonnegativity. -/
theorem sublevelL2ZeroExtend_adjoint_nonneg [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ F x) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : SigmaCompactSpace (SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    ∀ᵐ x ∂riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg),
      0 ≤ (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap.adjoint F x := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : SigmaCompactSpace (SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  let ν := riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)
  have hclosed : IsClosed (sublevel f a) := isClosed_le hf.continuous continuous_const
  have he : MeasurableEmbedding (Subtype.val : SublevelSpace f a → M) :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding (mα := borel (SublevelSpace f a))
  have hmap : ∀ᵐ x ∂Measure.map (Subtype.val : SublevelSpace f a → M) ν, 0 ≤ F x := by
    rw [map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt I g f a hf hreg]
    exact ae_restrict_of_ae hF
  have hpull := he.ae_map_iff.mp hmap
  filter_upwards [coeFn_sublevelL2ZeroExtend_adjoint I f a hf hreg g F, hpull]
    with x hx hpx
  exact hx.symm ▸ hpx

/-- Ambient L² zero extension preserves almost-everywhere nonnegativity. -/
theorem sublevelL2ZeroExtend_nonneg [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : SigmaCompactSpace (SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    ∀ u : Lp ℝ 2
      (riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg)),
      (∀ᵐ x ∂riemannianVolumeMeasure J (SublevelSpace f a) (sublevelMetric I g f a hf hreg),
        0 ≤ u x) →
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ sublevelL2ZeroExtend I f a hf hreg g u x := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : SigmaCompactSpace (SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  intro u hu
  let E := sublevelL2ZeroExtend I f a hf hreg g
  apply L2.ae_nonneg_of_inner_nonneg
  intro F hF
  change 0 ≤ inner ℝ (E.toContinuousLinearMap u) F
  rw [← E.toContinuousLinearMap.adjoint_inner_right]
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hu, sublevelL2ZeroExtend_adjoint_nonneg I f a hf hreg g F hF]
    with x hux hFx
  change 0 ≤ (E.toContinuousLinearMap.adjoint F) x * u x
  exact mul_nonneg hFx hux

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
