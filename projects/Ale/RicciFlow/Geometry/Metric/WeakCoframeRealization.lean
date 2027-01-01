/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.BilinearRealizationCharts
import RicciFlow.Geometry.Metric.CoframeMetric
import RicciFlow.Geometry.Metric.MapDistanceScaling
import RicciFlow.Geometry.Manifold.AtlasIdentity

/-! # The actual smooth metric on the weak-coframe realization

The complete smooth realization retains its common local model and receives
the metric defined by that same coframe. The actual C¹ identity transfers the
original quantitative distance bound into the new smooth structure.
-/

noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Analysis.ODE
open scoped Topology ContDiff Manifold ENNReal
namespace ContinuousLinearMap
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [FiniteDimensional ℝ L]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ P H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- The same complete smooth coframe, its common realization charts, and its
actual coframe metric, with the original metric's quantitative distance bound. -/
theorem exists_smooth_complete_metric_realization
    (gOld : SmoothRiemannianMetric I M)
    (B : L →L[ℝ] L →L[ℝ] L)
    (hskew : ∀ u v, B u v = -B v u)
    (hjac : ∀ u v w, B (B u v) w + B (B v w) u + B (B w u) v = 0)
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (homega : ∀ p, ContinuousOn
      (oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p)
      (extChartAt I p).target)
    (hweak : ∀ p,
      let a := oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p
      ∀ u v, ∀ f : P → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ (extChartAt I p).target →
        (∫ y, (fderiv ℝ f y u) • a y v - (fderiv ℝ f y v) • a y u ∂μ) =
          ∫ y, f y • B (a y u) (a y v) ∂μ)
    {Q : ℝ} (hQ : 0 < Q)
    (hmetric : ∀ x v, ‖omega x v‖ ^ 2 ≤ Q * gOld.inner x v v) :
    ∃ f : M → PartialDiffeomorph I 𝓘(ℝ, L) M L 1,
    ∃ hp : ∀ p, p ∈ (f p).source,
      let _ := chartedSpaceOfOpenCover (fun p => (f p).toOpenPartialHomeomorph)
        (fun p => ⟨p, hp p⟩)
      ∃ hsm : IsManifold 𝓘(ℝ, L) ∞ M,
      let _ := hsm
      ∃ omegaNew : ∀ x : M, TangentSpace 𝓘(ℝ, L) x ≃L[ℝ] L,
      ∃ gNew : SmoothRiemannianMetric 𝓘(ℝ, L) M,
        (∀ x v w, gNew.inner x v w = inner ℝ (omegaNew x v) (omegaNew x w)) ∧
        ContMDiff I 𝓘(ℝ, L) 1 (id : M → M) ∧
        (∀ x y, riemannianEDistOf gNew x y ≤
          ENNReal.ofReal (Real.sqrt Q) * riemannianEDistOf gOld x y) ∧
        (∀ v : L, ContMDiff 𝓘(ℝ, L) (𝓘(ℝ, L)).tangent ∞
          (fun x => (⟨x, (omegaNew x).symm v⟩ : TangentBundle 𝓘(ℝ, L) M))) ∧
        (∀ u v : L, ∀ x : M,
          VectorField.mlieBracket 𝓘(ℝ, L) (fun y => (omegaNew y).symm u)
            (fun y => (omegaNew y).symm v) x = (omegaNew x).symm (B u v)) ∧
        (∀ v : L, ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧
          IsMIntegralCurve γ (fun y => (omegaNew y).symm v)) ∧
        (∀ x : M, (omegaNew x).toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, L) (id : M → M) x) = (omega x).toContinuousLinearMap) ∧
        ∃ g : M → PartialDiffeomorph 𝓘(ℝ, L) 𝓘(ℝ, L) M L ∞,
        ∃ theta : L → L →L[ℝ] L,
          (∀ x : M, x ∈ (g x).source) ∧ ContDiff ℝ ∞ theta ∧ theta 0 = 1 ∧
          (∀ i, ∀ y ∈ (g i).target, (theta y).IsInvertible) ∧
          (∀ i, ∀ y ∈ (g i).source,
            (theta (g i y)).comp (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, L) (g i) y) =
              (omegaNew y).toContinuousLinearMap) ∧
          ∀ y a b, fderiv ℝ theta y a b - fderiv ℝ theta y b a +
            B (theta y a) (theta y b) = 0 := by
  obtain ⟨f, hp, hreal⟩ := exists_smooth_complete_realization_with_common_model
    B hskew hjac omega homega hweak
  refine ⟨f, hp, ?_⟩
  let cover (x : M) : ∃ p, x ∈ (f p).source := ⟨x, hp x⟩
  let _ := chartedSpaceOfOpenCover (fun p => (f p).toOpenPartialHomeomorph) cover
  obtain ⟨hsm, hrest⟩ := hreal
  let _ := hsm
  obtain ⟨omegaNew, hsmooth, hbracket, hcomplete, hrel, hcharts⟩ := hrest
  have hcoframe := contMDiff_coframe_of_inverse_fields omegaNew hsmooth
  let gNew := SmoothRiemannianMetric.ofCoframe omegaNew hcoframe
  obtain ⟨e, he, _⟩ := exists_identity_diffeomorph_of_partialDiffeomorph_cover f cover
  have hid : ContMDiff I 𝓘(ℝ, L) 1 (id : M → M) := by
    rw [← he]
    exact e.contMDiff
  refine ⟨hsm, omegaNew, gNew, (fun _ _ _ => rfl), hid, ?_,
    hsmooth, hbracket, hcomplete, hrel, hcharts⟩
  intro x y
  apply RicciFlow.Geometry.Metric.riemannianEDistOf_map_le_sqrt_mul
    gOld gNew hid hQ
  intro z v
  have hh := congrArg (fun T : TangentSpace I z →L[ℝ] L => T v) (hrel z)
  change omegaNew z (mfderiv I 𝓘(ℝ, L) (id : M → M) z v) = omega z v at hh
  change inner ℝ (omegaNew z (mfderiv I 𝓘(ℝ, L) (id : M → M) z v))
    (omegaNew z (mfderiv I 𝓘(ℝ, L) (id : M → M) z v)) ≤ _
  rw [hh, real_inner_self_eq_norm_sq]
  exact hmetric z v

end ContinuousLinearMap
