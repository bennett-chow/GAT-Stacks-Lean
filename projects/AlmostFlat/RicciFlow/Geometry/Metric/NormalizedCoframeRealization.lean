/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.WeakCoframeRealization
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Normalized complete coframe realization in the original coefficient norm

The actual original diameter bound and the fixed exp(1) quadratic comparison
produce coframe-metric diameter at most two. The same actual C1 identity,
complete inverse fields, bracket, and common local model are retained.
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

/-- A compact weak Lie coframe with normalized original diameter and the
fixed exp(1) metric comparison gives the same complete smooth realization
with actual coframe-metric diameter at most two, in the original norm. -/
theorem exists_normalized_smooth_complete_realization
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
    (hmetric : ∀ x v, ‖omega x v‖ ^ 2 ≤ Real.exp 1 * gOld.inner x v v)
    (hdiam : ∀ x y, riemannianEDistOf gOld x y ≤ ENNReal.ofReal 1) :
    ∃ f : M → PartialDiffeomorph I 𝓘(ℝ, L) M L 1,
    ∃ hp : ∀ p, p ∈ (f p).source,
      let _ := chartedSpaceOfOpenCover (fun p => (f p).toOpenPartialHomeomorph)
        (fun p => ⟨p, hp p⟩)
      ∃ hsm : IsManifold 𝓘(ℝ, L) ∞ M,
      let _ := hsm
      ∃ omegaNew : ∀ x : M, TangentSpace 𝓘(ℝ, L) x ≃L[ℝ] L,
      ∃ hcoframe : ContMDiff 𝓘(ℝ, L) ((𝓘(ℝ, L)).prod 𝓘(ℝ, L →L[ℝ] L)) ∞
        (fun x => (⟨x, (omegaNew x).toContinuousLinearMap⟩ : Bundle.TotalSpace (L →L[ℝ] L)
          (fun x => TangentSpace 𝓘(ℝ, L) x →L[ℝ] L))),
        ContMDiff I 𝓘(ℝ, L) 1 (id : M → M) ∧
        (∀ x y, riemannianEDistOf (SmoothRiemannianMetric.ofCoframe omegaNew hcoframe)
          x y ≤ ENNReal.ofReal 2) ∧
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
  obtain ⟨f, hp, hreal⟩ := exists_smooth_complete_metric_realization
    gOld B hskew hjac omega homega hweak (Real.exp_pos 1) hmetric
  refine ⟨f, hp, ?_⟩
  let cover (x : M) : ∃ p, x ∈ (f p).source := ⟨x, hp x⟩
  let _ := chartedSpaceOfOpenCover (fun p => (f p).toOpenPartialHomeomorph) cover
  obtain ⟨hsm, hrest⟩ := hreal
  let _ := hsm
  obtain ⟨omegaNew, gNew, hinner, hid, hdist, hsmooth, hbracket, hcomplete, hrel, hcharts⟩ := hrest
  have hcoframe := contMDiff_coframe_of_inverse_fields omegaNew hsmooth
  have hg : gNew = SmoothRiemannianMetric.ofCoframe omegaNew hcoframe := by
    apply SmoothRiemannianMetric.ext_inner
    exact hinner
  refine ⟨hsm, omegaNew, hcoframe, hid, ?_, hsmooth, hbracket, hcomplete, hrel, hcharts⟩
  intro x y
  rw [← hg]
  have hsqrt : Real.sqrt (Real.exp 1) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · linarith [Real.exp_one_lt_three]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.exp 1)) * riemannianEDistOf gOld x y := hdist x y
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.exp 1)) * ENNReal.ofReal 1 :=
      by gcongr; exact hdiam x y
    _ ≤ ENNReal.ofReal 2 := by
      simpa only [ENNReal.ofReal_one, mul_one] using ENNReal.ofReal_le_ofReal hsqrt

end ContinuousLinearMap
