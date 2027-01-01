/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.Geometry.Operator.LocalGradientCutoff
import RicciFlow.Geometry.Metric.CompleteFlowDisplacement
import RicciFlow.Geometry.Measure.CompleteFlowVolume
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Tactic

/-! Constructing actual locally volume-preserving flows from a harmonic function. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Analysis.ODE Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem divergence_eq_laplacian_of_eq_near
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : M → ℝ) (x : M) (hnear : ∀ᶠ y in 𝓝 x, X y = gradFun g f y) :
    divergence (LeviCivita g) X x = laplacian (LeviCivita g) g f x := by
  have heq : (fun y => (⟨y, X y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
      (fun y => (⟨y, gradFun g f y⟩ : TangentBundle I M)) := by
    filter_upwards [hnear] with y hy
    rw [hy]
  have hd := X.contMDiff.mdifferentiableAt (x := x) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hcov := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hd (hd.congr_of_eventuallyEq heq.symm) Filter.univ_mem hnear
  change LinearMap.trace ℝ (TangentSpace I x) ((LeviCivita g) X x).toLinearMap = _
  rw [hcov]
  rfl

/-- A bounded harmonic gradient on a neighborhood of a compact metric ball
has an actual complete smooth cutoff. Its canonical flow preserves volume
on every smaller ball for every time allowed by the actual speed bound. -/
theorem exists_volume_preserving_harmonic_gradient_cutoff
    (g : SmoothRiemannianMetric I M) (o : M) {r C : ℝ} {U : Set M}
    (hK : IsCompact (riemannianClosedBallOf g o r)) (hU : IsOpen U)
    (hKU : riemannianClosedBallOf g o r ⊆ U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (hΔ : ∀ x ∈ U, laplacian (LeviCivita g) g f x = 0)
    (hC : 0 ≤ C)
    (hgrad : ∀ x ∈ U, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ C) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ∃ hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X,
        HasCompactSupport (X : ∀ x, TangentSpace I x) ∧
        tsupport (X : ∀ x, TangentSpace I x) ⊆ U ∧
        (∀ x ∈ riemannianClosedBallOf g o r, ∀ᶠ y in 𝓝 x, X y = gradFun g f y) ∧
        (∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ C) ∧
        ∀ (ρ : ℝ), 0 ≤ ρ → ∀ t : ℝ, ρ + C * |t| ≤ r →
          letI : MeasurableSpace M := borel M
          MeasurePreserving (curveAtDiffeomorph X X.contMDiff hc t)
            ((riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o ρ))
            ((riemannianVolumeMeasure I M g).restrict
              ((curveAtDiffeomorph X X.contMDiff hc t) '' riemannianBallOf g o ρ)) := by
  obtain ⟨X, hXc, hXU, hnear, hbound, hc⟩ :=
    exists_complete_bounded_gradient_cutoff g hK hU hKU hf hC hgrad
  refine ⟨X, hc, hXc, hXU, hnear, hbound, ?_⟩
  intro ρ hρ t htime
  apply measurePreserving_curveAt_restrict_of_divergence_zero_on_uIcc g X hc t
    (riemannianBallOf g o ρ)
    ((isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o)
      continuous_const).measurableSet)
  intro x hx s hs
  have hsabs : |s| ≤ |t| := by
    simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hs
  have hdisp : riemannianEDistOf g x (curveAt X hc x s) ≤ ENNReal.ofReal (C * |s|) := by
    simpa only [curveAt_zero, sub_zero] using riemannianEDistOf_curveAt_le g X hc hC hbound x 0 s
  have hstay : curveAt X hc x s ∈ riemannianClosedBallOf g o r := by
    change riemannianEDistOf g o (curveAt X hc x s) ≤ ENNReal.ofReal r
    calc
      _ ≤ riemannianEDistOf g o x + riemannianEDistOf g x (curveAt X hc x s) :=
        riemannianEDistOf_triangle g o x _
      _ ≤ ENNReal.ofReal ρ + ENNReal.ofReal (C * |s|) := add_le_add hx.le hdisp
      _ = ENNReal.ofReal (ρ + C * |s|) := (ENNReal.ofReal_add hρ (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsabs hC)).trans htime)
  rw [divergence_eq_laplacian_of_eq_near g X f _ (hnear _ hstay)]
  exact hΔ _ (hKU hstay)
end DifferentialGeometry
