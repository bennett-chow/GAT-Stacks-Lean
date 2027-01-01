/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.OfMetricDerivNorm
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic

/-! # Intrinsic metric estimates after restricting and composing comparison embeddings -/

noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X Y : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  {A : Set X} {ε : ℝ} {p : ℕ} {Φ : PartialDiffeomorph I I X Y ∞}
  {g : SmoothRiemannianMetric I X} {h : SmoothRiemannianMetric I Y}

/-- Intrinsic error of the true metric pullback on any open region of the comparison set. -/
theorem MapMetricApproximationOn.metricDerivNorm_pullbackMetricOn
    (D : MapMetricApproximationOn A ε p Φ g h) (V : TopologicalSpace.Opens X)
    (hV : (V : Set X) ⊆ A) (hsrc : (V : Set X) ⊆ Φ.source)
    (j : ℕ) (hj : j ≤ p) (y : V) :
    metricDerivNorm j (PartialDiffeomorph.pullbackMetricOn Φ V hsrc h)
      (g.restrictOpen V) (g.restrictOpen V) y ≤ ε := by
  let G := PartialDiffeomorph.pullbackMetricOn Φ V hsrc h
  have he : metricTensorField G = restrictOpen0S (I := I) 2 (V := V) D.pullback := by
    ext x v
    exact (PartialDiffeomorph.pullbackMetricOn_inner Φ V hsrc h x (v 0) (v 1)).trans
      (D.pullback_apply (x : X) (hV x.2) v).symm
  cases j with
  | zero =>
    rw [← metricTensorErrorNorm_eq_metricDerivNorm_zero]
    change metricTensorErrorNorm (metricTensorField G) (g.restrictOpen V) y ≤ ε
    rw [he]
    apply le_trans _ (D.c0_small (y : X) (hV y.2))
    apply le_of_eq
    unfold metricTensorErrorNorm
    exact congrArg Real.sqrt (normSq0S_restrictOpen_apply g V 2 y _)
  | succ k =>
    change metricDerivNorm (k+1) G (g.restrictOpen V) (g.restrictOpen V) y ≤ ε
    rw [← tensor02CovDerivNormWith_metricTensorField_eq_metricDerivNorm G _ (k+1) (by omega),
      he,tensor02CovDerivNormWith_restrictOpen0S]
    exact D.cov_deriv_small (k+1) (by omega) hj (y : X) (hV y.2)

variable {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J ∞ W] [T2Space W]
  [SigmaCompactSpace W]

/-- Composing a positively regular chart with a physical comparison preserves its
intrinsic error in the pulled-back stage metric, without coordinate derivative constants. -/
theorem MapMetricApproximationOn.metricDerivNorm_chart_pullback
    (D : MapMetricApproximationOn A ε p Φ g h) (V : TopologicalSpace.Opens X)
    (hV : (V : Set X) ⊆ A) (hsrc : (V : Set X) ⊆ Φ.source) (e : W ≃ₘ⟮J, I⟯ V)
    (j : ℕ) (hj : j ≤ p) (z : W) :
    let B := Diffeomorph.pullbackMetricCross (g.restrictOpen V) e
    metricDerivNorm j
      (Diffeomorph.pullbackMetricCross (PartialDiffeomorph.pullbackMetricOn Φ V hsrc h) e)
      B B z ≤ ε := by
  intro B
  exact (metricDerivNorm_pullbackCross _ _ _ e j z).trans_le
    (D.metricDerivNorm_pullbackMetricOn V hV hsrc j hj (e z))

end DifferentialGeometry.CheegerGromovCompactness
