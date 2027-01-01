/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.ApproximationPullback
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback

/-! # Metric errors of the actual composition of spatial chart maps -/
noncomputable section
open Set Function Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.CheegerGromovCompactness
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X Y : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
    {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [CompleteSpace F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J ∞ W] [T2Space W]
    [SigmaCompactSpace W]
variable {A : Set X} {ε : ℝ} {p : ℕ} {Φ : PartialDiffeomorph I I X Y ∞}
    {g : SmoothRiemannianMetric I X} {h : SmoothRiemannianMetric I Y}

/-- Error control in the closed reference metric, pulled to the chart core by
its actual smooth embedding. The target metric uses the derivative of the
composition with the closed-to-steady comparison. -/
theorem MapMetricApproximationOn.metricDerivNorm_comp_localPull
    (D : MapMetricApproximationOn A ε p Φ g h) (hsrc : A ⊆ Φ.source)
    (f : W → X) (hf : IsLocalDiffeomorph J I ∞ f) (hinj : Injective f)
    (hA : ∀ x, f x ∈ A) (hc : IsLocalDiffeomorph J I ∞ (Φ ∘ f))
    (j : ℕ) (hj : j ≤ p) (z : W) :
    let B := localPullMetric g f hf
    metricDerivNorm j (localPullMetric h (Φ ∘ f) hc) B B z ≤ ε := by
  intro B
  let V := hf.image
  let e : W ≃ₘ⟮J,I⟯ V := diffeomorphOntoImage f hf hinj
  have hv : (V : Set X) ⊆ A := by rintro _ ⟨x,rfl⟩; exact hA x
  have hV := hv.trans hsrc
  have hd (x : W) : mfderiv J I e x = mfderiv J I f x := by
    calc
      _ = mfderiv J I ((Subtype.val : V → X) ∘ e) x := by
        rw [mfderiv_comp x (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
          (e.contMDiff.mdifferentiableAt (by decide)),mfderiv_subtype_val]
        rfl
      _ = _ := rfl
  have hbase : B = Diffeomorph.pullbackMetricCross (g.restrictOpen V) e := by
    ext x v w
    rw [localPullMetric_inner,Diffeomorph.pullbackMetricCross_inner,
      SmoothRiemannianMetric.restrictOpen_inner,hd]
    rfl
  have htarg : localPullMetric h (Φ ∘ f) hc =
      Diffeomorph.pullbackMetricCross (PartialDiffeomorph.pullbackMetricOn Φ V hV h) e := by
    ext x v w
    rw [localPullMetric_inner,Diffeomorph.pullbackMetricCross_inner,
      PartialDiffeomorph.pullbackMetricOn_inner,hd]
    rw [mfderiv_comp x ((Φ.isLocalDiffeomorphAt I I ∞ (hsrc (hA x))).mdifferentiableAt (by simp))
      (hf.mdifferentiable (by decide) x)]
    rfl
  rw [htarg,hbase]
  exact D.metricDerivNorm_chart_pullback V hv hV e j hj z

end DifferentialGeometry.CheegerGromovCompactness
