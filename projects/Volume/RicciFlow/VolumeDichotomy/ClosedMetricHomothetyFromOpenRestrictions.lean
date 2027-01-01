/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.PullbackScaling
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Topology.Manifold.OpenTarget

/-! # Metric homothety of a diffeomorphism from its open restrictions -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- A common metric scale on open restrictions that cover the source determines the
global pullback metric. Each restricted map must agree with the given diffeomorphism
in the ambient target. -/
theorem pullback_metric_homothety_of_open_restrictions
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (D : M ≃ₘ⟮I, J⟯ N) (c : ℝ) (hc : 0 < c)
    (localScale : ∀ x : M, ∃ (U : Opens M) (W : Opens N) (d : U ≃ₘ⟮I, J⟯ W),
      x ∈ U ∧ (∀ y : U, (d y).val = D y.val) ∧
        Diffeomorph.pullbackMetricCross (h.restrictOpen W) d =
          scaleMetric c hc (g.restrictOpen U)) :
    Diffeomorph.pullbackMetricCross h D = scaleMetric c hc g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  obtain ⟨U,W,d,hx,agree,scale⟩ := localScale x
  let y : U := ⟨x,hx⟩
  have same : (Subtype.val : W → N) ∘ d = fun z : U => D z.val := funext agree
  have derivative (u : TangentSpace I y) : (mfderiv I J d y u : F) = mfderiv I J D x u := by
    calc
      _ = mfderiv I J ((Subtype.val : W → N) ∘ d) y u := by
        rw [DifferentialGeometry.Topology.mfderiv_subtypeVal_comp]
        rfl
      _ = _ := by
        rw [same,DifferentialGeometry.mfderiv_restrict_open]
        rfl
  have innerEq := congrArg (fun m : SmoothRiemannianMetric I U => m.inner y v w) scale
  change (h.inner (d y).val (mfderiv I J d y v) (mfderiv I J d y w)) =
    c * g.inner x v w at innerEq
  rw [Diffeomorph.pullbackMetricCross_inner,scaleMetric_inner]
  calc
    _ = h.inner (d y).val (mfderiv I J D x v) (mfderiv I J D x w) :=
      congrArg (fun z : N => h.inner z (mfderiv I J D x v : F) (mfderiv I J D x w : F))
        (agree y).symm
    _ = h.inner (d y).val (mfderiv I J d y v) (mfderiv I J d y w) :=
      congrArg₂ (fun a b : F => h.inner (d y).val a b) (derivative v).symm (derivative w).symm
    _ = _ := innerEq

end RicciFlow.VolumeDichotomy
