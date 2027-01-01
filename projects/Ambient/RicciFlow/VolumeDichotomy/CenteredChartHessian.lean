/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredPotentialExtraction
import RicciFlow.VolumeDichotomy.CenteredLimitMetricEvaluation

/-! # Actual centered Hessians vanish on the same fixed chart -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Every actual Hessian component tends to zero on the fixed smaller slab. -/
theorem CenteredSmoothFlowChart.centered_hessian_tendsto_zero
    (hn : normalizedGradientRicciSoliton g f) {x : ℕ → M} {m h r R : ℝ} (hm : 0 < m)
    (hfloor : ∀ n, m ≤ metricScalarAt g (x n)) (hh : 0 < h) (hsmall : h < m / 4)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
      (-h) h (by linarith) r R)
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    {s : ℝ} (hs : s ∈ Icc (-(h / 2)) (h / 2)) (y : c.domain.M)
    (v w : TangentSpace 𝓘(ℝ, E) y) :
    Tendsto (fun n => hessFun (c.rowMetric hn n s) (c.rowPotential hn n s) y v w)
      atTop (𝓝 0) := by
  have hsc : s ∈ Icc (-h) h := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc := c.metricConvergence hsc
  obtain ⟨C,hC⟩ := centeredLimit_abs_bound (centeredLimit_inner_tendsto _ _ _ hc y
    (fun _ => v) (fun _ => w) v w tendsto_const_nhds tendsto_const_nhds)
  obtain ⟨D,hD⟩ := centeredLimit_abs_bound (centeredLimit_ricci_tendsto _ _ _ hc y
    (fun _ => v) (fun _ => w) v w tendsto_const_nhds tendsto_const_nhds)
  exact centeredLimit_pullback_hessian_zero hn
    (fun n => metricScalarAt g (x (c.seq n))) (fun n => f (x (c.seq n))) (fun _ => s)
    hm (L := h / 2) (by linarith) (fun n => hfloor (c.seq n))
    (fun _ => abs_le.mpr hs) (fun _ => by linarith [hs.2])
    c.chartMap c.localDiffeo y v w
    (hf.comp c.seq_strict.tendsto_atTop) (hq.comp c.seq_strict.tendsto_atTop) hC hD

end RicciFlow.VolumeDichotomy
