/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredSpacetimeValues
import RicciFlow.VolumeDichotomy.CenteredLimitBounds

/-! # Actual centered gradient length on the fixed two-sided chart -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Actual gradient lengths tend to one at every fixed spacetime point whose
terminal centered values stay bounded. -/
theorem CenteredSmoothFlowChart.centered_gradient_sq_tendsto_one
    (hn : normalizedGradientRicciSoliton g f) {x : ℕ → M} {m h r R : ℝ} (hm : 0 < m)
    (hfloor : ∀ n, m ≤ metricScalarAt g (x n)) (hh : 0 < h) (hsmall : h < m / 4)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
      (-h) h (by linarith) r R)
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (y : c.domain.M) {K : ℝ} (hK : ∀ᶠ n in atTop, |c.rowPotential hn n 0 y| ≤ K)
    {s : ℝ} (hs : s ∈ Icc (-(h / 2)) (h / 2)) :
    Tendsto (fun n => normGradSqFun (c.rowMetric hn n s) (c.rowPotential hn n s) y)
      atTop (𝓝 1) := by
  let Q := fun n => metricScalarAt g (x (c.seq n))
  let F := fun n => f (x (c.seq n))
  have hF := hf.comp c.seq_strict.tendsto_atTop
  have hqF := hq.comp c.seq_strict.tendsto_atTop
  have hFp := hF.eventually (eventually_gt_atTop 0)
  have hb := (c.centered_bounds_on_worldline hn hm hfloor hh hsmall hf hq y hK).mono
    fun n hn => hn s hs
  have hratio := centeredLimit_canonical_potential_ratio_one hn Q F (fun _ => s)
    (fun n => c.chartMap n y) hm (fun n => hfloor (c.seq n)) hFp hF hb
    (Eventually.of_forall fun _ => abs_le.mpr hs)
  obtain ⟨C,hC⟩ := c.exists_scalar_bound_on_worldline hh y
  have hg := centeredLimit_canonical_gradient_sq_one hn Q F (fun _ => s)
    (fun n => c.chartMap n y) hm (L := h / 2) (by linarith)
    (fun n => hfloor (c.seq n)) hFp (fun _ => abs_le.mpr hs)
    (fun _ => by linarith [hs.2]) hqF hratio (hC.mono fun n hn => (le_abs_self _).trans (hn s hs))
  apply hg.congr'
  exact Eventually.of_forall fun n => by
    change _ = normGradSqFun (localPullMetric _ (c.chartMap n) (c.localDiffeo n))
      ((localSignCenteredPotential hn (Q n) (F n) s : M → ℝ) ∘ c.chartMap n) y
    rw [normGradSqFun_localPull _ (c.chartMap n) (c.localDiffeo n) _ y
      ((localSignCenteredPotential hn (Q n) (F n) s).contMDiff.mdifferentiableAt (by simp))]

end RicciFlow.VolumeDichotomy
