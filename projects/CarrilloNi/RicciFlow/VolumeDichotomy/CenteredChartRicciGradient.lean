/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LocalSignRicciGradient
import RicciFlow.VolumeDichotomy.LocalSignCommonGradient
import RicciFlow.VolumeDichotomy.CenteredSpacetimeValues
import DifferentialGeometry.Bundle.PartialMfderiv.Interior
import DifferentialGeometry.Bundle.PartialMfderiv.Composition

/-! # Vanishing of the Ricci tensor in the centered-gradient direction -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace CenteredSmoothFlowChart

variable [NeZero (Module.finrank ℝ E)]
variable (hn : normalizedGradientRicciSoliton g f) {x : ℕ → M}
  {m h r R : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
  (hh : 0 < h) (hsmall : h < m / 4)
  (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
    (-h) h (by linarith) r R)

private theorem scalarDifferential_bound {s : ℝ} (hs : s ∈ Icc (-(h / 2)) (h / 2))
    (y : c.domain.M) (w : TangentSpace 𝓘(ℝ, E) y) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      |mvfderiv 𝓘(ℝ, E) (fun z => metricScalarAt (c.rowMetric hn n s) z) y w| ≤ C := by
  let z := extChartAt 𝓘(ℝ, E) y y
  let J := Icc (-(h / 2)) (h / 2)
  have hJI : J ⊆ Icc (-h) h := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hz := (extChartAt 𝓘(ℝ, E) y).map_source (mem_extChartAt_source (I := 𝓘(ℝ, E)) y)
  let u (g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.domain.M) :=
    fun a => metricScalarAt g' ((extChartAt 𝓘(ℝ, E) y).symm a)
  let g' := c.flow.base.metric s
  obtain ⟨N,hN⟩ := uniform_metricScalar_jets_of_metric_convergence_on_closed_interval
    c.flow c.solution (a := -h) (c := -(h / 2)) (b := h) (by linarith) (by linarith)
    Subset.rfl Subset.rfl (c.rowMetric hn) c.domain.metric (J := J) isCompact_Icc
    (fun t ht => ⟨ht.1, (hJI ht).2⟩)
    (fun K hk j ε hε => eventually_atTop.mp ((c.convergence K hk j ε hε).mono
      fun n hn' t ht => hn' t (hJI ht))) y (K := {z}) isCompact_singleton
    (singleton_subset_iff.mpr hz) 1 1 zero_lt_one
  refine ⟨(1 + ‖iteratedFDeriv ℝ 1 (u g') z‖) * ‖w‖, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn'
  let gn := c.rowMetric hn n s
  have hd : ‖iteratedFDeriv ℝ 1 (u gn) z - iteratedFDeriv ℝ 1 (u g') z‖ ≤ 1 :=
    hN n hn' s hs z (mem_singleton z)
  have hb := norm_le_norm_add_norm_sub' (iteratedFDeriv ℝ 1 (u gn) z) (iteratedFDeriv ℝ 1 (u g') z)
  rw [mvfderiv_eq_fderiv_of_isInteriorPoint BoundarylessManifold.isInteriorPoint
    ((metricScalar_smooth gn).mdifferentiableAt (by simp))]
  change ‖(fderiv ℝ (u gn) z) w‖ ≤ _
  apply ((fderiv ℝ (u gn) z).le_opNorm w).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
  rw [← norm_iteratedFDeriv_one]
  linarith

include hsmall in
/-- In every actual flow chart the Ricci component along the centered gradient tends to zero.
The small coefficient comes from the soliton differential-scalar identity and the scalar
curvature differential is bounded by the first scalar jet of the converging metrics. -/
theorem centered_ricci_gradient_tendsto_zero
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    {s : ℝ} (hs : s ∈ Icc (-(h / 2)) (h / 2)) (y : c.domain.M)
    (w : TangentSpace 𝓘(ℝ, E) y) :
    Tendsto (fun n => ricciTensor (c.rowMetric hn n s) y
      (gradFun (c.rowMetric hn n s) (c.rowPotential hn n s) y) w) atTop (𝓝 0) := by
  let Q := fun n => metricScalarAt g (x (c.seq n))
  let F := fun n => f (x (c.seq n))
  have hF : Tendsto F atTop atTop := hf.comp c.seq_strict.tendsto_atTop
  have hQ : ∀ n, m ≤ Q n := fun n => hfloor (c.seq n)
  have hQp : ∀ n, 0 < Q n := fun n => hm.trans_le (hQ n)
  have ha := centeredLimit_sqrt_scale_rate (Eventually.of_forall hQp)
    (hF.eventually (eventually_gt_atTop 0)) (hq.comp c.seq_strict.tendsto_atTop)
  have hb := (centeredLimit_denominator_rates hm (Eventually.of_forall hQ) hF).2
  have ht := (ha.sub (hb.const_mul s)).div_const 2
  simp only [mul_zero, sub_zero, zero_div] at ht
  obtain ⟨C,hC⟩ := c.scalarDifferential_bound hn hm hfloor hh hs y w
  apply (centeredLimit_bounded_mul_zero hC ht).congr'
  apply Eventually.of_forall
  intro n
  let G := localSignScaledMetric hn (Q n) (hQp n) s
  let P := localSignCenteredPotential hn (Q n) (F n) s
  let φ := c.chartMap n
  let hφ := c.localDiffeo n
  let I := 𝓘(ℝ, E)
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => metricScalarAt G z) (φ y) :=
    (metricScalar_smooth G).mdifferentiableAt (by simp)
  have hsc : (fun z => metricScalarAt (c.rowMetric hn n s) z) =
      (fun z => metricScalarAt G z) ∘ φ := funext fun z => metricScalarAt_localPull _ _ _ z
  have hid := localSign_centered_Ricci_identity hn (hQp n) (show s < Q n by linarith [hs.2,hQ n])
    (F n) (φ y) (mfderiv I I φ y w)
  have hgr : mfderiv I I φ y (gradFun (c.rowMetric hn n s) (c.rowPotential hn n s) y) =
      gradFun G P (φ y) := by
    rw [← gradient_eq_gradFun, ← gradient_eq_gradFun]
    change mfderiv I I φ y (gradientFun (localPullMetric G φ hφ) ((P : M → ℝ) ∘ φ) y) = _
    rw [gradientFun_localPull _ φ hφ _ y (P.contMDiff.mdifferentiableAt (by simp)),
      ← hφ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  change mvfderiv I (fun z => metricScalarAt (c.rowMetric hn n s) z) y w *
    ((Q n / Real.sqrt (Q n * F n) - s * (Real.sqrt (Q n * F n))⁻¹) / 2) =
    ricciTensor (localPullMetric G φ hφ) y
      (gradFun (c.rowMetric hn n s) (c.rowPotential hn n s) y) w
  rw [hsc, hd.mvfderiv_comp_apply (hφ.contMDiff.mdifferentiableAt (by simp)),
    ricciTensor_localPullMetric, hgr]
  change _ = ricciTensor (localSignScaledMetric hn (Q n) (hQp n) s) (φ y)
    (gradFun (localSignScaledMetric hn (Q n) (hQp n) s)
      (localSignCenteredPotential hn (Q n) (F n) s) (φ y))
    (mfderiv I I φ y w)
  rw [hid]
  ring

end CenteredSmoothFlowChart
end RicciFlow.VolumeDichotomy

