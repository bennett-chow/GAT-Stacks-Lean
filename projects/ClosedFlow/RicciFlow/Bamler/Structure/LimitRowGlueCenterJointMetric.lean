/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterJointMetricTools

/-! # Transfer of the space-time metrics through the centre-of-mass reparametrizations

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21); Hamilton 1995, §4.

`limitRowGlueCenterJointMetric` proves `LimitRowGlueCenterJointMetricStatement E`. Fix a chart
`c, c'` and a compact `K` in the chart region over `W_α`; let `Q` be its projection to `(σ, z)`.
Choose an open `O ⊇ Q` with compact closure in the chart region over `W_α`, and a `δ`-thickening
of `closure O` still there. For large `k`:

* the joint read `θ_k` of `Θ^α_k` is smooth near `closure O`, `δ/2`-close to `(σ, z) ↦ z` there
  (`reparam_joint_smooth`, `reparam_joint`), and `Ψ_k(σ, z) = Ψ^α_k(σ, θ_k(σ, z))` on
  `closure O` (`lrgcjm_honest`);
* the read `Ψ^α_k` of `ψ^α_k` is smooth near the thickening (`lrgtjc_joint_smooth_near`).

By the chain rule (`spaceCoefficient_eq_comp`) the coordinate metric of `ψ_k` at `(σ, z, v, w)`
is that of `ψ^α_k` at `(σ, θ_k, Dθ_k(0, v), Dθ_k(0, w))`. The convergence of the coordinate
metrics of `ψ^α_k` (`joint_metric` of the atlas) composes with the jets of `θ_k → snd`
(`mapCInf_comp_jointReparamJet`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- The metric-slot map `((σ, z), z', L, (v, w)) ↦ (σ, z', L(0, v), L(0, w))`. -/
def jointMetricSlots {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : (ℝ × V) × V × ((ℝ × V) →L[ℝ] V) × (V × V)) : ℝ × V × V × V :=
  (j.1.1, j.2.1, j.2.2.1 (0, j.2.2.2.1), j.2.2.1 (0, j.2.2.2.2))

/-- The metric-slot map is smooth. -/
theorem contDiff_jointMetricSlots {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ContDiff ℝ ∞ (jointMetricSlots (V := V)) := by
  unfold jointMetricSlots
  refine (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk (ContDiff.prodMk ?_ ?_))
  · exact (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).clm_apply
      (contDiff_const.prodMk
        (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  · exact (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).clm_apply
      (contDiff_const.prodMk
        (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))

/-- The metric slots of the jet of `snd` are the identity. -/
theorem jointMetricSlots_jointReparamJet_snd {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x : ℝ × V × V × V) :
    jointMetricSlots (jointReparamJet Prod.snd x) = x := by
  simp [jointMetricSlots, jointReparamJet, fderiv_snd]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Transfer of the space-time metrics** (`LimitRowGlueCenterJointMetricStatement E`). See
the module docstring. -/
theorem limitRowGlueCenterJointMetric : LimitRowGlueCenterJointMetricStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A D α c c' hc' K hK hKU p
  have hπc : Continuous (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hU₀ : IsOpen (lrstChartRegion₀ c c' (A.dom α)) :=
    isOpen_lrstChartRegion₀ c c' (A.dom_open α)
  have hQ : IsCompact ((fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) '' K) :=
    hK.image hπc
  have hQU : (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) '' K ⊆
      lrstChartRegion₀ c c' (A.dom α) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKU hx
  obtain ⟨O, hO, hQO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hQ hU₀ hQU
  obtain ⟨δ, hδ, hδU⟩ := hOc.exists_cthickening_subset_open hU₀ hOU
  -- the joint reads of the reparametrizations
  set θ : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim) :=
    fun k => lrgcRead (D.reparam α k) c c' with hθdef
  have hθconv : MapCInfConvergenceOnCompacts O θ Prod.snd := fun L hL hLO =>
    D.reparam_joint α c c' hc' L hL (hLO.trans (subset_closure.trans hOU))
  have hθsm : ∀ᶠ k in atTop, ∀ q ∈ closure O, ContDiffAt ℝ ∞ (θ k) q :=
    D.reparam_joint_smooth α c c' hc' (closure O) hOc hOU
  have hθc : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (θ k) O :=
    hθsm.mono fun k hk q hq => (hk q (subset_closure hq)).contDiffWithinAt
  have hθ0 : ∀ᶠ k in atTop, ∀ q ∈ closure O, ‖θ k q - q.2‖ ≤ δ / 2 := by
    obtain ⟨k0, hk0⟩ := D.reparam_joint α c c' hc' (closure O) hOc hOU 0 (δ / 2)
      (by positivity)
    filter_upwards [eventually_ge_atTop k0] with k hk q hq
    have h0 := hk0 k hk 0 le_rfl q hq
    rw [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
    exact h0
  -- the local maps near the thickening, and honesty
  obtain ⟨O', hO', hLO', -, hevA⟩ := lrgtjc_joint_smooth_near A α c hc' hOc.cthickening hδU
  have hhon := lrgcjm_honest D α c c' hOc hOU
  have hac := lrgtjc_rowMetric_eventually_contDiffAt hlt hκ A α c hc' hOc.cthickening hδU
  -- the target region of the jets
  set W : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
    EuclideanSpace ℝ (Fin c.dim)) := {x | (x.1, x.2.1) ∈ thickening δ (closure O)} with hWdef
  have hW : IsOpen W := isOpen_thickening.preimage hπc
  have hWU : W ⊆ lrstChartRegion c c' (A.dom α) := fun x hx =>
    hδU (thickening_subset_cthickening δ _ hx)
  have hmain := mapCInf_comp_jointReparamJet hO hW hθconv hθc contDiff_jointMetricSlots
    (a := fun k => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T
      (A.map α k) c c') (ainf := lrstChartMetricCoord c c')
    (fun L hL hLW => A.joint_metric α c c' hc' L hL (hLW.trans hWU))
    (hac.mono fun k hk x hx =>
      (hk (x.1, x.2.1) (thickening_subset_cthickening δ _ hx) x.2.2.1 x.2.2.2).contDiffWithinAt)
    (fun x hx => (lrgt_contDiffAt_chartMetricCoord c hc' (hWU hx).1
      (hWU hx).2.1).contDiffWithinAt)
    (hθ0.mono fun k hk x hx => by
      change (x.1, θ k (x.1, x.2.1)) ∈ thickening δ (closure O)
      rw [mem_thickening_iff]
      refine ⟨(x.1, x.2.1), subset_closure hx, ?_⟩
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_lt hδ (by linarith [hk (x.1, x.2.1) (subset_closure hx)]))
    (fun x hx => self_subset_thickening hδ _ (subset_closure hx))
  refine (hmain.congr_eventually_germ ?_ ?_) K hK (fun x hx => hQO ⟨x, hx, rfl⟩) p
  · intro L _ hLU
    filter_upwards [hhon, hθsm, hθ0, hevA] with k hk1 hk2 hk3 hk4 x hx
    filter_upwards [(hO.preimage hπc).mem_nhds (hLU hx)] with y hy
    have hy' : (y.1, y.2.1) ∈ O := hy
    have hq1 : y.1 ∈ c.times := interior_subset (hOU (subset_closure hy')).1
    change lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (D.map k) c c'
        (y.1, y.2.1, y.2.2.1, y.2.2.2) =
      lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c'
        (y.1, θ k (y.1, y.2.1), fderiv ℝ (θ k) (y.1, y.2.1) (0, y.2.2.1),
          fderiv ℝ (θ k) (y.1, y.2.1) (0, y.2.2.2))
    rw [lrstRowMetricCoord_eq_read _ _ _ (Z (φ (κ k))).p c c' hq1,
      lrstRowMetricCoord_eq_read _ _ _ (Z (φ (κ k))).p c c' hq1]
    have hid : lrstRead (D.map k) (Z (φ (κ k))).p c c' =ᶠ[𝓝 (y.1, y.2.1)]
        fun q' => lrstRead (A.map α k) (Z (φ (κ k))).p c c' (q'.1, θ k q') := by
      filter_upwards [hO.mem_nhds hy'] with q' hq'
      exact hk1 q' (subset_closure hq')
    have hmem : (y.1, θ k (y.1, y.2.1)) ∈ O' := by
      refine hLO' (thickening_subset_cthickening δ _ ?_)
      rw [mem_thickening_iff]
      refine ⟨(y.1, y.2.1), subset_closure hy', ?_⟩
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_lt hδ (by linarith [hk3 (y.1, y.2.1) (subset_closure hy')])
    have hΨ' := ((hk4 _ hmem).contMDiffAt (hO'.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hFd : DifferentiableAt ℝ (θ k) (y.1, y.2.1) :=
      (hk2 _ (subset_closure hy')).differentiableAt (by simp)
    have h := spaceCoefficient_eq_comp
      ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + y.1)) hid hΨ' hFd y.2.2.1 y.2.2.2
    rw [fderiv_partial_snd_apply hFd, fderiv_partial_snd_apply hFd] at h
    exact h
  · intro x _
    exact Eventually.of_forall fun y =>
      congrArg (lrstChartMetricCoord c c') (jointMetricSlots_jointReparamJet_snd y).symm

end RicciFlow.Bamler.Structure
