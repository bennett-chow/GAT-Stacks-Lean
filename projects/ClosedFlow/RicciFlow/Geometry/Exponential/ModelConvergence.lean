/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ControlledPhase
import RicciFlow.Geometry.Exponential.ConstantMetricPhase
import RicciFlow.Geometry.Exponential.ModelMetricCoefficients
import RicciFlow.Geometry.Exponential.ModelSmoothness

/-! # Convergence of actual model exponential maps -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Smooth convergence of actual metric coefficients to a constant metric,
with controlled phases, gives smooth convergence of the actual exponentials
jointly in initial position and velocity. -/
private theorem expMap_convergence_of_uniform_metric_control
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : ∀ i, RiemannianMetricComplete (g i))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (q : NNReal) (hq : 0 < q) {r R ε : ℝ} (hr : 0 < r) (hrR : r < R)
    (hqPos : 6 * (q : ℝ) < r) (hε : 0 ≤ ε)
    (hsmall : 3 * ε * (2 * (q : ℝ)) ^ 2 ≤ (2 / 3 : ℝ) * (q : ℝ))
    (hbound : ∀ i z, z ∈ Metric.ball (0 : E) R → ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (g i).inner z v v ∧
        (g i).inner z v v ≤ 2 * ‖v‖ ^ 2)
    (hderiv : ∀ i z, z ∈ Metric.ball (0 : E) r →
      ‖iteratedFDeriv ℝ (F := E →L[ℝ] E →L[ℝ] ℝ) 1
        (fun x => (g i).inner x) z‖ ≤ ε)
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (fun i x => (g i).inner x) (fun _ => B)) :
    MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) q)
      (fun i z => expMap (g i) z.1 z.2) (fun z => z.1 + z.2) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose Φ hi hode hstay heq hs using fun i =>
    exists_actual_exp_phase_of_small_metric_derivative (g i) (hcomplete i)
      q hq hr hrR hqPos hε hsmall (hbound i) (hderiv i)
  have hgcd (i : ℕ) : ContDiffOn ℝ (F := E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun x => (g i).inner x) (Metric.ball (0 : E) R) :=
    (contDiff_model_metric_inner (g i)).contDiffOn
  have hgco (i : ℕ) (x : E) (hx : x ∈ Metric.ball (0 : E) R) :
      IsCoercive (E := E) ((g i).inner x) := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro v
    have h := (hbound i x hx v).1
    rw [pow_two] at h
    rw [mul_assoc]
    exact h
  have hlimstay (z : E × E) (hz : z ∈ Metric.ball (0 : E × E) q)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z.1 + t • z.2 ∈ Metric.ball (0 : E) R := by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    have hfst := norm_fst_le z
    have hsnd := norm_snd_le z
    have hn : ‖t • z.2‖ ≤ ‖z.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have htri := norm_add_le z.1 (t • z.2)
    nlinarith [q.coe_nonneg]
  have hd := normalDiag_end_convergence Metric.isOpen_ball Metric.isOpen_ball
    hgcd contDiffOn_const hgco (fun _ _ => hB) hconv
    (γ := Φ) (γInf := fun z t => (z.1 + t • z.2, z.2))
    (fun i z hz => ⟨hi i z (Metric.ball_subset_closedBall hz),
      hode i z (Metric.ball_subset_closedBall hz)⟩)
    (fun z _ => ⟨by simp, isIntegralCurveOn_metricSpray_const B z (Icc 0 1)⟩)
    (fun i z hz t ht => Metric.ball_subset_ball hrR.le
      (hstay i z (Metric.ball_subset_closedBall hz) t ⟨by linarith [ht.1], ht.2⟩).1)
    hlimstay
  have hlimcd : ContDiffOn ℝ ∞
      (fun z : E × E => (z.1, z.1 + (1 : ℝ) • z.2)) (Metric.ball 0 q) := by
    fun_prop
  have hp := mapCInfConvergence_clm Metric.isOpen_ball
    (ContinuousLinearMap.snd ℝ E E) hd hs hlimcd
  apply hp.congr Metric.isOpen_ball
  · intro i z hz
    exact (heq i z (Metric.ball_subset_closedBall hz)).symm
  · intro z _
    simp


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Smooth convergence to a constant metric gives convergence of actual
exponentials on every phase ball with the stated spatial margin. The small
first derivative bound is derived from convergence on a single common tail. -/
theorem expMap_convergence_of_model_metric_convergence
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : ∀ i, RiemannianMetricComplete (g i))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (q : NNReal) (hq : 0 < q) {R : ℝ} (hqR : 6 * (q : ℝ) < R)
    (hbound : ∀ᶠ i in atTop, ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (g i).inner z v v ∧
        (g i).inner z v v ≤ 2 * ‖v‖ ^ 2)
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (fun i x => (g i).inner x) (fun _ => B)) :
    MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) q)
      (fun i z => expMap (g i) z.1 z.2) (fun z => z.1 + z.2) := by
  have hq' : 0 < (q : ℝ) := hq
  let r : ℝ := (6 * (q : ℝ) + R) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hrR : r < R := by dsimp only [r]; linarith
  have hqr : 6 * (q : ℝ) < r := by dsimp only [r]; linarith
  let ε : ℝ := 1 / (18 * (q : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : 3 * ε * (2 * (q : ℝ)) ^ 2 ≤ (2 / 3 : ℝ) * (q : ℝ) := by
    dsimp only [ε]
    have heq : 3 * (1 / (18 * (q : ℝ))) * (2 * (q : ℝ)) ^ 2 =
        (2 / 3 : ℝ) * (q : ℝ) := by field_simp; ring
    exact heq.le
  have hd := eventually_small_model_metric_first_derivative g B hrR hε hconv
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbound.and hd)
  have hs := expMap_convergence_of_uniform_metric_control (fun i => g (i + N))
    (fun i => hcomplete (i + N)) B hB q hq hr hrR hqr hε.le hsmall
    (fun i => (hN (i + N) (by omega)).1)
    (fun i z hz => (hN (i + N) (by omega)).2 z (Metric.ball_subset_closedBall hz))
    (hconv.comp_subseq (strictMono_id.add_const N))
  intro K hK hKU p δ hδ
  obtain ⟨n, hn⟩ := hs K hK hKU p δ hδ
  refine ⟨n + N, fun k hk j hj x hx => ?_⟩
  have h := hn (k - N) (by omega) j hj x hx
  simpa only [Nat.sub_add_cancel (by omega : N ≤ k)] using h


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- At the fixed origin, actual exponentials of converging model metrics
converge smoothly to identity on the controlled tangent ball. -/
theorem expMap_zero_convergence_of_model_metric_convergence
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : ∀ i, RiemannianMetricComplete (g i))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (q : NNReal) (hq : 0 < q) {R : ℝ} (hqR : 6 * (q : ℝ) < R)
    (hbound : ∀ᶠ i in atTop, ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (g i).inner z v v ∧
        (g i).inner z v v ≤ 2 * ‖v‖ ^ 2)
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (fun i x => (g i).inner x) (fun _ => B)) :
    MapCInfConvergenceOnCompacts (Metric.ball (0 : E) q)
      (fun i v => expMap (g i) 0 v) id := by
  let _ : ProperSpace (E × E) := FiniteDimensional.proper ℝ _
  have h := expMap_convergence_of_model_metric_convergence g hcomplete B hB q hq hqR
    hbound hconv
  have hpre := h.precomp (D := Metric.ball (0 : E) q)
    Metric.isOpen_ball Metric.isOpen_ball
    (f := fun v : E => ((0 : E), v))
    (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun v hv => by simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def,
      norm_zero, max_eq_right (norm_nonneg v)] using hv)
    (fun i => (contDiff_model_expMap_of_complete (g i) (hcomplete i)).contDiffOn)
    (contDiff_fst.add contDiff_snd).contDiffOn
  simpa only [zero_add, Function.id_def] using hpre

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On every closed tangent ball strictly inside the controlled phase radius,
the actual coordinate exponential derivatives converge uniformly to identity. -/
theorem tendstoUniformlyOn_fderiv_expMap_zero_of_model_metric_convergence
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : ∀ i, RiemannianMetricComplete (g i))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (q : NNReal) (hq : 0 < q) {R : ℝ} (hqR : 6 * (q : ℝ) < R)
    (hbound : ∀ᶠ i in atTop, ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (g i).inner z v v ∧
        (g i).inner z v v ≤ 2 * ‖v‖ ^ 2)
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (fun i x => (g i).inner x) (fun _ => B)) {a : ℝ} (ha : a < (q : ℝ)) :
    TendstoUniformlyOn (fun i v => fderiv ℝ (fun w : E => expMap (g i) 0 w) v)
      (fun _ => ContinuousLinearMap.id ℝ E) atTop (Metric.closedBall (0 : E) a) := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have h := expMap_zero_convergence_of_model_metric_convergence g hcomplete B hB q hq hqR
    hbound hconv
  have hcd (i : ℕ) : ContDiff ℝ ∞ (fun v : E => expMap (g i) 0 v) :=
    (contDiff_model_expMap_of_complete (g i) (hcomplete i)).comp
      (contDiff_const.prodMk contDiff_id)
  have hd := h.fderivOn Metric.isOpen_ball (fun i => (hcd i).contDiffOn)
    contDiff_id.contDiffOn
  have hc := hd (Metric.closedBall (0 : E) a) (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball ha) 0
  simpa only [fderiv_id] using tendstoUniformlyOn_of_cPConvergence hc

end RicciFlow.Geometry.Exponential
