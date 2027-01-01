/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixPointwise
import RicciFlow.Geometry.Exponential.ParabolicRescaling

/-!
# The actual normal-coordinate Gaussian limit of every finite parametrix

The fixed terminal metric exponential map and its metric tangent balls are
used directly. The same retained amplitude tends uniformly to one while the
actual rescaled distance is exactly the metric quadratic form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space (TangentBundle I M)]

/-- At every finite order, the actual normalized parametrix has its leading
Gaussian limit uniformly on each fixed metric tangent ball. -/
theorem NormalParametrixAtlas.normalized_terminal_gaussian_limit
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {T : ℝ} (hT : T ∈ J)
    (p : M) {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn
      (fun τ (v : TangentSpace I p) => (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        normalParametrix g d.coefficients d.domain d.radius N (T - τ)
          (T, expMap (g T) p (Real.sqrt τ • v), p))
      (fun v => Real.exp (-(g T).inner p v v / 4)) (𝓝[>] 0)
      {v | (g T).inner p v v ≤ R ^ 2} := by
  let f (q : ℝ × E) := normalParametrixAmplitude g d.coefficients d.domain d.radius N
    (T - q.1) (T, expMap (g T) p (show TangentSpace I p from q.2), p)
  have he0 : ContinuousAt (fun q : ℝ × E =>
      expMap (g T) p (show TangentSpace I p from q.2)) (0, 0) :=
    (expMap_contMDiffAt_zero (g T) p).continuousAt.comp
      (x := ((0, 0) : ℝ × E)) (f := fun q : ℝ × E => q.2) continuousAt_snd
  have hf : ContinuousAt f (0, 0) :=
    (d.continuous_terminal_amplitude b g N hT).continuousAt.comp
      (f := fun q : ℝ × E => (q.1, expMap (g T) p (show TangentSpace I p from q.2), p))
      (continuousAt_fst.prodMk (he0.prodMk continuousAt_const))
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_metric_quadratic_le (g T) p hR.le
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsqrt : Tendsto (fun τ : ℝ => Real.sqrt τ) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left
      nhdsWithin_le_nhds
  have huni := RicciFlow.Topology.tendstoUniformlyOn_rescaled_of_continuousAt hf ht hsqrt
    (S := {v : E | (g T).inner p v v ≤ R ^ 2}) (C := C) (fun v hv => hC v hv)
  have hf0 : f (0, 0) = 1 := by
    change normalParametrixAmplitude g d.coefficients d.domain d.radius N (T - 0)
      (T, expMap (g T) p (0 : TangentSpace I p), p) = 1
    rw [sub_zero, expMap_zero (I := I) (g T) p]
    exact normalParametrixAmplitude_diagonal g d.coefficients d.radius_pos N T p
      (d.diagonal T hT p).1 (d.diagonal T hT p).2
  rw [hf0] at huni
  rw [Metric.tendstoUniformlyOn_iff] at huni ⊢
  intro ε hε
  filter_upwards [huni ε hε, eventually_scaled_exp_distance (g T) p hR,
    self_mem_nhdsWithin] with τ ha hd hτ v hv
  have hτ0 : 0 < τ := hτ
  have hphase : -((riemannianEDistOf (g T) (expMap (g T) p (Real.sqrt τ • v)) p).toReal ^ 2) /
      (4 * τ) = -(g T).inner p v v / 4 := by
    rw [riemannianEDistOf_comm, hd v hv]
    field_simp [ne_of_gt hτ0]
  rw [normalParametrix_normalized_eq g d.coefficients d.domain d.radius N T hτ0,
    hphase, Real.dist_eq]
  have hv0 : 0 ≤ (g T).inner p v v :=
    (mul_nonneg (metricCoerciveConst_pos (g T) p).le (sq_nonneg ‖(show E from v)‖)).trans
      (metricCoerciveConst_le (g T) p (show E from v))
  have he : Real.exp (-(g T).inner p v v / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have ha' : |1 - f (τ, Real.sqrt τ • (v : E))| < ε := by
    have hvh := ha (show E from v) hv
    change |1 - f (τ, Real.sqrt τ • (show E from v))| < ε at hvh
    exact hvh
  have hfac : |Real.exp (-(g T).inner p v v / 4) -
      Real.exp (-(g T).inner p v v / 4) * f (τ, Real.sqrt τ • (v : E))| =
      Real.exp (-(g T).inner p v v / 4) * |1 - f (τ, Real.sqrt τ • (v : E))| := by
    rw [← mul_one_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  change |Real.exp (-(g T).inner p v v / 4) -
    Real.exp (-(g T).inner p v v / 4) * f (τ, Real.sqrt τ • (v : E))| < ε
  rw [hfac]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans_lt ha'

end HeatParametrix
