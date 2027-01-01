/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.SuperRicciFlow.CurrentBallCutoff
import RicciFlow.Analysis.Heat.Evolving.ViscosityComparison
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
import RicciFlow.Analysis.Heat.Evolving.MetricSmoothRestriction
import RicciFlow.Geometry.Metric.WassersteinLocalization
import RicciFlow.Bamler.Variance.KernelBound
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-!
# Same-kernel location from super-Ricci control on current balls

The explicit cutoff produces original-slice mass and hence the first-moment
bound. Constants are continuous and chosen before geometry. This is the
current-ball producer needed by the transport-cap branch of Bamler's
Corollary 9.6(a); it does not assert the false fixed-terminal-ball estimate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Flow.SuperRicciFlow
open scoped Topology ContDiff

namespace RicciFlow.Bamler.Transport

/-- Dimensionless decay of the current-ball quartic heat cutoff. -/
def currentBallHeatCutoffDecay (n : ℕ) (β k : ℝ) : ℝ :=
  (2 * (n - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 + k * (β / 2) ^ 2 + 3) ^ 2 /
    (2 * (β / 2) ^ 2)

/-- Dimensionless first-moment coefficient at an independent duration cap. -/
def currentBallKernelLocationConstant (n : ℕ) (β k U : ℝ) : ℝ :=
  β + Real.sqrt ((4 + (n - 1 : ℕ) * Real.pi ^ 2 / 2) * U *
    Real.exp (currentBallHeatCutoffDecay n β k * U))

theorem currentBallHeatCutoffDecay_nonneg (n : ℕ) (β k : ℝ) :
    0 ≤ currentBallHeatCutoffDecay n β k := by
  unfold currentBallHeatCutoffDecay
  positivity

theorem currentBallKernelLocationConstant_pos (n : ℕ) {β k U : ℝ} (hβ : 0 < β) :
    0 < currentBallKernelLocationConstant n β k U := by
  exact add_pos_of_pos_of_nonneg hβ (Real.sqrt_nonneg _)

/-- One continuous numerical family includes both zero-curvature and zero-duration faces. -/
theorem continuousOn_currentBallKernelLocationConstant (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => currentBallKernelLocationConstant n p.1 p.2.1 p.2.2)
      {p | 0 < p.1} := by
  intro p hp
  have hβ : p.1 ≠ 0 := ne_of_gt hp
  have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
      currentBallHeatCutoffDecay n q.1 q.2.1) p := by
    unfold currentBallHeatCutoffDecay
    have hd : 2 * (p.1 / 2) ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  exact (continuous_fst.continuousAt.add
    (Real.continuous_sqrt.continuousAt.comp
      ((continuousAt_const.mul continuous_snd.snd.continuousAt).mul
        (Real.continuous_exp.continuousAt.comp
          (hc.mul continuous_snd.snd.continuousAt))))).continuousWithinAt

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [PreconnectedSpace M] in
private theorem ricci_upper_of_norm_bound (g : SmoothRiemannianMetric I M)
    (x : M) (v : TangentSpace I x) {k : ℝ}
    (hRic : Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤ k) :
    ricciTensor g x v v ≤ k * g.inner x v v := by
  have heval := abs_apply_le_norm0S g x 2 (metricRicciAt g x) (vec2 v v)
  have h : |metricRicciAt g x (vec2 v v)| ≤
      Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) *
        (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x v v)) := by
    simpa [Fin.prod_univ_two, vec2, sq] using heval
  rw [Real.mul_self_sqrt (metric_inner_self_nonneg g x v),
    metricRicciAt_apply_eq_ricciTensor] at h
  exact (le_abs_self _).trans
    (h.trans (mul_le_mul_of_nonneg_right hRic (metric_inner_self_nonneg _ _ _)))

/-- Current-ball Ricci control produces the actual same-kernel worldline
first moment. The reference is the local interval's original left face;
equal local endpoints use the actual Dirac measure. -/
theorem kernel_worldline_moment_le_of_current_ball_ricci
    {g : ℝ → SmoothRiemannianMetric I M} {kernel : KernelFunction M}
    {a₀ b₀ a b β r k U : ℝ}
    (hkernel : IsEvolvingHeatKernel g a₀ b₀ kernel)
    (hg : MetricFamilyLocallySmoothOn g a₀ b₀)
    (hSR : ∀ t ∈ Ioo a₀ b₀, ∀ y (v : TangentSpace I y),
      -2 * ricciTensor (g t) y v v ≤ deriv (fun q => (g q).inner y v v) t)
    (ha : a₀ ≤ a) (hab : a ≤ b) (hb : b ≤ b₀)
    (hβ : 0 < β) (hr : 0 < r) (hk : 0 ≤ k) (hU : 0 ≤ U)
    (hgap : b - a ≤ U * r ^ 2) (O : M)
    (hRic : ∀ t ∈ Icc a b, ∀ y : M,
      riemannianEDistOf (g t) O y < ENNReal.ofReal (β * r) →
        Real.sqrt (normSq0S (g t) y 2 (metricRicciAt (g t) y)) ≤ k / r ^ 2) :
    (riemannianWassersteinOne (g a)
      (conjugateKernelProbability g kernel hkernel ha hab hb O)
      (Measure.dirac O).toProbabilityMeasure).toReal ≤
        currentBallKernelLocationConstant (Module.finrank ℝ E) β k U * r := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [conjugateKernelProbability_self, riemannianWassersteinOne_dirac_dirac,
      riemannianEDistOf_self, ENNReal.toReal_zero]
    exact mul_nonneg (currentBallKernelLocationConstant_pos _ hβ).le hr.le
  let R := (β / 2) * r
  let Λ := currentBallHeatCutoffDecay (Module.finrank ℝ E) β k
  let B := 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
    (k / r ^ 2) * R
  have hR : 0 < R := mul_pos (half_pos hβ) hr
  have hrsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hΛ : 0 ≤ Λ := currentBallHeatCutoffDecay_nonneg _ _ _
  have hphys : (B * R + 3) ^ 2 / (2 * R ^ 2) = Λ / r ^ 2 := by
    dsimp only [B, R, Λ, currentBallHeatCutoffDecay]
    field_simp
  have hRic' : ∀ t ∈ Icc a b, ∀ y : M,
      riemannianEDistOf (g t) O y < ENNReal.ofReal R →
        ∀ v : TangentSpace I y, ricciTensor (g t) y v v ≤ (k / r ^ 2) * (g t).inner y v v := by
    intro t ht y hy v
    have hRle : R ≤ β * r := by dsimp only [R]; nlinarith
    exact ricci_upper_of_norm_bound (g t) y v
      (hRic t ht y (hy.trans_le (ENNReal.ofReal_le_ofReal hRle)))
  obtain ⟨hu, hbar, hvisc⟩ := distance_quarticCutoff_barrier_subsolution hab (hg.mono ha hb)
    (fun t ht => hSR t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩)
    O hR le_rfl hR (div_nonneg hk hrsq.le) hRic'
  change ContinuousOn (fun p : ℝ × M =>
    Real.exp (-((B * R + 3) ^ 2 / (2 * R ^ 2)) * (p.1 - a)) *
      Real.quarticCutoff (((riemannianEDistOf (g p.1) O p.2).toReal - R) / R)) _ at hu
  change IsViscosityHeatSubsolutionOn g (fun s y =>
    Real.exp (-((B * R + 3) ^ 2 / (2 * R ^ 2)) * (s - a)) *
      Real.quarticCutoff (((riemannianEDistOf (g s) O y).toReal - R) / R)) a b at hvisc
  rw [hphys] at hu hvisc
  let u := fun s y => Real.exp (-(Λ / r ^ 2) * (s - a)) *
    Real.quarticCutoff (((riemannianEDistOf (g s) O y).toReal - R) / R)
  let c := Real.exp (-(Λ * U))
  have hc : 0 < c := Real.exp_pos _
  have hu0 (y : M) : u a y =
      Real.quarticCutoff (((riemannianEDistOf (g a) O y).toReal - R) / R) := by
    simp only [u, sub_self, mul_zero, Real.exp_zero, one_mul]
  have hcenter : u b O = Real.exp (-(Λ / r ^ 2) * (b - a)) := by
    have hz : ((riemannianEDistOf (g b) O O).toReal - R) / R ≤ 0 := by
      rw [riemannianEDistOf_self, ENNReal.toReal_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
    simp only [u, Real.quarticCutoff_eq_one hz, mul_one]
  have hdecay : (Λ / r ^ 2) * (b - a) ≤ Λ * U := by
    calc
      _ = Λ * ((b - a) / r ^ 2) := by ring
      _ ≤ Λ * U := mul_le_mul_of_nonneg_left ((div_le_iff₀ hrsq).mpr hgap) hΛ
  have hmass : c ≤ ∫ y, u a y ∂conjugateKernelMeasure g kernel b O a := by
    apply le_trans (b := u b O)
    · rw [hcenter]
      exact Real.exp_le_exp.mpr (by linarith)
    · exact viscosity_subsolution_le_conjugate_integral hkernel ha hab hb u hu hvisc O
  let ν := conjugateKernelProbability g kernel hkernel ha hab.le hb O
  have huc : Continuous (u a) := by
    rw [← continuousOn_univ]
    exact hu.comp (f := fun y : M => (a, y)) (by fun_prop)
      (fun y _ => ⟨⟨le_rfl, hab.le⟩, mem_univ _⟩)
  have hbnd (y : M) : u a y ∈ Icc 0 1 := by
    rw [hu0]
    exact Real.quarticCutoff_mem_Icc _
  have hsupport (y : M) (hy : u a y ≠ 0) :
      (riemannianEDistOf (g a) O y).toReal ≤ β * r := by
    by_contra hh
    have hz : 1 ≤ ((riemannianEDistOf (g a) O y).toReal - R) / R := by
      apply (le_div_iff₀ hR).mpr
      dsimp only [R]
      linarith [lt_of_not_ge hh]
    exact hy (by rw [hu0, Real.quarticCutoff_eq_zero hz])
  have hmoment := riemannianWassersteinOne_dirac_le_of_localized_weight (g a) ν O (u a) huc
    (fun y => (hbnd y).1) (fun y => (hbnd y).2) hc hmass hsupport
  let Hn : ℝ := 4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2
  have hHn : 0 ≤ Hn := by dsimp only [Hn]; positivity
  have hvar : (riemannianMetricVariance (g a) (ν : Measure M) (ν : Measure M)).toReal ≤
      Hn * U * r ^ 2 := by
    have hh := hkernel.metricVariance_bound hg hSR ha hab.le hb O O
    have hh' : (riemannianMetricVariance (g a) (ν : Measure M) (ν : Measure M)).toReal ≤
        Hn * (b - a) := by
      simpa only [ν, Hn, coe_conjugateKernelProbability, riemannianEDistOf_self,
        ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0), zero_add] using hh
    exact hh'.trans (by nlinarith [mul_le_mul_of_nonneg_left hgap hHn])
  have hroot : Real.sqrt ((riemannianMetricVariance (g a) (ν : Measure M)
      (ν : Measure M)).toReal / c) ≤ Real.sqrt (Hn * U * Real.exp (Λ * U)) * r := by
    calc
      _ ≤ Real.sqrt ((Hn * U * r ^ 2) / c) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvar hc.le)
      _ = Real.sqrt (Hn * U / c) * r := by
        rw [show (Hn * U * r ^ 2) / c = (Hn * U / c) * r ^ 2 by ring,
          Real.sqrt_mul (by positivity : 0 ≤ Hn * U / c),
          Real.sqrt_sq_eq_abs, abs_of_pos hr]
      _ = _ := by simp only [c, Real.exp_neg, div_inv_eq_mul]
  change (riemannianWassersteinOne (g a) ν (Measure.dirac O).toProbabilityMeasure).toReal ≤ _
  change _ ≤ (β + Real.sqrt (Hn * U * Real.exp (Λ * U))) * r
  nlinarith [hmoment, hroot]

/-- The same actual bound in ENNReal explicitly excludes an infinite W1 value. -/
theorem kernel_worldline_wasserstein_le_of_current_ball_ricci
    {g : ℝ → SmoothRiemannianMetric I M} {kernel : KernelFunction M}
    {a₀ b₀ a b β r k U : ℝ}
    (hkernel : IsEvolvingHeatKernel g a₀ b₀ kernel)
    (hg : MetricFamilyLocallySmoothOn g a₀ b₀)
    (hSR : ∀ t ∈ Ioo a₀ b₀, ∀ y (v : TangentSpace I y),
      -2 * ricciTensor (g t) y v v ≤ deriv (fun q => (g q).inner y v v) t)
    (ha : a₀ ≤ a) (hab : a ≤ b) (hb : b ≤ b₀)
    (hβ : 0 < β) (hr : 0 < r) (hk : 0 ≤ k) (hU : 0 ≤ U)
    (hgap : b - a ≤ U * r ^ 2) (O : M)
    (hRic : ∀ t ∈ Icc a b, ∀ y : M,
      riemannianEDistOf (g t) O y < ENNReal.ofReal (β * r) →
        Real.sqrt (normSq0S (g t) y 2 (metricRicciAt (g t) y)) ≤ k / r ^ 2) :
    riemannianWassersteinOne (g a)
      (conjugateKernelProbability g kernel hkernel ha hab hb O)
      (Measure.dirac O).toProbabilityMeasure ≤
        ENNReal.ofReal (currentBallKernelLocationConstant (Module.finrank ℝ E) β k U * r) := by
  rw [← ENNReal.ofReal_toReal (riemannianWassersteinOne_ne_top _ _ _)]
  exact ENNReal.ofReal_le_ofReal
    (kernel_worldline_moment_le_of_current_ball_ricci hkernel hg hSR ha hab hb
      hβ hr hk hU hgap O hRic)

end RicciFlow.Bamler.Transport
