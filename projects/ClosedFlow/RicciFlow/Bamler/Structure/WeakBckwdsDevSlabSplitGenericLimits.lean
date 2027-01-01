/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabSplitGenericLeaves
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesConjugate
import RicciFlow.Analysis.Parabolic.Moser.CompactBallGradientMeanValue
import RicciFlow.Geometry.Operator.Family.WithinRegularity
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison

/-! # The two generic children (GR-gen-lim) and (MV-vol) of (Q2a-bd)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199. The children are stated in `WeakBckwdsDevSlabSplitGenericLeaves.lean` (J720).

* (GR-gen-lim) `HeatGradNormSqLeftLimitStatement`: PROVED (`heatGradNormSqLeftLimit`). On a closed
  window of regular times the metric is locally smoothly extendible
  (`locallySmoothOn_of_subset_regular`), so `|∇u|²_{g(s)}` is jointly smooth within `[a, b] × M`
  (`contMDiffOn_gradient_energy_of_joint_metric_within`), hence continuous within `[a, b]` in `s`.
* (MV-vol) `HeatLocalMeanValueVolumeStatement`: PROVED (`heatLocalMeanValueVolume`), by
  `CompactBall.geometric_local_mean_value` for the subsolution `u²` (`□u² = -2|∇u|² ≤ 0`) with
  `q = g(t₀ - 4r²)`, `H₀ = r²`, `Λ = e^{8n²}`, `κ = θ = n² r⁻²`, `v = Q = 0`;
  `C = 4 C_MV(n, e^{8n²}, n², n², 0)`.
* (GR-gen) `heatLocalGradient` and (MV-gen) `heatKernelLocalMeanValue`: CLOSED, from the J720 glue.

Guard: generic statements only (one closed Ricci flow, no limit). No `hstar`,
`NashRowOriginalRadius*`, `hessTensorAt`, (g) statement, SC, SC-a, FX, WC1, WC2, PW-*, K′, D, D-K,
K1, K1-a, `LemWeakBckwdsPseudo` or `CurvBall` lemma, the Box 2.16 bridge transport module, hDevWA,
spine box, `d_s|ℛ = d_g`, single-circle link or time-shift invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## (GR-gen-lim) -/

/-- **(GR-gen-lim) PROVED.** The metric is locally smoothly extendible on the closed window of
regular times, so `|∇u|²_{g(s)}` is jointly smooth (hence continuous) within `[a, b] × M`. -/
theorem heatGradNormSqLeftLimit : HeatGradNormSqLeftLimitStatement.{u} E := by
  intro X u a b hab hreg hu z
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric a b :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have h := (RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within
    X.data.S.base.metric hg.contMDiffOn hu).continuousOn
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hpath : ContinuousWithinAt (fun s : ℝ => (s, z)) (Icc a b) b :=
    continuousWithinAt_id.prodMk continuousWithinAt_const
  exact ContinuousWithinAt.comp (x := b) (f := fun s : ℝ => (s, z)) (h (b, z) ⟨hb, mem_univ z⟩)
    hpath fun s hs => ⟨hs, mem_univ z⟩

/-- **(GR-gen) CLOSED.** `heatLocalGradient_of_leftLimit` over `heatGradNormSqLeftLimit`. -/
theorem heatLocalGradient : HeatLocalGradientStatement.{u} E :=
  heatLocalGradient_of_leftLimit heatGradNormSqLeftLimit

/-! ## (MV-vol) -/

/-- The constant of (MV-vol) in dimension `n`: `4 C_MV(n, e^{8n²}, n², n², 0)`. -/
def heatLocalMeanValueVolumeConst (n : ℕ) : ℝ :=
  4 * RicciFlow.Analysis.Parabolic.geometricMeanValueConstant n
    (Real.exp (8 * (n : ℝ) ^ 2)) ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) 0

theorem heatLocalMeanValueVolumeConst_pos (n : ℕ) : 0 < heatLocalMeanValueVolumeConst n :=
  mul_pos (by norm_num)
    (RicciFlow.Analysis.Parabolic.geometricMeanValueConstant_pos n (Real.exp_pos _) _ _ _)

/-- **(MV-vol) PROVED.** `CompactBall.geometric_local_mean_value` for the subsolution `u²` with
`q = g(t₀ - 4r²)`, `H₀ = r²`: `|Rm| ≤ r⁻²` gives `Ric_q ≥ -n² r⁻²`, the metric comparison
`e^{-8n²} q ≤ g_s ≤ e^{8n²} q` over the window and `|R| ≤ n² r⁻²`; the space-time integral of `u²`
is at most `4 r² B`. -/
theorem heatLocalMeanValueVolume : HeatLocalMeanValueVolumeStatement.{u} E := by
  intro hn
  refine ⟨heatLocalMeanValueVolumeConst (Module.finrank ℝ E), ?_⟩
  intro X u x₀ t₀ r B hr hreg hu hdu hcurv hL2
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hndef
  set g := X.data.S.base.metric with hgdef
  set a := t₀ - 4 * r ^ 2 with hadef
  set K : ℝ := (r ^ 2)⁻¹ with hKdef
  have hS := X.data.isSolution
  have hK0 : 0 ≤ K := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have hat : a < t₀ := by rw [hadef]; linarith
  have ha : a ∈ Icc a t₀ := ⟨le_rfl, hat.le⟩
  have ht₀ : t₀ ∈ Icc a t₀ := ⟨hat.le, le_rfl⟩
  have hcar : Icc a t₀ ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hball2 : riemannianBallOf (g a) x₀ (2 * r) ⊆ riemannianBallOf (g a) x₀ (4 * r) :=
    riemannianBallOf_mono _ _ (by linarith)
  have hcurvB : ∀ s ∈ Icc a t₀, ∀ z ∈ riemannianBallOf (g a) x₀ (4 * r),
      curvDerivNorm 0 (g s) z ≤ K := fun s hs z hz =>
    hcurv s hs z
      (show riemannianEDistOf (g a) x₀ z ≤ ENNReal.ofReal (4 * r) from le_of_lt hz)
  -- the Ricci lower bound for `q = g(a)`
  have hRic : Geometry.Riemannian.VolumeComparison.ricciBoundedBelowOn (g a)
      (riemannianBallOf (g a) x₀ (4 * r)) (-(n ^ 2 * K)) := by
    intro z hz w
    exact Bamler.StdParabolic.ricci_ge_of_curvDerivNorm_le X.data.S z hK0 (hcurvB a ha z hz) w
  -- metric equivalence on the window
  have hexp : ∀ s ∈ Icc a t₀, 2 * n ^ 2 * Real.sqrt (K ^ 2) * |s - a| ≤ 8 * n ^ 2 := by
    intro s hs
    rw [Real.sqrt_sq hK0, abs_of_nonneg (by linarith [hs.1])]
    have h1 : s - a ≤ 4 * r ^ 2 := by rw [hadef]; linarith [hs.2]
    have h2 : K * r ^ 2 = 1 := by rw [hKdef]; field_simp
    have hn0 : 0 ≤ n ^ 2 := sq_nonneg n
    have h3 : K * (s - a) ≤ 4 := by nlinarith
    nlinarith
  have hcmp : ∀ s ∈ Icc a t₀, ∀ z ∈ riemannianBallOf (g a) x₀ (2 * r),
      ∀ w : TangentSpace 𝓘(ℝ, E) z,
      (g a).inner z w w ≤ Real.exp (8 * n ^ 2) * (g s).inner z w w ∧
        (g s).inner z w w ≤ Real.exp (8 * n ^ 2) * (g a).inner z w w := by
    intro s hs z hz w
    have hb := metric_inner_exp_bounds_of_curvature_bound X.data.S hS hcar
      (Ioo_subset_Icc_self.trans hreg) z
      (fun s' hs' => Bamler.StdParabolic.rmNormSq_le_of_curvDerivNorm_le (g s') z
        (hcurvB s' hs' z (hball2 hz))) hs ha w
    have he := hexp s hs
    have hgs := metric_inner_self_nonneg (g s) z w
    have hgt := metric_inner_self_nonneg (g a) z w
    constructor
    · have h1 := hb.1
      set e := 2 * n ^ 2 * Real.sqrt (K ^ 2) * |s - a|
      have h2 : (g a).inner z w w ≤ Real.exp e * (g s).inner z w w := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos e).le
        rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hgs)
    · exact hb.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hgt)
  -- the trace bound
  have htr : ∀ s ∈ Ioo a t₀, ∀ z ∈ riemannianBallOf (g a) x₀ (2 * r),
      |(1 / 2) * traceTimeDerivMetric 𝓘(ℝ, E) g s z| ≤ n ^ 2 * K := fun s hs z hz =>
    Bamler.StdParabolic.abs_half_traceTimeDerivMetric_le hS hcar
      (Ioo_subset_Icc_self.trans hreg) hs z hK0
      (hcurvB s (Ioo_subset_Icc_self hs) z (hball2 hz))
  have hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a t₀) :=
    Bamler.StdParabolic.locallySmoothOn_of_Icc_subset_regular hS hat hreg
  have hK4 : IsCompact (riemannianClosedBallOf (g a) x₀ (4 * r)) :=
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  -- `u²` is a subsolution: `□ u² = -2 |∇u|²`
  have hsub : ∀ s ∈ Ioo a t₀, ∀ x ∈ riemannianBallOf (g a) x₀ (2 * r),
      deriv (fun s' => u s' x * u s' x) s -
          laplacian (LeviCivita (g s)) (g s) (fun y => u s y * u s y) x +
        (0 : ℝ) * (u s x * u s x) ≤ 0 := by
    intro s hs x _
    have hus : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u s) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨Ioo_subset_Icc_self hs, mem_univ y⟩)
    have hd : HasDerivAt (fun s' => u s' x) (laplacian (LeviCivita (g s)) (g s) (u s) x) s :=
      (hdu s (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hdiff : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (u s) y :=
      Eventually.of_forall fun y => hus.mdifferentiableAt (by simp)
    have hmul := laplacian_mul_at (LeviCivita (g s)) (g s) hdiff hdiff
      (gradientFun_mdiffAt _ hus x) (gradientFun_mdiffAt _ hus x)
    rw [(hd.fun_mul hd).deriv, hmul]
    have hgn := metric_inner_self_nonneg (g s) x (gradientFun (g s) (u s) x)
    linarith
  have hmv := RicciFlow.Analysis.Parabolic.CompactBall.geometric_local_mean_value (g a) hn g x₀
    (r := r) (b := t₀) (Λ := Real.exp (8 * n ^ 2)) (κ := n ^ 2 * K) (θ := n ^ 2 * K)
    (Q := 0) (H₀ := r ^ 2) hr le_rfl (Real.one_le_exp (by positivity)) (by positivity)
    (by positivity) le_rfl hK4 hRic hg
    (fun s x => u s x * u s x) (fun _ _ => 0)
    ((hu.mul hu).mono (prod_mono subset_rfl (subset_univ _)))
    (fun s _ y _ => mul_self_nonneg (u s y))
    (fun s hs z hz w => (hcmp s hs z hz w).1) (fun s hs z hz w => (hcmp s hs z hz w).2)
    (fun _ _ _ _ => by simp) hsub htr
  have hκ : n ^ 2 * K * r ^ 2 = n ^ 2 := by rw [hKdef]; field_simp
  rw [hκ, zero_mul] at hmv
  -- the space-time integral of `u²`
  have hB : 0 ≤ B := (integral_nonneg fun z => sq_nonneg (u t₀ z)).trans (hL2 t₀ ht₀)
  have hinner : ∀ s ∈ Icc a t₀, ∫⁻ y in riemannianBallOf (g a) x₀ (2 * r),
      ENNReal.ofReal (u s y * u s y) ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g s) ≤
        ENNReal.ofReal B := by
    intro s hs
    have : IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g s)) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
    have hcont : Continuous fun y => u s y ^ 2 :=
      (hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨hs, mem_univ y⟩)).continuous.pow 2
    obtain ⟨Cb, hCb⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    have hint : Integrable (fun y => u s y ^ 2)
        (riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g s)) :=
      Integrable.of_bound hcont.aestronglyMeasurable Cb
        (Eventually.of_forall fun z => hCb z (mem_univ z))
    have hsq : (fun y => ENNReal.ofReal (u s y * u s y)) =
        fun y => ENNReal.ofReal (u s y ^ 2) := funext fun y => by rw [sq]
    rw [hsq, ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Eventually.of_forall fun y => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hL2 s hs)
  have hL : ∫⁻ s in Icc a t₀, ∫⁻ y in riemannianBallOf (g a) x₀ (2 * r),
      ENNReal.ofReal (u s y * u s y) ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g s) ≤
        ENNReal.ofReal (B * (4 * r ^ 2)) := by
    calc _ ≤ ∫⁻ _ in Icc a t₀, ENNReal.ofReal B := setLIntegral_mono' measurableSet_Icc hinner
      _ = ENNReal.ofReal (B * (4 * r ^ 2)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hB, hadef]
        congr 1
        ring
  set Cmv := RicciFlow.Analysis.Parabolic.geometricMeanValueConstant (Module.finrank ℝ E)
    (Real.exp (8 * n ^ 2)) (n ^ 2) (n ^ 2) 0 with hCmv
  have hCmv0 : 0 < Cmv :=
    RicciFlow.Analysis.Parabolic.geometricMeanValueConstant_pos _ (Real.exp_pos _) _ _ _
  set V := (riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g a)).real
    (riemannianBallOf (g a) x₀ r) with hVdef
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hc0 : 0 ≤ Cmv / (r ^ 2 * V) := by positivity
  have hmv' := hmv.trans (mul_le_mul' le_rfl hL)
  rw [← ENNReal.ofReal_mul hc0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmv'
  have hconst : heatLocalMeanValueVolumeConst (Module.finrank ℝ E) = 4 * Cmv := rfl
  rw [hconst]
  rcases hV0.eq_or_lt with hV | hV
  · rw [← hV, mul_zero]
    positivity
  · calc u t₀ x₀ ^ 2 * V ≤ Cmv / (r ^ 2 * V) * (B * (4 * r ^ 2)) * V := by
          gcongr
          rw [sq]
          exact hmv'
      _ = 4 * Cmv * B := by field_simp

/-- **(MV-gen) CLOSED.** `heatKernelLocalMeanValue_of_volume` over `heatLocalMeanValueVolume`. -/
theorem heatKernelLocalMeanValue : HeatKernelLocalMeanValueStatement.{u} E :=
  heatKernelLocalMeanValue_of_volume heatLocalMeanValueVolume

end RicciFlow.Bamler.Structure
