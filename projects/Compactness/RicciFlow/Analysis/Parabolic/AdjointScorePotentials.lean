/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.SmoothManifoldDensityScore
import RicciFlow.Analysis.Parabolic.AdjointMixedEnergy
import RicciFlow.Analysis.Parabolic.IntrinsicGradientProduction
import RicciFlow.Analysis.Parabolic.AdjointReverseEstimates
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# Actual terminal data for frozen-score heat potentials

The actual all-pole adjoint PDE and weak Dirac laws derive normalization and
terminal heat representation. Intrinsic C1 density regularity then identifies
the terminal gradient with the mixed score covariance. The initial datum is
a fixed scalar multiple of one frozen score. No covariance, centering, Fisher
bound, heat representation, or metric-curvature sign is assumed as an input.
This remains conditional on genuine PDE solutions and endpoint laws.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual scaled frozen-score heat solution has centered terminal value and Fisher gradient. -/
theorem adjoint_family_frozen_score_terminal
    {a b : ℝ} (hab : a < b) (x₀ : M) (v : TangentSpace I x₀) (c : ℝ)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k : M → ℝ → M → ℝ) (w : ℝ → M → ℝ)
    (hk : ∀ z : M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k z p.1 p.2) (Ioo a b ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ))
    (hk₀ : ∀ z : M, ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k z r y)
    (hheat : ∀ z : M, ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k z t y)
      (-laplacian (LeviCivita (g r)) (g r) (k z r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k z r y) r)
    (ν : M → ℝ → FiniteMeasure M)
    (hν : ∀ z : M, ∀ r ∈ Ioo a b, (ν z r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k z r y)))
    (hleft : ∀ z, Tendsto (ν z) (𝓝[>] a) (𝓝 (ν z a)))
    (hright : ∀ z, Tendsto (ν z) (𝓝[<] b) (𝓝 (diracProba z).toFiniteMeasure))
    (hνa : ∀ z, (ν z a : Measure M) =
      (riemannianMeasureFamily g a).withDensity (fun y => ENNReal.ofReal (k z a y)))
    (hka : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) 1 (fun z : M × M => k z.1 a z.2))
    (hkpos : ∀ z y, 0 < k z a y)
    (hwa : w a = fun y => c * manifoldDensityScore I (fun z y => k z a y) x₀ v y)
    (hforward : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => w t y)
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r) :
    let q (η : TangentSpace I x₀) := manifoldDensityScore I (fun z y => k z a y) x₀ η
    IsProbabilityMeasure (ν x₀ a : Measure M) ∧
    (∫ y, q v y ∂(ν x₀ a : Measure M)) = 0 ∧
    w b x₀ = 0 ∧ MDifferentiable I 𝓘(ℝ, ℝ) (w b) ∧
    (∀ η : TangentSpace I x₀,
      (g b).inner x₀ η (gradientFun (g b) (w b) x₀) =
        c * ∫ y, q η y * q v y ∂(ν x₀ a : Measure M)) ∧
    (∫ y, (w a y)^2 ∂(ν x₀ a : Measure M)) =
      c^2 * ∫ y, (q v y)^2 ∂(ν x₀ a : Measure M) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let ρ : M → M → ℝ := fun z y => k z a y
  let μ := riemannianMeasureFamily g a
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g a)
  have hρpos : ∀ z y, 0 < ρ z y := hkpos
  have hρ : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) 1 (Function.uncurry ρ) := hka
  have hn (z : M) : (∫ y, ρ z y ∂μ) = 1 := by
    let := adjoint_density_probability hab z g hg (k z) (hk z) (hk₀ z) (hheat z)
      (ν z) (hν z) (hleft z) (hright z)
    have hm : (∫ _y : M, (1 : ℝ) ∂(ν z a : Measure M)) = 1 := by simp
    have hc : Continuous (ρ z) := hρ.continuous.comp (continuous_const.prodMk continuous_id)
    rw [hνa z, integral_withDensity_eq_integral_toReal_smul
      hc.measurable.ennreal_ofReal (by simp)] at hm
    simpa only [ENNReal.toReal_ofReal (hρpos z _).le, smul_eq_mul, mul_one] using hm
  let q (η : TangentSpace I x₀) := manifoldDensityScore I ρ x₀ η
  let φ : M → ℝ := fun y => c * q v y
  have hφ : Continuous φ := by
    change Continuous (fun y => c * manifoldDensityScore I ρ x₀ v y)
    rw [← hwa]
    exact hwc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨⟨le_rfl, hab.le⟩, mem_univ y⟩)
  let U : M → ℝ := fun z => ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (ρ z y))
  have hrep : w b = U := by
    funext z
    have h := adjoint_density_heat_value hab z g hg (k z) w (hk z) hw hwc (hk₀ z)
      (hheat z) (ν z) (hν z) (hleft z) (hright z) hforward
    rw [hwa, hνa z] at h
    exact h.symm
  have hcenter : (∫ y, q v y ∂(ν x₀ a : Measure M)) = 0 := by
    rw [hνa x₀]
    exact integral_manifoldDensityScore_eq_zero_of_contMDiff μ ρ hρ hkpos hn x₀ v
  have hφmean : (∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (ρ x₀ y))) = 0 := by
    rw [← hνa x₀]
    dsimp only [φ]
    rw [integral_const_mul, hcenter, mul_zero]
  have hterminal : w b x₀ = 0 := by
    rw [hrep]
    exact hφmean
  have hmd : MDifferentiable I 𝓘(ℝ, ℝ) (w b) := by
    rw [hrep]
    intro z
    exact mdifferentiableAt_integral_manifold_density_of_contMDiff μ ρ hρ hkpos φ hφ z
  have hgrad (η : TangentSpace I x₀) :
      (g b).inner x₀ η (gradientFun (g b) (w b) x₀) =
        c * ∫ y, q η y * q v y ∂(ν x₀ a : Measure M) := by
    rw [hrep, (g b).symm, inner_gradientFun, mvfderiv_real_eq_mfderiv, hνa x₀]
    have h := manifold_density_integral_directional_eq_covariance_of_contMDiff
      μ ρ hρ hkpos hn φ hφ x₀ η
    rw [hφmean] at h
    calc
      _ = ∫ y, (φ y - 0) * q η y
          ∂μ.withDensity (fun y => ENNReal.ofReal (ρ x₀ y)) := by exact h
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp only [φ, q]
        ring
  have hsquare : (∫ y, (w a y)^2 ∂(ν x₀ a : Measure M)) =
      c^2 * ∫ y, (q v y)^2 ∂(ν x₀ a : Measure M) := by
    rw [hwa]
    simp only [mul_pow, integral_const_mul]
    rfl
  exact ⟨adjoint_density_probability hab x₀ g hg (k x₀) (hk x₀) (hk₀ x₀) (hheat x₀)
    (ν x₀) (hν x₀) (hleft x₀) (hright x₀), hcenter, hterminal, hmd, hgrad, hsquare⟩

/-- Actual normalized score heat potentials satisfy the Fisher bound and exact weighted defect. -/
theorem adjoint_family_normalized_score_defect
    {a b : ℝ} (hab : a < b) (x₀ : M) (v : TangentSpace I x₀)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k : M → ℝ → M → ℝ) (w : ℝ → M → ℝ)
    (hk : ∀ z : M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k z p.1 p.2) (Ioo a b ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ))
    (hk₀ : ∀ z : M, ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k z r y)
    (hheat : ∀ z : M, ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k z t y)
      (-laplacian (LeviCivita (g r)) (g r) (k z r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k z r y) r)
    (ν : M → ℝ → FiniteMeasure M)
    (hν : ∀ z : M, ∀ r ∈ Ioo a b, (ν z r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k z r y)))
    (hleft : ∀ z, Tendsto (ν z) (𝓝[>] a) (𝓝 (ν z a)))
    (hright : ∀ z, Tendsto (ν z) (𝓝[<] b) (𝓝 (diracProba z).toFiniteMeasure))
    (hνa : ∀ z, (ν z a : Measure M) =
      (riemannianMeasureFamily g a).withDensity (fun y => ENNReal.ofReal (k z a y)))
    (hka : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) 1 (fun z : M × M => k z.1 a z.2))
    (hkpos : ∀ z y, 0 < k z a y)
    (hwa : w a = fun y => (2 * (b-a)) * manifoldDensityScore I (fun z y => k z a y) x₀ v y)
    (hforward : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => w t y)
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r)
    (hGc : ContinuousOn (fun p : ℝ × M =>
      (g p.1).inner p.2 (gradientFun (g p.1) (w p.1) p.2)
        (gradientFun (g p.1) (w p.1) p.2)) (Ioc a b ×ˢ univ))
    (Q : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ r ∈ Ioo a b, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun t => (g t).inner x X Y) (-2 * Q r x (vec2 X Y)) r)
    (hQ : ∀ r ∈ Ioo a b, ∀ (x : M) (V : TangentSpace I x),
      Q r x (vec2 V V) ≤ metricRicciAt (g r) x (vec2 V V)) :
    let F := 2 * (b-a) * ∫ y,
      (manifoldDensityScore I (fun z y => k z a y) x₀ v y)^2 ∂(ν x₀ a : Measure M)
    let G := (g b).inner x₀ (gradientFun (g b) (w b) x₀) (gradientFun (g b) (w b) x₀)
    let D (r : ℝ) := ∫ y, 2 * normSq0S (g r) y 2 (hessTensorAt (g r) (w r) y) +
      2 * (metricRicciAt (g r) y
        (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)) -
        Q r y (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)))
        ∂(ν x₀ r : Measure M)
    w b x₀ = 0 ∧ (g b).inner x₀ v (gradientFun (g b) (w b) x₀) = F ∧
    0 ≤ F ∧ G ≤ F ∧ F ≤ (g b).inner x₀ v v ∧
    IntervalIntegrable (fun r => (r-a) * D r) volume a b ∧
    (∫ r in a..b, (r-a) * D r) = (b-a) * (F-G) := by
  let q := manifoldDensityScore I (fun z y => k z a y) x₀ v
  let J := ∫ y, (q y)^2 ∂(ν x₀ a : Measure M)
  let F := 2 * (b-a) * J
  let G := (g b).inner x₀ (gradientFun (g b) (w b) x₀) (gradientFun (g b) (w b) x₀)
  obtain ⟨_hp, hc, hz, _hmd, hgrad, hsquare⟩ := adjoint_family_frozen_score_terminal
    hab x₀ v (2*(b-a)) g hg k w hk hw hwc hk₀ hheat ν hν hleft hright hνa hka hkpos hwa hforward
  have hgF : (g b).inner x₀ v (gradientFun (g b) (w b) x₀) = F := by
    simpa only [F, J, q, pow_two] using hgrad v
  have hF0 : 0 ≤ F := mul_nonneg (by positivity) (integral_nonneg fun y => sq_nonneg (q y))
  have hmean : (∫ y, w a y ∂(ν x₀ a : Measure M)) = 0 := by
    rw [hwa, integral_const_mul, hc, mul_zero]
  have hr := adjoint_density_reverse_poincare hab x₀ g hg (k x₀) w (hk x₀) hw hwc
    (hk₀ x₀) (hheat x₀) (ν x₀) (hν x₀) (hleft x₀) (hright x₀) hforward hGc Q hgdot hQ
  rw [hsquare, hmean, zero_pow (by decide), sub_zero] at hr
  have hGF : G ≤ F := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * (b-a) by positivity)).mp
    change 2 * (b-a) * G ≤ 2 * (b-a) * F
    dsimp only [G, F, J, q] at *
    nlinarith [hr]
  have hFV : F ≤ (g b).inner x₀ v v := by
    have hcs := DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
      (g b) x₀ v (gradientFun (g b) (w b) x₀)
    rw [hgF] at hcs
    have hV := metric_inner_self_nonneg (g b) x₀ v
    by_cases hf : F = 0
    · simpa only [hf] using hV
    · have hfpos : 0 < F := lt_of_le_of_ne hF0 (Ne.symm hf)
      apply (mul_le_mul_iff_of_pos_right hfpos).mp
      have h := mul_le_mul_of_nonneg_left hGF hV
      dsimp only [G] at h
      nlinarith
  have hd := adjoint_density_reverse_gradient_deficit_intrinsic hab g hg (k x₀) w
    (hk x₀) hw hwc (hk₀ x₀) (hheat x₀) (ν x₀) (diracProba x₀).toFiniteMeasure
    (hν x₀) (hleft x₀) (hright x₀) hforward hGc Q hgdot hQ
  have hwb : Continuous (w b) := hwc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hab.le, le_rfl⟩, mem_univ y⟩)
  have hGb : Continuous (fun y =>
      (g b).inner y (gradientFun (g b) (w b) y) (gradientFun (g b) (w b) y)) :=
    hGc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨⟨hab, le_rfl⟩, mem_univ y⟩)
  have hdir : ((diracProba x₀).toFiniteMeasure : Measure M) = Measure.dirac x₀ := rfl
  dsimp only at hd
  rw [hdir, integral_dirac' _ _ (hwb.fun_pow 2).stronglyMeasurable,
    integral_dirac' _ _ hGb.stronglyMeasurable, hz, zero_pow (by decide), sub_zero,
    hsquare] at hd
  refine ⟨hz, hgF, hF0, hGF, hFV, hd.1, ?_⟩
  dsimp only [F, G, J, q] at *
  nlinarith [hd.2]

/-- Two actual normalized score heat potentials have exact Fisher space-time Gram average. -/
theorem adjoint_family_normalized_score_gram
    {a b : ℝ} (hab : a < b) (x₀ : M) (v₁ v₂ : TangentSpace I x₀)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k : M → ℝ → M → ℝ) (w u : ℝ → M → ℝ)
    (hk : ∀ z : M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k z p.1 p.2) (Ioo a b ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ioo a b ×ˢ univ))
    (huc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ))
    (hk₀ : ∀ z : M, ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k z r y)
    (hheat : ∀ z : M, ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k z t y)
      (-laplacian (LeviCivita (g r)) (g r) (k z r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k z r y) r)
    (ν : M → ℝ → FiniteMeasure M)
    (hν : ∀ z : M, ∀ r ∈ Ioo a b, (ν z r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k z r y)))
    (hleft : ∀ z, Tendsto (ν z) (𝓝[>] a) (𝓝 (ν z a)))
    (hright : ∀ z, Tendsto (ν z) (𝓝[<] b) (𝓝 (diracProba z).toFiniteMeasure))
    (hνa : ∀ z, (ν z a : Measure M) =
      (riemannianMeasureFamily g a).withDensity (fun y => ENNReal.ofReal (k z a y)))
    (hka : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) 1 (fun z : M × M => k z.1 a z.2))
    (hkpos : ∀ z y, 0 < k z a y)
    (hwa : w a = fun y => (2*(b-a)) * manifoldDensityScore I (fun z y => k z a y) x₀ v₁ y)
    (hua : u a = fun y => (2*(b-a)) * manifoldDensityScore I (fun z y => k z a y) x₀ v₂ y)
    (hforward : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => w t y)
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r)
    (hforwardu : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => u t y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r) :
    IntervalIntegrable (fun r => ∫ y,
      (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (u r) y)
        ∂(ν x₀ r : Measure M)) volume a b ∧
    (∫ r in a..b, ∫ y,
      (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (u r) y)
        ∂(ν x₀ r : Measure M)) =
      (b-a) * (2 * (b-a) * ∫ y,
        manifoldDensityScore I (fun z y => k z a y) x₀ v₁ y *
        manifoldDensityScore I (fun z y => k z a y) x₀ v₂ y ∂(ν x₀ a : Measure M)) := by
  have hwzero := (adjoint_family_frozen_score_terminal hab x₀ v₁ (2*(b-a))
    g hg k w hk hw hwc hk₀ hheat ν hν hleft hright hνa hka hkpos hwa hforward).2.2.1
  have huzero := (adjoint_family_frozen_score_terminal hab x₀ v₂ (2*(b-a))
    g hg k u hk hu huc hk₀ hheat ν hν hleft hright hνa hka hkpos hua hforwardu).2.2.1
  have h := adjoint_density_mixed_heat_energy hab g hg (k x₀) w u (hk x₀) hw hu huc hwc
    (hk₀ x₀) (hheat x₀) (ν x₀) (diracProba x₀).toFiniteMeasure
    (hν x₀) (hleft x₀) (hright x₀) hforward hforwardu
  have hwb : Continuous (w b) := hwc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hab.le, le_rfl⟩, mem_univ y⟩)
  have hub : Continuous (u b) := huc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hab.le, le_rfl⟩, mem_univ y⟩)
  have hdir : ((diracProba x₀).toFiniteMeasure : Measure M) = Measure.dirac x₀ := rfl
  rw [hdir, integral_dirac' (fun y => w b y * u b y) x₀ (hwb.mul hub).stronglyMeasurable,
    hwzero, huzero, mul_zero, sub_zero] at h
  have hi : (∫ y, w a y * u a y ∂(ν x₀ a : Measure M)) = (2*(b-a))^2 * ∫ y,
      manifoldDensityScore I (fun z y => k z a y) x₀ v₁ y *
      manifoldDensityScore I (fun z y => k z a y) x₀ v₂ y ∂(ν x₀ a : Measure M) := by
    rw [hwa, hua, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  rw [hi] at h
  exact ⟨h.1, by nlinarith [h.2]⟩

end DifferentialGeometry.Analysis.Parabolic
