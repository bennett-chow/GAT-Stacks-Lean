/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.SpacetimeInterpolation
import RicciFlow.Analysis.Parabolic.WeightedEnergy.LocalEnergyContinuity
import RicciFlow.Analysis.Sobolev.LocalLipschitzExtension
import RicciFlow.Analysis.Sobolev.ConstantMultipleEnergy
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Local Sobolev exponent gain from actual reference energy -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
private theorem energy_mass_and_total_bound
    {F G χ : ℝ → ℝ} {a b κ A : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (hFc : ContinuousOn F (Icc a b)) (hGc : ContinuousOn G (Icc a b))
    (hχ : ContinuousOn χ (Icc a b)) (hF0 : ∀ t, 0 ≤ F t) (hG0 : ∀ t, 0 ≤ G t)
    (henergy : ∀ c ∈ Icc a b, χ c ^ 2 * F c +
      (∫ t in a..c, χ t ^ 2 * (2 * G t)) ≤ A) :
    (∀ t ∈ Icc a b, χ t ^ 2 * F t ≤ A) ∧
    IntegrableOn (fun t => χ t ^ 2 * G t + κ * (χ t ^ 2 * F t)) (Icc a b) ∧
    (∫ t in Icc a b, χ t ^ 2 * G t + κ * (χ t ^ 2 * F t)) ≤
      (1 / 2 + κ * (b - a)) * A := by
  let E (t : ℝ) := χ t ^ 2 * G t + κ * (χ t ^ 2 * F t)
  let τ := volume.restrict (Icc a b)
  have hFc' : ContinuousOn (fun t => χ t ^ 2 * F t) (Icc a b) := (hχ.pow 2).mul hFc
  have hGc' : ContinuousOn (fun t => χ t ^ 2 * G t) (Icc a b) := (hχ.pow 2).mul hGc
  have hEc : ContinuousOn E (Icc a b) := hGc'.add (hFc'.const_mul κ)
  have hEi : Integrable E τ := hEc.integrableOn_Icc
  have hFbound (t : ℝ) (ht : t ∈ Icc a b) : χ t ^ 2 * F t ≤ A := by
    have hn : 0 ≤ ∫ r in a..t, χ r ^ 2 * (2 * G r) :=
      intervalIntegral.integral_nonneg_of_forall ht.1
        (fun r => mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hG0 r)))
    have he := henergy t ht
    change χ t ^ 2 * F t + (∫ r in a..t, χ r ^ 2 * (2 * G r)) ≤ A at he
    linarith only [he, hn]
  have hiF : IntervalIntegrable (fun t => χ t ^ 2 * F t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hFc'.integrableOn_Icc
  have hiG : IntervalIntegrable (fun t => χ t ^ 2 * G t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hGc'.integrableOn_Icc
  have hFint : (∫ t in a..b, χ t ^ 2 * F t) ≤ (b - a) * A := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab hiF intervalIntegrable_const hFbound
  have hGint : (∫ t in a..b, χ t ^ 2 * G t) ≤ A / 2 := by
    have he := henergy b ⟨hab, le_rfl⟩
    have hid : (∫ t in a..b, χ t ^ 2 * (2 * G t)) =
        2 * ∫ t in a..b, χ t ^ 2 * G t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    change χ b ^ 2 * F b + (∫ t in a..b, χ t ^ 2 * (2 * G t)) ≤ A at he
    rw [hid] at he
    nlinarith only [he, mul_nonneg (sq_nonneg (χ b)) (hF0 b)]
  have hEbound : (∫ t, E t ∂τ) ≤ (1 / 2 + κ * (b - a)) * A := by
    change (∫ t in Icc a b, E t) ≤ _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    change (∫ t in a..b, χ t ^ 2 * G t + κ * (χ t ^ 2 * F t)) ≤ _
    rw [intervalIntegral.integral_add hiG (hiF.const_mul κ), intervalIntegral.integral_const_mul]
    have hm := mul_le_mul_of_nonneg_left hFint hκ
    nlinarith only [hGint, hm]
  exact ⟨hFbound, hEi, hEbound⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem cutoff_mass_energy_continuous
    (q : SmoothRiemannianMetric I M) {a b : ℝ} {w : M → ℝ}
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x) (hwc : HasCompactSupport w)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun t => ∫ x, w x ^ 2 * u t x ^ 2
      ∂riemannianVolumeMeasure I M q) (Icc a b) ∧
    ContinuousOn (fun t => ∫ x, q.inner x
      (gradientFun q (fun y => u t y * w y) x)
      (gradientFun q (fun y => u t y * w y) x) ∂riemannianVolumeMeasure I M q) (Icc a b) := by
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hq : LocallySmoothOn (fun _ : ℝ => q) (Icc a b) := by
    intro z _
    exact ⟨univ, univ_mem, fun p => q.inner p.2,
      (q.contMDiff.comp contMDiff_snd).contMDiffOn, fun _ _ _ => rfl⟩
  have hlap := (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    (fun _ => q) hq.contMDiffOn hu).continuousOn
  obtain ⟨hFc, _, hGc, _⟩ := local_energy_continuousOn_closed_interval q (fun _ => q) hq
    (L := 1) (C := 1) zero_lt_one hw hw0 hwc u hu.continuousOn hs hlap
    (fun _ _ _ _ _ => by rw [one_mul]) (fun _ _ _ _ _ => by rw [one_mul])
  exact ⟨hFc, hGc⟩

omit [I.Boundaryless] in
private theorem compact_scalar_powers_integrable
    (q : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x => f x ^ 2) (riemannianVolumeMeasure I M q) ∧
    Integrable (fun x => |f x| ^ p) (riemannianVolumeMeasure I M q) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hc2 : HasCompactSupport (fun x => f x ^ 2) :=
    hfc.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num)
  have hcp : HasCompactSupport (fun x => |f x| ^ p) :=
    hfc.comp_left (g := fun z : ℝ => |z| ^ p)
      (by simp only [abs_zero, Real.zero_rpow hp.ne'])
  have h2 : Continuous (fun x => f x ^ 2) := hf.pow 2
  have hpow : Continuous (fun x => |f x| ^ p) :=
    (Real.continuous_rpow_const hp.le).comp hf.abs
  exact ⟨h2.integrable_of_hasCompactSupport hc2, hpow.integrable_of_hasCompactSupport hcp⟩


/-- A local smooth-test Sobolev estimate and actual endpoint/dissipation energy
bound imply space-time integrability and exponent gain for the same compact
Lipschitz space-time cutoff. The exponent dimension is independent of geometric
dimension. The geometric Sobolev inequality remains an explicit input. -/
theorem local_sobolev_gain_of_reference_energy
    (q : SmoothRiemannianMetric I M) {a b ν S κ A : ℝ}
    (hab : a ≤ b) (hν : 2 < ν) (hS : 0 ≤ S) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * ν / (ν - 2)) ∂riemannianVolumeMeasure I M q) ^ ((ν - 2) / ν) ≤
        S * ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) + κ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    {w : M → ℝ} (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x)
    (hwc : HasCompactSupport w) (hwU : tsupport w ⊆ U)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    {χ : ℝ → ℝ} (hχ : ContinuousOn χ (Icc a b))
    (henergy : ∀ c ∈ Icc a b,
      χ c ^ 2 * (∫ x, w x ^ 2 * u c x ^ 2 ∂riemannianVolumeMeasure I M q) +
      (∫ t in a..c, χ t ^ 2 * (2 * ∫ x, q.inner x
        (gradientFun q (fun y => u t y * w y) x)
        (gradientFun q (fun y => u t y * w y) x) ∂riemannianVolumeMeasure I M q)) ≤ A) :
    Integrable (fun z : ℝ × M => |χ z.1 * (u z.1 z.2 * w z.2)| ^ (2 + 4 / ν))
      ((volume.restrict (Icc a b)).prod (riemannianVolumeMeasure I M q)) ∧
    (∫ t in Icc a b, ∫ x, |χ t * (u t x * w x)| ^ (2 + 4 / ν)
      ∂riemannianVolumeMeasure I M q) ≤
      S * (1 / 2 + κ * (b - a)) * A ^ (1 + 2 / ν) := by
  let μ := riemannianVolumeMeasure I M q
  let τ := volume.restrict (Icc a b)
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let v (t : ℝ) (x : M) := χ t * (u t x * w x)
  let F (t : ℝ) := ∫ x, w x ^ 2 * u t x ^ 2 ∂μ
  let G (t : ℝ) := ∫ x, q.inner x (gradientFun q (fun y => u t y * w y) x)
    (gradientFun q (fun y => u t y * w y) x) ∂μ
  let E (t : ℝ) := χ t ^ 2 * G t + κ * (χ t ^ 2 * F t)
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  obtain ⟨hFc, hGc⟩ := cutoff_mass_energy_continuous q hw hw0 hwc u hu
  have hF0 (t : ℝ) : 0 ≤ F t :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG0 (t : ℝ) : 0 ≤ G t := integral_nonneg fun x => metric_inner_self_nonneg q x _
  obtain ⟨hFbound, hEi, hEbound⟩ := energy_mass_and_total_bound hab hκ
    hFc hGc hχ hF0 hG0 henergy
  have hwcont := Sobolev.continuous_of_chart_locallyLipschitz hw
  have hvcont : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) :=
    (hχ.comp continuousOn_fst (fun _ h => h.1)).mul
      (hu.continuousOn.mul (hwcont.comp continuous_snd).continuousOn)
  have hvm : AEStronglyMeasurable (Function.uncurry v) (τ.prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hvcont.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hvs (t : ℝ) : tsupport (v t) ⊆ tsupport w :=
    tsupport_mul_subset_right.trans tsupport_mul_subset_right
  have hvc (t : ℝ) : HasCompactSupport (v t) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) (hvs t)
  have hvLip (t : ℝ) (ht : t ∈ Icc a b) (α : M) :
      LocallyLipschitzOn (extChartAt I α).target ((v t) ∘ (extChartAt I α).symm) := by
    have hid : v t = fun x => (χ t * u t x) * w x := funext fun x => by dsimp [v]; ring
    rw [hid]
    exact RicciFlow.Analysis.Manifold.locallyLipschitzOn_scalarOnE_mul α
      (contMDiff_const.mul (hs t ht)) (hw α)
  have hv2 (t : ℝ) : (∫ x, v t x ^ 2 ∂μ) = χ t ^ 2 * F t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp [v]; ring
  have hvG (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ x, q.inner x (gradientFun q (v t) x) (gradientFun q (v t) x) ∂μ) = χ t ^ 2 * G t :=
    Sobolev.integral_gradient_energy_const_mul_of_chart_locallyLipschitz q
      (f := fun y => u t y * w y)
      (fun α => RicciFlow.Analysis.Manifold.locallyLipschitzOn_scalarOnE_mul α (hs t ht) (hw α)) _
  have hν0 : 0 < ν := by linarith
  have hcrit : 0 < 2 * ν / (ν - 2) := div_pos (mul_pos (by norm_num) hν0) (by linarith)
  have hvi (t : ℝ) (ht : t ∈ Icc a b) : Integrable (fun x => v t x ^ 2) μ ∧
      Integrable (fun x => |v t x| ^ (2 * ν / (ν - 2))) μ := by
    exact compact_scalar_powers_integrable q
      (Sobolev.continuous_of_chart_locallyLipschitz (hvLip t ht)) (hvc t) hcrit
  have hsobv (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ x, |v t x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤ S * E t := by
    have h := Sobolev.local_sobolev_of_smooth_tests q hU hν hsob
      (hvLip t ht) (hvc t) ((hvs t).trans hwU)
    rw [hv2 t, hvG t ht] at h
    exact h
  obtain ⟨hprod, hgain⟩ := parabolic_spacetime_interpolation_of_sobolev hν hS hvm hEi
    (Eventually.of_forall fun t => add_nonneg (mul_nonneg (sq_nonneg _) (hG0 t))
      (mul_nonneg hκ (mul_nonneg (sq_nonneg _) (hF0 t))))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact (hvi t ht).1)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact (hvi t ht).2)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [hv2 t]; exact hFbound t ht)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hsobv t ht)
  refine ⟨hprod, hgain.trans ?_⟩
  have hm := mul_le_mul_of_nonneg_left hEbound
    (mul_nonneg hS (Real.rpow_nonneg hA (2 / ν)))
  have hpow : A ^ (1 + 2 / ν) = A ^ (2 / ν) * A := by
    rw [add_comm, Real.rpow_add_one' hA (by positivity : 2 / ν + 1 ≠ 0)]
  rw [hpow]
  nlinarith only [hm]

end RicciFlow.Analysis.Parabolic
