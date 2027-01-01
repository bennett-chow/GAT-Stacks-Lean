/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerLocalEnergy
import RicciFlow.Analysis.Elliptic.LocalBochner

/-! # Actual gradient energy on an inner spatial set -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local Caccioppoli control of the actual gradient on an inner compact
set and later time slab. The cutoff is only locally Lipschitz, but equals one
on an open neighborhood of the inner set. -/
theorem damped_inner_gradient_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b C L θ B D : ℝ} (hg : LocallySmoothOn g (Icc a b))
    (hL : 0 < L) (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    {K : Set M} (hK : IsCompact K) (hwK : tsupport w ⊆ K)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ tsupport w,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x - θ * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ tsupport w,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ)
    (hgrad : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w,
      (g t).inner x (gradientFun (g t) w x) (gradientFun (g t) w x) ≤ B)
    {χ χ' : ℝ → ℝ} (hχ : ContinuousOn χ (Icc a b))
    (hχ' : ContinuousOn χ' (Icc a b))
    (hdχ : ∀ t ∈ Ioo a b, HasDerivAt χ (χ' t) t) (hbottom : χ a = 0)
    (hχ01 : ∀ t ∈ Icc a b, χ t ∈ Icc 0 1)
    (hderiv : ∀ t ∈ Icc a b, χ' t ≤ D)
    {c : ℝ} (hc : c ∈ Icc a b)
    {U V : Set M} (hU : IsOpen U) (hV : IsCompact V) (hVU : V ⊆ U)
    (hwone : ∀ x ∈ U, w x = 1) (hχone : ∀ t ∈ Icc c b, χ t = 1) :
    (∫ t in c..b, ∫ x in V, (g t).inner x
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)
      ∂riemannianVolumeMeasure I M (g t)) ≤
      (B + D) * (∫ t in a..b, ∫ x in K, u t x ^ 2
        ∂riemannianVolumeMeasure I M (g t)) := by
  have hab : a ≤ b := hc.1.trans hc.2
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hwK
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hlap := (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    g hg.contMDiffOn hu).continuousOn
  obtain ⟨_, _, hEc, hEi⟩ := local_energy_continuousOn_closed_interval
    q g hg hL hw hw0 hwc u hu.continuousOn hs hlap hlower hupper
  let E (t : ℝ) := ∫ x, (g t).inner x
    (gradientFun (g t) (fun y => u t y * w y) x)
    (gradientFun (g t) (fun y => u t y * w y) x)
    ∂riemannianVolumeMeasure I M (g t)
  let F (t : ℝ) := ∫ x in V, (g t).inner x
    (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)
    ∂riemannianVolumeMeasure I M (g t)
  have hFc : ContinuousOn F (Icc a b) :=
    Integration.Measure.continuousOn_setIntegral_moving_volume_compact hg isCompact_Icc q hV
      ((RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
        g hg.contMDiffOn hu).continuousOn.mono (prod_mono_right (subset_univ V)))
  have hFE (t : ℝ) (ht : t ∈ Icc a b) : F t ≤ E t := by
    have heq (x : M) (hx : x ∈ V) :
        gradientFun (g t) (fun y => u t y * w y) x = gradientFun (g t) (u t) x := by
      apply RicciFlow.Analysis.Elliptic.gradientFun_eq_of_eventuallyEq
      filter_upwards [hU.mem_nhds (hVU hx)] with y hy
      simp only [hwone y hy, mul_one]
    calc
      F t = ∫ x in V, (g t).inner x
          (gradientFun (g t) (fun y => u t y * w y) x)
          (gradientFun (g t) (fun y => u t y * w y) x)
          ∂riemannianVolumeMeasure I M (g t) := by
        apply setIntegral_congr_fun hV.measurableSet
        intro x hx
        dsimp only
        rw [heq x hx]
      _ ≤ E t := setIntegral_le_integral (hEi t ht)
        (Filter.Eventually.of_forall (fun x => metric_inner_self_nonneg (g t) x _))
  have hχE : ContinuousOn (fun t => χ t ^ 2 * (2 * E t)) (Icc a b) :=
    (hχ.pow 2).mul (hEc.const_mul 2)
  have hχEi : IntervalIntegrable (fun t => χ t ^ 2 * (2 * E t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hχE.integrableOn_Icc
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
  have hFi : IntervalIntegrable F volume c b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).2 (hFc.mono hsub).integrableOn_Icc
  have hχEic : IntervalIntegrable (fun t => χ t ^ 2 * (2 * E t)) volume c b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).2 (hχE.mono hsub).integrableOn_Icc
  have hinner : 2 * (∫ t in c..b, F t) ≤ ∫ t in a..b, χ t ^ 2 * (2 * E t) := by
    calc
      _ = ∫ t in c..b, 2 * F t := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ t in c..b, χ t ^ 2 * (2 * E t) := by
        apply intervalIntegral.integral_mono_on hc.2 (hFi.const_mul 2) hχEic
        intro t ht
        rw [hχone t ht, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_left (hFE t (hsub ht)) (by norm_num)
      _ ≤ _ := intervalIntegral.integral_mono_interval hc.1 hc.2 le_rfl
        (Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (mul_nonneg
          (by norm_num) (integral_nonneg (fun x => metric_inner_self_nonneg (g t) x _))))) hχEi
  have he := damped_power_local_energy_le q g hg hL (le_refl (1 : ℝ)) hθ hB hD
    w hw hw0 hw1 hK hwK u du hu hdu hd hpos hlower hupper hheat hvol hgrad
    hχ hχ' hdχ hbottom hχ01 hderiv b ⟨hab, le_rfl⟩
  simp only [Real.rpow_one] at he
  have hmass : 0 ≤ χ b ^ 2 * (∫ x, w x ^ 2 * u b x ^ 2
      ∂riemannianVolumeMeasure I M (g b)) :=
    mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  dsimp only [E, F] at hinner ⊢
  linarith only [hinner, he, hmass]

end RicciFlow.Analysis.Parabolic
