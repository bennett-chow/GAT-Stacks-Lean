/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalShiftedRicciCutoffEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! Local shifted Ricci energy on a set, from an actual compact Laplacian cutoff. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The actual shifted Ricci energy on S is controlled by local gradient-energy
oscillation on K. A Ricci lower bound makes the cutoff energy nonnegative;
smoothness and harmonicity are required only on the open buffer U. -/
theorem setIntegral_shifted_ricci_le_of_contMDiffOn_harmonic_cutoff
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ} {S K U : Set M}
    (hS : MeasurableSet S) (hK : IsCompact K) (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hφK : tsupport φ ⊆ K) (hKU : K ⊆ U)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hφone : EqOn φ (fun _ => 1) S)
    {D κ : ℝ} (hκ : 0 ≤ κ) (hΔ : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hRic : ricciBoundedBelowOn g (tsupport φ) (-κ)) (c : ℝ) :
    let μ := riemannianVolumeMeasure I M g
    let e := normGradSqFun g u
    let Q := fun x => ricciTensor g x (gradFun g u x) (gradFun g u x) + κ * e x
    IntegrableOn Q S μ ∧ (∫ x in S, Q x ∂μ) ≤
      D / 2 * (∫ x in K, |e x - c| ∂μ) + κ * (∫ x in K, e x ∂μ) := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let e := normGradSqFun g u
  let Q := fun x => ricciTensor g x (gradFun g u x) (gradFun g u x) + κ * e x
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have he : ContinuousOn e K := (contMDiffOn_inner_gradFun g hU hu hu).continuousOn.mono hKU
  have hcut := integral_cutoff_shifted_ricci_le_of_contMDiffOn_harmonic
    g hK hU hKU hu hφ hφK hφ0 hharm κ c
  change Integrable (fun x => φ x * Q x) μ ∧
    (∫ x, φ x * Q x ∂μ) ≤ (1 / 2 : ℝ) *
      (∫ x, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ) + κ * (∫ x, φ x * e x ∂μ) at hcut
  have hQeq : EqOn (fun x => φ x * Q x) Q S := by
    intro x hx
    change φ x * Q x = Q x
    rw [hφone hx, one_mul]
  have hint : IntegrableOn Q S μ := hcut.1.integrableOn.congr_fun hQeq hS
  have hnonneg (x : M) : 0 ≤ φ x * Q x := by
    by_cases hx : x ∈ tsupport φ
    · have hr := hRic x hx (gradFun g u x)
      change -κ * e x ≤ _ at hr
      apply mul_nonneg (hφ0 x)
      dsimp only [Q]
      linarith
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hzero (x : M) (hx : x ∉ K) : φ x = 0 ∧ ΔG g ⟨φ, hφ⟩ x = 0 := by
    have hxφ : x ∉ tsupport φ := fun hh => hx (hφK hh)
    refine ⟨image_eq_zero_of_notMem_tsupport hxφ, ?_⟩
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxφ] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [Δ_g_congr_of_eventuallyEq g hφ contMDiff_const hev]
    exact Δ_g_const g 0 x
  have herror : (∫ x, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ) ≤
      D * ∫ x in K, |e x - c| ∂μ := by
    have heq : (∫ x, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ) =
        ∫ x in K, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [(hzero x hx).2, abs_zero, zero_mul]
    rw [heq, ← integral_const_mul]
    apply setIntegral_mono_on
      (((Δ_g_contMDiff g ⟨φ, hφ⟩).continuous.abs.continuousOn.mul
        ((he.sub continuousOn_const).abs)).integrableOn_compact hK)
      ((continuousOn_const.mul ((he.sub continuousOn_const).abs)).integrableOn_compact hK)
      hK.measurableSet
    intro x hx
    exact mul_le_mul_of_nonneg_right (hΔ x hx) (abs_nonneg _)
  have henergy : (∫ x, φ x * e x ∂μ) ≤ ∫ x in K, e x ∂μ := by
    have heq : (∫ x, φ x * e x ∂μ) = ∫ x in K, φ x * e x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [(hzero x hx).1, zero_mul]
    rw [heq]
    apply setIntegral_mono_on ((hφ.continuous.continuousOn.mul he).integrableOn_compact hK)
      (he.integrableOn_compact hK) hK.measurableSet
    intro x _
    exact mul_le_of_le_one_left (normGradSqFun_nonneg g u x) (hφ1 x)
  refine ⟨hint, ?_⟩
  change (∫ x in S, Q x ∂μ) ≤ D / 2 * (∫ x in K, |e x - c| ∂μ) +
    κ * (∫ x in K, e x ∂μ)
  calc
    _ = ∫ x in S, φ x * Q x ∂μ := (setIntegral_congr_fun hS hQeq).symm
    _ ≤ ∫ x, φ x * Q x ∂μ :=
      setIntegral_le_integral hcut.1 (Eventually.of_forall hnonneg)
    _ ≤ _ := hcut.2.trans (by
      have ha := mul_le_mul_of_nonneg_left herror (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      have hb := mul_le_mul_of_nonneg_left henergy hκ
      nlinarith)

/-- Canonical conditioning normalizes the actual local shifted Ricci estimate.
The original relative volume factor is retained explicitly. -/
theorem integral_cond_shifted_ricci_le_of_contMDiffOn_harmonic_cutoff
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ} {S K U : Set M}
    (hS : MeasurableSet S) (hK : IsCompact K) (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hφK : tsupport φ ⊆ K) (hKU : K ⊆ U)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hφone : EqOn φ (fun _ => 1) S)
    {D κ : ℝ} (hκ : 0 ≤ κ) (hΔ : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hRic : ricciBoundedBelowOn g (tsupport φ) (-κ))
    (hS0 : riemannianVolumeMeasure I M g S ≠ 0) (c : ℝ) :
    let μ := riemannianVolumeMeasure I M g
    let e := normGradSqFun g u
    let Q := fun x => ricciTensor g x (gradFun g u x) (gradFun g u x) + κ * e x
    Integrable Q μ[|S] ∧ (∫ x, Q x ∂μ[|S]) ≤ μ.real K / μ.real S *
      (D / 2 * (∫ x, |e x - c| ∂μ[|K]) + κ * (∫ x, e x ∂μ[|K])) := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let e := normGradSqFun g u
  let Q := fun x => ricciTensor g x (gradFun g u x) (gradFun g u x) + κ * e x
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hSK : S ⊆ K := by
    intro x hx
    apply hφK
    apply subset_tsupport φ
    change φ x ≠ 0
    rw [hφone hx]
    exact one_ne_zero
  have hK0 : μ K ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hS0).trans_le (measure_mono hSK))
  have hKfin : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hSfin : μ S ≠ ⊤ := ((measure_mono hSK).trans_lt hK.measure_lt_top).ne
  have hSr : (μ S).toReal ≠ 0 := (ENNReal.toReal_pos hS0 hSfin).ne'
  have hKr : (μ K).toReal ≠ 0 := (ENNReal.toReal_pos hK0 hKfin).ne'
  have hmean (A : Set M) (f : M → ℝ) :
      (∫ x, f x ∂μ[|A]) = (μ A).toReal⁻¹ * ∫ x in A, f x ∂μ := by
    simp only [ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul]
  have hb := setIntegral_shifted_ricci_le_of_contMDiffOn_harmonic_cutoff
    g hS hK hU hu hφ hφK hKU hφ0 hφ1 hφone hκ hΔ hharm hRic c
  have hint : Integrable Q μ[|S] := by
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hb.1.to_average
  refine ⟨hint, ?_⟩
  change (∫ x, Q x ∂μ[|S]) ≤ μ.real K / μ.real S *
    (D / 2 * (∫ x, |e x - c| ∂μ[|K]) + κ * (∫ x, e x ∂μ[|K]))
  simp only [hmean, Measure.real]
  calc
    _ ≤ (μ S).toReal⁻¹ *
        (D / 2 * (∫ x in K, |e x - c| ∂μ) + κ * (∫ x in K, e x ∂μ)) :=
      mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ = _ := by field_simp
end DifferentialGeometry
