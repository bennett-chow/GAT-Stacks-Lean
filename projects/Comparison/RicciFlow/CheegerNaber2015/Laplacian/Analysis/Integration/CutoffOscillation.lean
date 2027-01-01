/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.GreenCentered
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianMeasure

/-! Actual correction-measure mass from oscillation and a supplied smooth cutoff. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine compact cutoff turns the Laplacian test of a continuous function
into its centered L1 oscillation; smoothness of the function is unnecessary. -/
theorem integral_mul_laplacian_le_oscillation_cutoff
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : Continuous u)
    (η : C^∞⟮I, M; ℝ⟯) {K : Set M} (hK : IsCompact K)
    (hηK : tsupport (η : M → ℝ) ⊆ K)
    {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) (c : ℝ) :
    (∫ x, u x * ΔG g η x ∂riemannianVolumeMeasure I M g) ≤
      D * ∫ x in K, |u x - c| ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hηc : HasCompactSupport (η : M → ℝ) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hηK
  have hΔc : HasCompactSupport (ΔG g η) :=
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g η hηc)
  have hΔint : Integrable (ΔG g η) μ :=
    (Δ_g_contMDiff g η).continuous.integrable_of_hasCompactSupport hΔc
  have huint : Integrable (fun x => u x * ΔG g η x) μ :=
    (hu.mul (Δ_g_contMDiff g η).continuous).integrable_of_hasCompactSupport hΔc.mul_left
  have hcint : Integrable (fun x => ΔG g η x * (u x - c)) μ :=
    ((Δ_g_contMDiff g η).continuous.mul
      (hu.sub continuous_const)).integrable_of_hasCompactSupport hΔc.mul_right
  have hzero : (∫ x, ΔG g η x ∂μ) = 0 := by
    have hh := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
      (contMDiff_const (c := (1 : ℝ))) η.contMDiff hηc
    change (∫ x, g.inner x (gradFun g (fun _ : M => (1 : ℝ)) x) (gradFun g η x)
      ∂μ) = -∫ x, 1 * ΔG g η x ∂μ at hh
    simp only [Geometry.Operator.gradFun_const, map_zero, _root_.zero_apply,
      integral_zero, one_mul] at hh
    exact neg_eq_zero.mp hh.symm
  have hcenter : (∫ x, u x * ΔG g η x ∂μ) =
      ∫ x, ΔG g η x * (u x - c) ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub (by simpa only [mul_comm] using huint) (hΔint.mul_const c),
      integral_mul_const, hzero, zero_mul, sub_zero]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  have hoff (x : M) (hx : x ∉ K) : η x = 0 ∧ ΔG g η x = 0 := by
    have hn : x ∉ tsupport (η : M → ℝ) := fun h => hx (hηK h)
    refine ⟨image_eq_zero_of_notMem_tsupport hn, ?_⟩
    change ΔG g ⟨η, η.contMDiff⟩ x = 0
    rw [Δ_g_congr_of_eventuallyEq g η.contMDiff contMDiff_const
      (notMem_tsupport_iff_eventuallyEq.mp hn)]
    exact Δ_g_const g 0 x
  have herr : (∫ x, ΔG g η x * (u x - c) ∂μ) ≤
      D * ∫ x in K, |u x - c| ∂μ := by
    have heq : (∫ x, ΔG g η x * (u x - c) ∂μ) =
        ∫ x in K, ΔG g η x * (u x - c) ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [(hoff x hx).2, zero_mul]
    rw [heq, ← integral_const_mul]
    apply setIntegral_mono_on hcint.integrableOn
      ((continuous_const.mul (hu.sub continuous_const).abs).continuousOn.integrableOn_compact hK)
      hK.measurableSet
    intro x hx
    calc
      _ ≤ |ΔG g η x| * |u x - c| := by
        simpa only [abs_mul] using le_abs_self (ΔG g η x * (u x - c))
      _ ≤ _ := mul_le_mul_of_nonneg_right (hΔ x hx) (abs_nonneg _)
  exact hcenter.le.trans herr
end DifferentialGeometry
