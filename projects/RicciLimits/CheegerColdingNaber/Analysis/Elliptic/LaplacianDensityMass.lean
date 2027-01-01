/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.GreenCentered
import CheegerColdingNaber.Analysis.Elliptic.LaplacianMeasure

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

/-- A locally integrable signed Laplacian density with a nonnegative error
has its absolute integral controlled by oscillation and twice the error mass. -/
theorem integral_abs_density_le_oscillation_of_laplacian_cutoff
    (g : SmoothRiemannianMetric I M) {u b ρ : M → ℝ}
    (hu : Continuous u) (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x)
    (hweak : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, u x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        ∫ x, ρ x * φ x ∂riemannianVolumeMeasure I M g)
    (η : C^∞⟮I, M; ℝ⟯) {A K : Set M} (hA : MeasurableSet A) (hK : IsCompact K)
    (hρ : IntegrableOn ρ K (riemannianVolumeMeasure I M g))
    (hlower : ∀ x ∈ K, -b x ≤ ρ x)
    (hηK : tsupport (η : M → ℝ) ⊆ K)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (hηA : ∀ x ∈ A, 1 ≤ η x)
    {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) (c : ℝ) :
    (∫ x in A, |ρ x| ∂riemannianVolumeMeasure I M g) ≤
      D * (∫ x in K, |u x - c| ∂riemannianVolumeMeasure I M g) +
        2 * ∫ x in K, b x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hAK : A ⊆ K := by
    intro x hx
    by_contra hn
    have hz := image_eq_zero_of_notMem_tsupport (fun ht => hn (hηK ht))
    have ha := hηA x hx
    linarith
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
  have hηρ : IntegrableOn (fun x => η x * ρ x) K μ :=
    IntegrableOn.continuousOn_mul η.contMDiff.continuous.continuousOn hρ hK
  have hηabsρ : IntegrableOn (fun x => η x * |ρ x|) K μ :=
    IntegrableOn.continuousOn_mul η.contMDiff.continuous.continuousOn hρ.abs hK
  have hbint : IntegrableOn b K μ := hb.continuousOn.integrableOn_compact hK
  have hρtest : (∫ x in K, η x * ρ x ∂μ) = ∫ x, u x * ΔG g η x ∂μ := by
    rw [hweak η hηc]
    have hoffρ (x : M) (hx : x ∉ K) : ρ x * η x = 0 := by
      rw [(hoff x hx).1, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoffρ]
    apply setIntegral_congr_fun hK.measurableSet
    intro x _
    exact mul_comm _ _
  calc
    (∫ x in A, |ρ x| ∂μ) ≤ ∫ x in A, η x * |ρ x| ∂μ := by
      apply setIntegral_mono_on (IntegrableOn.mono_set hρ.abs hAK) (hηabsρ.mono_set hAK) hA
      intro x hx
      exact le_mul_of_one_le_left (abs_nonneg _) (hηA x hx)
    _ ≤ ∫ x in K, η x * |ρ x| ∂μ :=
      setIntegral_mono_set hηabsρ (Eventually.of_forall fun x =>
        mul_nonneg (hη0 x) (abs_nonneg _)) (Eventually.of_forall hAK)
    _ ≤ ∫ x in K, (η x * ρ x + 2 * b x) ∂μ := by
      apply setIntegral_mono_on hηabsρ (hηρ.add (hbint.const_mul 2)) hK.measurableSet
      intro x hx
      have ha : |ρ x| ≤ ρ x + 2 * b x := by
        apply abs_le.mpr
        constructor <;> linarith [hlower x hx, hb0 x]
      have h1 := mul_le_mul_of_nonneg_left ha (hη0 x)
      have h2 := mul_le_of_le_one_left (hb0 x) (hη1 x)
      simp only [Pi.add_apply]
      nlinarith only [h1, h2]
    _ = (∫ x in K, η x * ρ x ∂μ) + 2 * ∫ x in K, b x ∂μ := by
      rw [integral_add hηρ (hbint.const_mul 2), integral_const_mul]
    _ ≤ _ := by
      rw [hρtest, hcenter]
      exact add_le_add herr le_rfl

end DifferentialGeometry
