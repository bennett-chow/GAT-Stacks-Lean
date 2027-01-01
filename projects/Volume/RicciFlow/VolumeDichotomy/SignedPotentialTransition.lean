/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ScalarCompactTestAdjoint
import RicciFlow.VolumeDichotomy.SignedGlobalCorrection

/-! # The fixed compact potential transition costs only bounded weights

Source: VolumeDichotomy02.tex, proof of Lemma signed, localization paragraph.
The Gaussian adjoint transfers every derivative off the compact inner piece.
No uniform second derivative of the regularized lower gap is required.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem compact_gaussianTranspose_bound {X : Type*} [TopologicalSpace X]
    (f S : X → ℝ) (hf : Continuous f) (hS : Continuous S)
    {K : Set X} (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 4 ≤ T → ∀ x ∈ K,
      |gaussianTranspose f S T x| ≤ D := by
  obtain ⟨A,hA⟩ := hK.bddAbove_image hf.abs.continuousOn
  obtain ⟨B,hB⟩ := hK.bddAbove_image hS.abs.continuousOn
  let C := max 1 (max A B)
  have hC : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨(5 + 7 * C) * Real.exp C,by positivity,?_⟩
  intro T hT x hx
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  have hTi1 : T⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
  have hfC : |f x| ≤ C := (hA ⟨x,hx,rfl⟩).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hSC : |S x| ≤ C := (hB ⟨x,hx,rfl⟩).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have h1 : |1 - T⁻¹| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hfx : |T⁻¹ * f x| ≤ C := by
    rw [abs_mul,abs_of_nonneg hTi]
    exact (mul_le_mul_of_nonneg_right hTi1 (abs_nonneg _)).trans (by simpa using hfC)
  have hSx : |(1 - T⁻¹) * S x| ≤ C := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (by simpa using hSC)
  have hin : |2 - T⁻¹ * f x - (1 - T⁻¹) * S x| ≤ 2 + 2 * C := by
    calc
      _ ≤ |2 - T⁻¹ * f x|+|(1 - T⁻¹) * S x| := abs_sub _ _
      _ ≤ (|2|+|T⁻¹ * f x|)+|(1 - T⁻¹) * S x| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ 2 + 2 * C := by rw [show |(2:ℝ)| = 2 by norm_num]; linarith
  have hout : |(1 - S x) - (1 - T⁻¹) * (2 - T⁻¹ * f x - (1 - T⁻¹) * S x)| ≤ 5 + 7 * C := by
    calc
      _ ≤ |1 - S x|+|(1 - T⁻¹) * (2 - T⁻¹ * f x - (1 - T⁻¹) * S x)| := abs_sub _ _
      _ ≤ (1 + C) + (2 + 2 * C) := by
        apply add_le_add
        · exact (abs_sub _ _).trans (by simpa using add_le_add_left hSC 1)
        · rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (by simpa using hin)
      _ ≤ _ := by linarith
  have he : gaussianWeight f T x ≤ Real.exp C := by
    apply Real.exp_le_exp.mpr
    have hneg : -f x ≤ |f x| := neg_le_abs _
    have hmul := mul_le_mul_of_nonneg_left hneg hTi
    change T⁻¹ * -f x ≤ T⁻¹ * |f x| at hmul
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_right hTi1 (abs_nonneg (f x))]
  unfold gaussianTranspose
  rw [abs_mul,abs_of_pos (show 0 < gaussianWeight f T x from Real.exp_pos _)]
  exact mul_le_mul hout he (le_of_lt (Real.exp_pos _)) (by positivity)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A fixed compact region costs O(1), uniformly over all smooth weights
with the same value bound and all T≥4. Derivatives of the weights are absent. -/
theorem compact_calibration_gaussian_uniform_bound
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : C^∞⟮I, M; ℝ⟯) (B T : ℝ),
      0 ≤ B → 4 ≤ T → Function.support (u : M → ℝ) ⊆ K →
      (∀ x ∈ K, |u x| ≤ B) →
      |∫ x, calibrationOperator g f u x * gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤ C * B := by
  obtain ⟨D,hD,hbound⟩ := compact_gaussianTranspose_bound (f : M → ℝ)
    (metricScalarAt g) f.contMDiff.continuous (metricScalar_smooth g).continuous hK
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  refine ⟨D * μ.real K,mul_nonneg hD (measureReal_nonneg),?_⟩
  intro u B T hB hT hs hu
  have hc := HasCompactSupport.of_support_subset_isCompact hK hs
  rw [integral_calibrationOperator_gaussianWeight hn hdim u hc T]
  unfold transposePairing
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => by
    have hz : u x = 0 := by
      by_contra hh
      exact hx (hs hh)
    rw [hz,zero_mul])]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := μ) hK.measure_lt_top
    (fun x hx => (show ‖u x * gaussianTranspose (f : M → ℝ) (metricScalarAt g) T x‖ ≤ B * D from by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hu x hx) (hbound T hT x hx) (abs_nonneg _) hB))
  rw [Real.norm_eq_abs] at hb
  nlinarith only [hb]

end RicciFlow.VolumeDichotomy
