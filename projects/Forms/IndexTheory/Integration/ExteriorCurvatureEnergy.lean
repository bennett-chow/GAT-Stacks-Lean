import IndexTheory.Geometry.ExteriorRiemannDecay
import IndexTheory.Integration.ExteriorMetricVolumeComparison
import IndexTheory.Integration.EuclideanOpenPowerTail
import IndexTheory.Geometry.EulerDensity4

/-! # Actual finite curvature energy and quantitative exterior tails -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry Metric
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal
namespace IndexTheory
private local instance : MeasurableSpace Euclidean4 := borel Euclidean4
private local instance : BorelSpace Euclidean4 := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens Euclidean4) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens Euclidean4) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens Euclidean4) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ,Euclidean4) U.isOpen)

private local instance : NormedAddCommGroup (Euclidean4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Euclidean4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Exterior C² coefficient decay implies integrability of the actual full
Riemann tensor squared norm and the quantitative O(R^(-2τ)) tail bound for the
actual metric measure. No curvature-energy or measure-comparison input is used. -/
theorem exists_riemannNormSq_integrable_tail_of_coefficient_decay
    (U : TopologicalSpace.Opens Euclidean4)
    (g : SmoothRiemannianMetric 𝓘(ℝ,Euclidean4) U)
    {C τ R₀ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, R₀ ≤ ‖(x : Euclidean4)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
        (show Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : Euclidean4)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ 0 ≤ D ∧ ∀ R : ℝ, R₁ ≤ R →
      IntegrableOn (riemannNormSq g) {x : U | R < ‖(x : Euclidean4)‖}
        (riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) g) ∧
      (∫ x : U in {x : U | R < ‖(x : Euclidean4)‖}, riemannNormSq g x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) g) ≤ D * R ^ (-2*τ) := by
  obtain ⟨S,D,hS,hS₁,hD,hcurv⟩ :=
    exists_late_normSq_metricRm04At_decay_of_coefficient_decay U g hC hτ hdecay
  have hz (x : U) (hx : R₀ ≤ ‖(x : Euclidean4)‖) :
      ‖metricCoefficientsOnOpen U g x -
        (show Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ from innerSL ℝ)‖ ≤
        C * ‖(x : Euclidean4)‖ ^ (-τ) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] using hdecay 0 (by omega) x hx
  obtain ⟨T,_,hvol⟩ := exists_late_volumeMeasure_comparison_of_coefficient_decay U g hτ hz
  let B := 4 * (volume : Measure Euclidean4).real (ball 0 1) / (2*τ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨max S T,D*4*B,hS.trans (le_max_left _ _),hS₁.trans (le_max_left _ _),
    by positivity,fun R hR => ?_⟩
  have hRS : S ≤ R := (le_max_left _ _).trans hR
  have hRT : T ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (hS₁.trans hRS)
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) g
  let ν := riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U)
    ((euclideanMetric (E := Euclidean4)).restrictOpen U)
  let s : Set U := {x : U | R < ‖(x : Euclidean4)‖}
  let p : U → ℝ := fun x => ‖(x : Euclidean4)‖ ^ (-(2*τ+4))
  have hα : (Module.finrank ℝ Euclidean4 : ℝ) < 2*τ+4 := by
    simp only [Euclidean4,finrank_euclideanSpace_fin]
    norm_num
    linarith
  have hdom : μ.restrict s ≤ (4:ℝ≥0∞) • ν.restrict s := by
    have hv := hvol R hRT
    norm_num [Euclidean4,finrank_euclideanSpace_fin] at hv
    exact hv
  have hflat : Integrable p (ν.restrict s) := integrableOn_rpow_norm_flatOpen U hα hRpos
  have hscaled : Integrable p ((4:ℝ≥0∞) • ν.restrict s) := hflat.smul_measure (by norm_num)
  have hp : Integrable p (μ.restrict s) := hscaled.mono_measure hdom
  have hpn (x : U) : 0 ≤ p x := Real.rpow_nonneg (norm_nonneg _) _
  have hfn (x : U) : 0 ≤ riemannNormSq g x := normSq0S_nonneg g x 4 _
  have hf : AEStronglyMeasurable (riemannNormSq g) (μ.restrict s) :=
    (riemannNormSq_contMDiff g).continuous.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ.restrict s, ‖riemannNormSq g x‖ ≤ D*p x := by
    filter_upwards [self_mem_ae_restrict
      ((isOpen_lt continuous_const continuous_subtype_val.norm).measurableSet)] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hfn x)]
    have hh := hcurv x (hRS.trans hx.le)
    have he : -2*τ-4 = -(2*τ+4) := by ring
    simpa only [riemannNormSq,p,he] using hh
  have hint : Integrable (riemannNormSq g) (μ.restrict s) :=
    (hp.const_mul D).mono' hf hbound
  refine ⟨hint,?_⟩
  have htail : (∫ x, p x ∂ν.restrict s) ≤ B*R^(-2*τ) := by
    have ht := integral_rpow_norm_flatOpen_le U hα hRpos
    have he : (4:ℝ)-(2*τ+4) = -2*τ := by ring
    have hd : (2*τ+4)-(4:ℝ) = 2*τ := by ring
    simpa only [Euclidean4,finrank_euclideanSpace_fin,Nat.cast_ofNat,he,hd,p,B,ν,s] using ht
  calc
    _ = ∫ x, ‖riemannNormSq g x‖ ∂μ.restrict s := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (Real.norm_of_nonneg (hfn x)).symm
    _ ≤ ∫ x, D*p x ∂μ.restrict s := integral_mono_ae hint.norm (hp.const_mul D) hbound
    _ = D * ∫ x, p x ∂μ.restrict s := integral_const_mul _ _
    _ ≤ D * ∫ x, p x ∂((4:ℝ≥0∞) • ν.restrict s) := mul_le_mul_of_nonneg_left
      (integral_mono_measure hdom (Eventually.of_forall hpn) hscaled) hD
    _ = D*(4*∫ x, p x ∂ν.restrict s) := by rw [integral_smul_measure]; norm_num
    _ ≤ D*(4*(B*R^(-2*τ))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htail (by norm_num)) hD
    _ = _ := by ring

end IndexTheory
