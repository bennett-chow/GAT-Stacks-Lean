/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.LocalizedScalarFlux
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Compact weak form of the inner cutoff commutator

All derivatives of the variable regularized weight are removed by the actual
compact Gaussian flux theorem. Only the fixed cutoff is differentiated.
-/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact integrated cutoff error. The cutoff may equal one at infinity;
only its derivatives need to be supported in the fixed compact set. -/
theorem integral_potential_cutoff_commutator
    (g : SmoothRiemannianMetric I M) (f U χ : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    {K : Set M} (hK : IsCompact K)
    (hχ : ∀ x ∉ K, ∃ c : ℝ, (χ : M → ℝ) =ᶠ[𝓝 x] fun _ => c) :
    Integrable (fun x => (calibrationOperator g f (χ * U) x -
      χ x * calibrationOperator g f U x) * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    (∫ x, (calibrationOperator g f (χ * U) x - χ x * calibrationOperator g f U x)*
      gaussianWeight (f : M → ℝ) T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, U x * (laplacian (LeviCivita g) g (χ : M → ℝ) x+
        (1 - 2/T) * g.inner x (gradientFun g f x) (gradientFun g χ x))*
        gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let X := smoothSmul (U : M → ℝ) U.contMDiff (gradG g χ)
  have hz (x : M) (hx : x ∉ K) :
      laplacian (LeviCivita g) g (χ : M → ℝ) x = 0 ∧ gradientFun g χ x = 0 := by
    obtain ⟨c,hc⟩ := hχ x hx
    exact laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g hc
  have hX : HasCompactSupport X := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    by_contra hn
    have hh := (hz x hn).2
    rw [Connection.gradient_eq_gradFun] at hh
    apply hx
    change U x • gradFun g χ x = 0
    rw [hh,smul_zero]
  obtain ⟨hi,he⟩ := integral_gaussianWeightedDivergence_eq_zero g f T X hX
  let D := fun x => U x * (laplacian (LeviCivita g) g (χ : M → ℝ) x+
    (1 - 2/T) * g.inner x (gradientFun g f x) (gradientFun g χ x))*
      gaussianWeight (f : M → ℝ) T x
  have hpair : Continuous (fun x =>
      g.inner x (gradientFun g f x) (gradientFun g χ x)) := by
    change Continuous (fun x => g.inner x (gradG g f x) (gradG g χ x))
    exact
      (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g
        (gradG g f) (gradG g χ)).continuous
  have hDcont : Continuous D := U.contMDiff.continuous.mul
    (((contMDiff_laplacian_leviCivita g χ.contMDiff).continuous).add
      (continuous_const.mul hpair)) |>.mul (gaussianSmoothWeight f T).contMDiff.continuous
  have hDs : HasCompactSupport D := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    by_contra hn
    obtain ⟨hl,hg⟩ := hz x hn
    apply hx
    simp only [D,hl,hg,map_zero,mul_zero,add_zero,zero_mul]
  have hDi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hDcont hDs
  have hp (x : M) : (calibrationOperator g f (χ * U) x-
      χ x * calibrationOperator g f U x) * gaussianWeight (f : M → ℝ) T x =
      D x - 2 * (gaussianWeightedDivergence g f T X x * gaussianWeight (f : M → ℝ) T x) := by
    have h := calibrationOperator_mul_sub_weightedProductDensity_eq_divergence g f U χ T x
    change calibrationOperator g f (χ * U) x - weightedProductDensity g f U χ T x =
      -2 * gaussianWeightedDivergence g f T X x at h
    unfold weightedProductDensity at h
    dsimp only [D]
    linear_combination gaussianWeight (f : M → ℝ) T x * h
  constructor
  · exact (hDi.sub (hi.const_mul 2)).congr (Eventually.of_forall fun x => (hp x).symm)
  · simp_rw [hp]
    rw [integral_sub hDi (hi.const_mul 2),integral_const_mul,he,mul_zero,sub_zero]

/-- After compact flux cancellation, only value bounds for U are needed.
All differentiated quantities on the right concern the fixed cutoff. -/
theorem potential_cutoff_commutator_bound
    (g : SmoothRiemannianMetric I M) (f χ : C^∞⟮I, M; ℝ⟯)
    {K : Set M} (hK : IsCompact K)
    (hgerm : ∀ x ∉ K, ∃ c : ℝ, (χ : M → ℝ) =ᶠ[𝓝 x] fun _ => c)
    {L H R : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hLap : ∀ x ∈ K, |laplacian (LeviCivita g) g (χ : M → ℝ) x| ≤ L)
    (hPair : ∀ x ∈ K,
      |g.inner x (gradientFun g f x) (gradientFun g χ x)| ≤ H)
    (hf : ∀ x ∈ K, |f x| ≤ R)
    (U : C^∞⟮I, M; ℝ⟯) {B T : ℝ} (hB : 0 ≤ B) (hT : 4 ≤ T)
    (hU : ∀ x ∈ K, |U x| ≤ B) :
    |∫ x, (calibrationOperator g f (χ * U) x - χ x * calibrationOperator g f U x) *
      gaussianWeight (f : M → ℝ) T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      ((L + H) * Real.exp R *
        (riemannianVolumeMeasure (I := I) (M := M) g).real K) * B := by
  rw [(integral_potential_cutoff_commutator g f U χ T hK hgerm).2]
  have hz (x : M) (hx : x ∉ K) :
      laplacian (LeviCivita g) g (χ : M → ℝ) x = 0 ∧ gradientFun g χ x = 0 := by
    obtain ⟨c,hc⟩ := hgerm x hx
    exact laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g hc
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => by
    obtain ⟨hl,hg⟩ := hz x hx
    simp only [hl,hg,map_zero,mul_zero,add_zero,zero_mul])]
  have hi : |1 - 2 / T| ≤ 1 := by
    have hp : 0 < T := by linarith
    have hd : 0 ≤ 2 / T := div_nonneg (by norm_num) hp.le
    have hd' : 2 / T ≤ 1 := (div_le_one hp).mpr (by linarith)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have he (x : M) (hx : x ∈ K) : gaussianWeight (f : M → ℝ) T x ≤ Real.exp R := by
    apply Real.exp_le_exp.mpr
    have hiT : T⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
    have hnT : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
    have hfx := (abs_le.mp (hf x hx)).1
    rw [div_eq_mul_inv]
    nlinarith
  have hb := norm_setIntegral_le_of_norm_le_const (μ := μ) hK.measure_lt_top
    (fun x hx => (show ‖U x * (laplacian (LeviCivita g) g (χ : M → ℝ) x +
      (1 - 2 / T) * g.inner x (gradientFun g f x) (gradientFun g χ x)) *
      gaussianWeight (f : M → ℝ) T x‖ ≤ B * (L + H) * Real.exp R from by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,
        abs_of_pos (show 0 < gaussianWeight (f : M → ℝ) T x from Real.exp_pos _)]
      apply mul_le_mul _ (he x hx) (le_of_lt (Real.exp_pos _))
        (mul_nonneg hB (add_nonneg hL hH))
      apply mul_le_mul (hU x hx) _ (abs_nonneg _) hB
      apply (abs_add_le _ _).trans
      apply add_le_add (hLap x hx)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans
        (by simpa only [one_mul] using hPair x hx)))
  rw [Real.norm_eq_abs] at hb
  nlinarith only [hb]

end RicciFlow.VolumeDichotomy
