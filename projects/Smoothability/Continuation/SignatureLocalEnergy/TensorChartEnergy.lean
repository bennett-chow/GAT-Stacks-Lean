import Continuation.SignatureTensorObservation.SmoothPairing
import Continuation.SignatureTensorObservation.ChartGradient
import Continuation.SignatureLocalEnergy.ChartRegularity
import Continuation.SignatureLocalEnergy.ChartIntegral

/-! Uniform chart Sobolev estimates for linear observations of the original tensor H¹ space. -/
noncomputable section
open Bundle MeasureTheory Set TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

/-- On a compact interior chart patch, each fixed test tensor gives a scalar function whose
ordinary chart value and derivative are bounded in L² by the original tensor H¹ norm. -/
theorem exists_smoothTensorObservation_chart_energy_bound (g : SmoothRiemannianMetric I M)
    {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M)) (a : M) {K : Set M}
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (hi : ∀ x ∈ K, I.IsInteriorPoint x) :
    ∃ C ≥ 0, ∀ S : SmoothCcTensorH1 g 0 k,
      let f := smoothTensorObservation g B S ∘ (extChartAt I a).symm
      (∫ y in (extChartAt I a) '' K, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2
        ∂(Module.finBasis ℝ E).addHaar) ≤ C * ‖S‖ ^ 2 := by
  obtain ⟨L, hL, hobs⟩ := exists_inner0S_value_gradient_bound g B
  obtain ⟨T, hT, hgrad⟩ := exists_compact_fderiv_chart_norm_sq_le_gradient g a hK ha
  obtain ⟨m, _, hm, _, hvol⟩ := exists_compact_chart_integral_comparison g a hK ha
  let P := (1 + T) * L
  have hP : 0 ≤ P := mul_nonneg (by linarith) hL
  refine ⟨P / m, div_nonneg hP hm.le, fun S => ?_⟩
  let χ := extChartAt I a
  let f := smoothTensorObservation g B S
  let A := MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection
  let D := metricNabla0S g A
  let q := fun x => normSq0S g x k (A x) + normSq0S g x (k + 1) (D x)
  have hq : Continuous q := (contMDiff_inner0S g _ _ A.contMDiff A.contMDiff).continuous.add
    (contMDiff_inner0S g _ _ D.contMDiff D.contMDiff).continuous
  have hq0 (x : M) : 0 ≤ q x := add_nonneg (normSq0S_nonneg g x _ _) (normSq0S_nonneg g x _ _)
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hqi : Integrable q (riemannianVolumeMeasure I M g) :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : K ⊆ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using ha
  have hx : K ⊆ χ.source := by simpa only [χ, extChartAt_source] using hs
  have hj := hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hx)
  have ht : χ '' K ⊆ χ.target := Set.image_subset_iff.mpr (χ.mapsTo.mono_left hx)
  have hji : IntegrableOn (q ∘ χ.symm) (χ '' K) (Module.finBasis ℝ E).addHaar :=
    let h := (hq.comp_continuousOn (continuousOn_extChartAt_symm (I := I) a)).mono ht
    h.integrableOn_compact hj
  have hf := contMDiff_smoothTensorObservation g B S
  obtain ⟨hf₂, hd₂⟩ := Smoothability.memLp_two_scalar_comp_inverse_chart a hK hs hi f hf
  have hc : m * (∫ y in χ '' K, q (χ.symm y) ∂(Module.finBasis ℝ E).addHaar) ≤ ‖S‖ ^ 2 := by
    rw [norm_sq_smoothCcTensorH1_covariant]
    exact (hvol K Subset.rfl hK.isClosed.measurableSet q hq hq0).1.trans
      (setIntegral_le_integral hqi (Filter.Eventually.of_forall hq0))
  have he (y : E) (hy : y ∈ χ '' K) :
      ‖(f ∘ χ.symm) y‖ ^ 2 + ‖fderiv ℝ (f ∘ χ.symm) y‖ ^ 2 ≤ P * q (χ.symm y) := by
    obtain ⟨x, hxK, rfl⟩ := hy
    rw [Function.comp_apply, χ.left_inv (hx hxK), Real.norm_eq_abs, sq_abs]
    let N := g.inner x (gradientFun g f x) (gradientFun g f x)
    have hN : 0 ≤ N := by
      by_cases hz : gradientFun g f x = 0
      · dsimp only [N]
        rw [hz, map_zero]
      · exact (g.pos x _ hz).le
    have hD := hgrad f x hxK (hi x hxK) (hf.mdifferentiableAt (by simp))
    change _ ≤ T * N at hD
    have hB := hobs A x
    change f x ^ 2 + N ≤ L * q x at hB
    calc
      _ ≤ (1 + T) * (f x ^ 2 + N) := by nlinarith only [hD, hN, mul_nonneg hT (sq_nonneg (f x))]
      _ ≤ (1 + T) * (L * q x) := mul_le_mul_of_nonneg_left hB (by linarith)
      _ = _ := (mul_assoc _ _ _).symm
  calc
    _ ≤ ∫ y in χ '' K, P * q (χ.symm y) ∂(Module.finBasis ℝ E).addHaar :=
      setIntegral_mono_on ((hf₂.integrable_norm_pow (by decide : 2 ≠ 0)).add
        (hd₂.integrable_norm_pow (by decide : 2 ≠ 0)))
        (hji.const_mul P) hj.isClosed.measurableSet he
    _ = (P / m) * (m * ∫ y in χ '' K, q (χ.symm y) ∂(Module.finBasis ℝ E).addHaar) := by
      rw [integral_const_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (div_nonneg hP hm.le)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
