import Continuation.SignatureLocalEnergy.Restriction
import Smoothability.Topology.LinearChartDomains
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! Compact chart tests acting on the entire covariant tensor completion in any degree. -/
noncomputable section
open Bundle Set MeasureTheory TopologicalSpace TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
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
/-- The same neighborhoods and measure constants work for every ordered tensor test. -/
theorem exists_compact_tensor_chart_tests (g : SmoothRiemannianMetric I M) (a : M)
    (ha : I.IsInteriorPoint a) (k : ℕ) :
    ∃ U : Opens M, a ∈ U ∧ ∃ V : Opens E, ∃ C ≥ 0, ∀ B : Tensor0SField ∞ k (I := I) (M := M),
      ∃ T : TensorH1Compl g 0 k →L[ℝ] Lp ℝ 2 ((Module.finBasis ℝ E).addHaar.restrict V),
        IsCompactOperator T ∧ ∀ S : SmoothCcTensorH1 g 0 k,
          (∫ x in (U : Set M), (smoothTensorObservation g B S x) ^ 2
            ∂riemannianVolumeMeasure I M g) ≤ C * ‖T (S : TensorH1Compl g 0 k)‖ ^ 2 := by
  let χ := extChartAt I a
  let L := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨Ω,V,haV,_,hVc,hVO,hK,hKs,_,hInt,himage⟩ :=
    Smoothability.exists_nested_linear_chart_domains a ha (⊤ : Opens M) (by trivial) L
  let K := (χ.symm ∘ L.symm) '' closure (Ω : Set E)
  have hKsrc : K ⊆ χ.source := hKs
  have hKt : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, χ, extChartAt_source] using hKsrc
  have hImage : χ '' K = closure (Ω : Set E) := by
    change (fun z : E => z) '' (χ '' K) = closure (Ω : Set E) at himage
    simpa only [Set.image_id'] using himage
  have hΩ : (Ω : Set E) ⊆ χ '' K := hImage.symm ▸ subset_closure
  let U : Opens M := ⟨χ.source ∩ χ ⁻¹' (V : Set E), isOpen_extChartAt_preimage' a V.isOpen⟩
  have hUK : (U : Set M) ⊆ K := by
    intro x hx
    obtain ⟨z, hz, he⟩ := hΩ (hVO (subset_closure hx.2))
    exact χ.injOn (hKsrc hz) hx.1 he ▸ hz
  have hUV : χ '' (U : Set M) = (V : Set E) := by
    apply subset_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨z,hz,he⟩ := hΩ (hVO (subset_closure hy))
      refine ⟨z, ⟨hKsrc hz, ?_⟩, he⟩
      change χ z ∈ V
      rwa [he]
  obtain ⟨_, C, _, hC, hvol⟩ := exists_compact_chart_integral_comparison g a hK hKt
  refine ⟨U, ⟨mem_extChartAt_source a, haV⟩, V, C, hC, fun B => ?_⟩
  obtain ⟨T, hTc, hTest⟩ := exists_compact_smoothTensorObservation_restriction g
    B a hK hKt hInt Ω V hΩ hVc hVO
  refine ⟨T, hTc, fun S => ?_⟩
  let f := smoothTensorObservation g B S
  have hv := (hvol U hUK U.isOpen.measurableSet (fun x => f x ^ 2)
    ((contMDiff_smoothTensorObservation g _ S).continuous.pow 2) (fun x => sq_nonneg (f x))).2
  change (∫ x in (U : Set M), f x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
    C * ∫ y in χ '' (U : Set M), f (χ.symm y) ^ 2 ∂(Module.finBasis ℝ E).addHaar at hv
  rw [hUV] at hv
  have hnorm : ‖T (S : TensorH1Compl g 0 k)‖ ^ 2 =
      ∫ y in (V : Set E), f (χ.symm y) ^ 2 ∂(Module.finBasis ℝ E).addHaar := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [hTest S] with y hy
    rw [hy, Real.norm_eq_abs, sq_abs]
    rfl
  rw [hnorm]
  exact hv

end IndexTheory.Analysis
