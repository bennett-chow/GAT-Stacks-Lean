import Continuation.SignatureComponentTests.Fields
import Continuation.SignatureL2Observation.Value
import Continuation.SignatureHodgeRoughDomain.Domain

/-! Native chart components of completed tensors and weak differentiability of rough solutions. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry Riemannian.Tensor
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff ENNReal Distributions
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

variable (g : SmoothRiemannianMetric I M) {k : ℕ} (a : M) {K : Set M} (hK : IsCompact K)
  (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
  (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
  (σ : Fin k → Fin (Module.finrank ℝ E))

/-- The ordinary ordered coordinate component of a tensor on the smooth core. -/
def smoothChartTensorComponent (S : SmoothCcTensor g 0 k) (y : E) : ℝ :=
  let x := (extChartAt I a).symm y
  MixedSection.toMultilinearSection ∞ S.toSection x (fun j => chartLocalFrame (I := I) a (σ j) x)

private def componentTest : Tensor0SField ∞ k (I := I) (M := M) :=
  (exists_metricChartComponentTest g a hK ha σ).choose

/-- Continuous evaluation of the full tensor L² completion in a specified chart component. -/
def tensorL2ChartComponent :
    TensorL2 0 k g →L[ℝ] Lp ℝ 2 ((Module.finBasis ℝ E).addHaar.restrict Ω) :=
  tensorL2ChartObservation g (componentTest g a hK ha σ) a hK ha Ω hΩ

theorem tensorL2ChartComponent_coe (S : SmoothCcTensor g 0 k) :
    tensorL2ChartComponent g a hK ha Ω hΩ σ (S : TensorL2 0 k g)
      =ᵐ[(Module.finBasis ℝ E).addHaar.restrict Ω] smoothChartTensorComponent g a σ S := by
  let χ := extChartAt I a
  have hsrc : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  filter_upwards [tensorL2ChartObservation_coe g (componentTest g a hK ha σ) a hK ha Ω hΩ S,
    ae_restrict_mem (μ := (Module.finBasis ℝ E).addHaar) Ω.isOpen.measurableSet] with y hy hΩy
  obtain ⟨x, hx, rfl⟩ := hΩ hΩy
  apply hy.trans
  change inner0S g (χ.symm (χ x)) k _ _ = _
  have hxK : χ.symm (χ x) ∈ K := by rwa [χ.left_inv (hsrc hx)]
  exact (exists_metricChartComponentTest g a hK ha σ).choose_spec _ hxK _

/-- The smooth-core evaluation law uniquely determines the completed component. -/
theorem tensorL2ChartComponent_unique
    (T : TensorL2 0 k g →L[ℝ] Lp ℝ 2 ((Module.finBasis ℝ E).addHaar.restrict Ω))
    (hT : ∀ S : SmoothCcTensor g 0 k, T (S : TensorL2 0 k g)
      =ᵐ[(Module.finBasis ℝ E).addHaar.restrict Ω] smoothChartTensorComponent g a σ S) :
    T = tensorL2ChartComponent g a hK ha Ω hΩ σ := by
  ext1 u
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq T.continuous (tensorL2ChartComponent g a hK ha Ω hΩ σ).continuous
  | ih S => exact Lp.ext ((hT S).trans (tensorL2ChartComponent_coe g a hK ha Ω hΩ σ S).symm)

/-- Each true component of the rough resolvent has a weak first derivative in its interior chart.
The derivative depends continuously and linearly on the original L² forcing. -/
theorem exists_weak_chartComponent_resolvent (hi : ∀ x ∈ K, I.IsInteriorPoint x) :
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ G : TensorL2 0 k g →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω), ∀ f,
      HasWeakFDerivOn μ Ω (tensorL2ChartComponent g a hK ha Ω hΩ σ (tensorResolventL2 g 0 k f))
        (G f) := by
  obtain ⟨G, _, hG, _⟩ := exists_weak_first_tensorL2ChartObservation g
    (componentTest g a hK ha σ) a hK ha Ω hΩ hi
  exact ⟨G.comp (tensorResolvent g 0 k), fun f => hG (tensorResolvent g 0 k f)⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
