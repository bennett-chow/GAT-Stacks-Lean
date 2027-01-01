import Continuation.SignatureL2Observation.Pairing
import Smoothability.Topology.ScalarChartPullback

/-! The native transposed rough equation on arbitrary compact chart probes. -/

noncomputable section
open Bundle Set Filter TopologicalSpace MeasureTheory TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology Distributions

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open Classical in
/-- Pull a compact test through the original extended chart and extend by zero on the manifold. -/
def chartTestPullback (a : M) {Ω : Opens E} (ht : (Ω : Set E) ⊆ (extChartAt I a).target)
    (φ : 𝓓(Ω, ℝ)) : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x => if x ∈ (extChartAt I a).source then φ (extChartAt I a x) else 0,
    (contMDiff_compact_chart_pullback a φ φ.contDiff φ.hasCompactSupport
      (φ.tsupport_subset.trans ht)).1⟩

theorem chartTestPullback_spec (a : M) {Ω : Opens E} (ht : (Ω : Set E) ⊆ (extChartAt I a).target)
    (φ : 𝓓(Ω, ℝ)) :
    tsupport (chartTestPullback a ht φ : M → ℝ) ⊆
        (extChartAt I a).source ∩ (extChartAt I a) ⁻¹' (Ω : Set E) ∧
      ∀ y ∈ Ω, chartTestPullback a ht φ ((extChartAt I a).symm y) = φ y := by
  classical
  obtain ⟨_, _, hs, he⟩ := contMDiff_compact_chart_pullback a φ φ.contDiff φ.hasCompactSupport
    (φ.tsupport_subset.trans ht)
  refine ⟨hs.trans ?_, fun y hy => he y (ht hy)⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyt := ht (φ.tsupport_subset hy)
  exact ⟨(extChartAt I a).map_target hyt, by
    change extChartAt I a ((extChartAt I a).symm y) ∈ Ω
    rw [(extChartAt I a).right_inv hyt]
    exact φ.tsupport_subset hy⟩

end Smoothability

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chart_target_of_patch (a : M) {K : Set M}
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) {Ω : Opens E}
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) : (Ω : Set E) ⊆ (extChartAt I a).target := by
  have hs : K ⊆ (extChartAt I a).source := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  exact hΩ.trans (image_subset_iff.mpr ((extChartAt I a).mapsTo.mono_left hs))

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- For every compact chart test, pairing the rough solution with the geometric trace
Laplacian of the test tensor gives the weighted chart observation of the solution minus its
forcing. The scalar test on the right is the original Euclidean test function. -/
theorem tensorResolventL2_chartTest_roughLap
    (g : SmoothRiemannianMetric I M) {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) (f : TensorL2 0 k g) (φ : 𝓓(Ω, ℝ)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let κ := Smoothability.chartTestPullback a (chart_target_of_patch a ha hΩ) φ
    let S := tensor0SFieldSmulByFun ∞ (κ : M → ℝ) κ.contMDiff B
    let R := tensorResolventL2 g 0 k f
    let V := tensorL2ChartObservation g B a hK ha Ω hΩ
    let w := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y) *
      φ y * V (R - f) y
    Integrable w ((Module.finBasis ℝ E).addHaar.restrict Ω) ∧
      inner ℝ R (SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k (roughLap0SField g S))) =
        ∫ y in (Ω : Set E), w y ∂(Module.finBasis ℝ E).addHaar := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let ht := chart_target_of_patch a ha hΩ
  let κ := Smoothability.chartTestPullback a ht φ
  let S := tensor0SFieldSmulByFun ∞ (κ : M → ℝ) κ.contMDiff B
  let R := tensorResolventL2 g 0 k f
  let T := (SmoothCcTensor.toL2 (g := g) (r := 0) (s := k)).toLinearMap.comp
    (smoothCovariantFieldToTensor g k)
  have hweak := tensorResolventL2_inner_smooth_covariant_test g f S
  change inner ℝ R (T (S - roughLap0SField g S)) = inner ℝ f (T S) at hweak
  rw [_root_.map_sub, inner_sub_right] at hweak
  have hlap : inner ℝ R (T (roughLap0SField g S)) = inner ℝ (R - f) (T S) := by
    rw [inner_sub_left]
    linarith only [hweak]
  obtain ⟨hsupp, he⟩ := Smoothability.chartTestPullback_spec a ht φ
  obtain ⟨hint, hp⟩ := tensorL2_inner_scalar_test_eq_chartIntegral g B a hK ha Ω hΩ
    κ κ.contMDiff hsupp (R - f)
  let χ := extChartAt I a
  let μ := (Module.finBasis ℝ E).addHaar.restrict Ω
  let V := tensorL2ChartObservation g B a hK ha Ω hΩ
  have hae : (fun y => chartVolumeDensity (I := I) a (χ.symm y) *
        κ (χ.symm y) * V (R - f) y) =ᵐ[μ]
      (fun y => chartVolumeDensity (I := I) a (χ.symm y) * φ y * V (R - f) y) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    rw [show κ (χ.symm y) = φ y from he y hy]
  exact ⟨hint.congr hae, hlap.trans (hp.trans (integral_congr_ae hae))⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
