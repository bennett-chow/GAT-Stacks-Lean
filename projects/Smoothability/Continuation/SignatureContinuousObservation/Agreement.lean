import Continuation.SignatureContinuousObservation.ChartMeasure
import Continuation.SignatureL2Observation.Value
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Agreement of a global completed scalar observation with its actual coordinate restriction. -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory Bundle TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The restriction of every bounded global observation with the native smooth core law
equals the chart observation pulled back by the preferred chart, for every completed tensor. -/
theorem volumeObservation_ae_eq_chartObservation
    (g : SmoothRiemannianMetric I M) {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))
    (T : TensorL2 0 k g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hT : ∀ S : SmoothCcTensor g 0 k,
      T (S : TensorL2 0 k g) =ᵐ[riemannianVolumeMeasure I M g] smoothTensorObservation g B ⟨S⟩)
    (u : TensorL2 0 k g) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω V : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) (hVΩ : V ≤ Ω) :
    let χ := extChartAt I a
    T u =ᵐ[(riemannianVolumeMeasure I M g).restrict (χ.source ∩ χ ⁻¹' (V : Set E))]
      fun x => tensorL2ChartObservation g B a hK ha Ω hΩ u (χ x) := by
  let χ := extChartAt I a
  let U := χ.source ∩ χ ⁻¹' (V : Set E)
  let vol := riemannianVolumeMeasure I M g
  let ν := (Module.finBasis ℝ E).addHaar
  let O := tensorL2ChartObservation g B a hK ha Ω hΩ
  have hu : u ∈ closure (range (fun S : SmoothCcTensor g 0 k => (S : TensorL2 0 k g))) :=
    UniformSpace.Completion.denseRange_coe u
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  choose S hS using hq
  let z := fun n => (S n : TensorL2 0 k g)
  let F := fun n => smoothTensorObservation g B ⟨S n⟩
  have hz : Tendsto z atTop (𝓝 u) := hlim.congr fun n => (hS n).symm
  have hTlim : Tendsto (fun n => T (z n)) atTop (𝓝 (T u)) := (T.continuous.tendsto u).comp hz
  have hOlim : Tendsto (fun n => O (z n)) atTop (𝓝 (O u)) := (O.continuous.tendsto u).comp hz
  obtain ⟨ns, hns, hn⟩ := (tendstoInMeasure_of_tendsto_Lp hTlim).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hm⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hOlim.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hM : ∀ᵐ x ∂vol, Tendsto (fun n => F (ns n) x) atTop (𝓝 (T u x)) := by
    have hvals : ∀ᵐ x ∂vol, ∀ n, T (z n) x = F n x := ae_all_iff.mpr fun n => hT (S n)
    filter_upwards [hn, hvals] with x hx he
    exact hx.congr fun n => he (ns n)
  have hE : ∀ᵐ y ∂ν.restrict (Ω : Set E),
      Tendsto (fun n => F (ns (ms n)) (χ.symm y)) atTop (𝓝 (O u y)) := by
    have hvals : ∀ᵐ y ∂ν.restrict (Ω : Set E), ∀ n, O (z n) y = F n (χ.symm y) :=
      ae_all_iff.mpr fun n => tensorL2ChartObservation_coe g B a hK ha Ω hΩ (S n)
    filter_upwards [hm, hvals] with y hy he
    exact hy.congr fun n => he (ns (ms n))
  have hMV : ∀ᵐ x ∂vol.restrict U,
      Tendsto (fun n => F (ns (ms n)) (χ.symm (χ x))) atTop (𝓝 (O u (χ x))) :=
    Smoothability.ae_comp_extChartAt_riemannianVolumeMeasure g a V.isOpen
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVΩ) hE)
  have hU : IsOpen U := (continuousOn_extChartAt (I := I) a).isOpen_inter_preimage
    (isOpen_extChartAt_source a) V.isOpen
  filter_upwards [ae_restrict_of_ae (s := U) hM, hMV, ae_restrict_mem (μ := vol) hU.measurableSet]
    with x hx1 hx2 hx
  rw [χ.left_inv hx.1] at hx2
  exact tendsto_nhds_unique (hx1.comp hms.tendsto_atTop) hx2

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
