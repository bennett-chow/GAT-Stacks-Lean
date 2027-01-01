import Continuation.SignaturePositiveHeatSmoothing.GraphStep
import Continuation.SignatureNativeInteriorH2.Resolvent
import Continuation.SignatureHaarSobolev.Smooth
import IndexTheory.Donaldson.Model4

/-! Continuous observations of the actual shifted Hodge resolvent squared in dimension four. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti Smoothability DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral IndexTheory.Donaldson
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Model4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

variable (g : SmoothRiemannianMetric I M) (a : M) {K : Set M} (hK : IsCompact K)
  (ha : K ⊆ (trivializationAt Model4 (TangentSpace I) a).baseSet) (Ω : Opens Model4)
  (hΩ : (Ω : Set Model4) ⊆ (extChartAt I a) '' K)

/-- Every native graph element has scalar observations of order two on inner patches. -/
theorem exists_W22_hodgeGraph_observation (u : (hodgeLaplacianTwoFormL2 g).domain)
    (V : Opens Model4) (hV : IsCompact (closure (V : Set Model4)))
    (hVΩ : closure (V : Set Model4) ⊆ Ω)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) :
    let μ := (Module.finBasis ℝ Model4).addHaar
    ∃ z : Wkp μ V 2 2, Wkp.value 2 z =ᵐ[μ.restrict V]
      tensorL2ChartObservation g B a hK ha Ω hΩ
        ((u : (tensorL2AlternatingProjection g 2).range) : TensorL2 0 2 g) := by
  let v : (tensorL2AlternatingProjection g 2).range := u
  let s := hodgeLaplacianTwoFormL2 g u
  let f := (v : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g v + s
  have hR : tensorResolventL2 g 0 2 f = (v : TensorL2 0 2 g) := hodgeDomain_eq_tensorResolventL2 g u
  obtain ⟨U₀, hUo, hVU, hUΩ, hU⟩ := exists_open_between_and_isCompact_closure hV Ω.isOpen hVΩ
  let U : Opens Model4 := ⟨U₀, hUo⟩
  obtain ⟨z, hz⟩ := exists_W22_rough_resolvent_observation g B f a hK ha Ω U V hΩ hU
    subset_closure hUΩ hV hVU
  exact ⟨z, by simpa only [Wkp.value_succ 1, Wkp.value_one, hR] using hz⟩

/-- Squaring the original shifted resolvent yields third-order scalar observations. -/
theorem exists_W32_shiftedResolventSq_observation (f : (tensorL2AlternatingProjection g 2).range)
    (V : Opens Model4) (hV : IsCompact (closure (V : Set Model4)))
    (hVΩ : closure (V : Set Model4) ⊆ Ω)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) :
    let μ := (Module.finBasis ℝ Model4).addHaar
    let R := twoFormCurvatureShiftedResolvent g
    ∃ z : Wkp μ V 2 3, Wkp.value 3 z =ᵐ[μ.restrict V]
      tensorL2ChartObservation g B a hK ha Ω hΩ (R (R f)) := by
  let R := twoFormCurvatureShiftedResolvent g
  let L := hodgeLaplacianTwoFormL2 g
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  have hr (v : (tensorL2AlternatingProjection g 2).range) : R v ∈ L.domain := by
    rw [hodgeLaplacianTwoFormL2_domain]
    exact ⟨v, rfl⟩
  let u : L.domain := ⟨R (R f), hr _⟩
  have hs : L u ∈ L.domain := by
    change hodgeLaplacianTwoFormL2 g ⟨R (R f), hr _⟩ ∈ L.domain
    rw [hodgeLaplacianTwoFormL2_apply_resolvent]
    exact L.domain.sub_mem (hr f) (L.domain.smul_mem c (hr (R f)))
  obtain ⟨U₀, hUo, hVU, hUΩ, hU⟩ := exists_open_between_and_isCompact_closure hV Ω.isOpen hVΩ
  let U : Opens Model4 := ⟨U₀, hUo⟩
  apply exists_Wkp_hodgeDomain_observation_step g a hK ha Ω hΩ 1 u U V hU hUΩ hV hVU B
  · exact fun Q => exists_W22_hodgeGraph_observation g a hK ha Ω hΩ u U hU hUΩ Q
  · obtain ⟨z, hz⟩ := exists_W22_hodgeGraph_observation g a hK ha Ω hΩ ⟨L u, hs⟩ U hU hUΩ B
    exact ⟨Wkp.lowerOrder 1 z, hz⟩

/-- Every original scalar observation of the resolvent square has a continuous representative
on the specified patch in the original four-dimensional chart Haar measure. -/
theorem exists_continuous_shiftedResolventSq_observation
    (f : (tensorL2AlternatingProjection g 2).range)
    (V : Opens Model4) (hV : IsCompact (closure (V : Set Model4)))
    (hVΩ : closure (V : Set Model4) ⊆ Ω)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) :
    let μ := (Module.finBasis ℝ Model4).addHaar
    let R := twoFormCurvatureShiftedResolvent g
    ∃ q : Model4 → ℝ, ContinuousOn q V ∧
      (tensorL2ChartObservation g B a hK ha Ω hΩ (R (R f)) : Model4 → ℝ) =ᵐ[μ.restrict V] q := by
  obtain ⟨z, hz⟩ := exists_W32_shiftedResolventSq_observation g a hK ha Ω hΩ f V hV hVΩ B
  obtain ⟨z', hvol⟩ := exists_Wkp_value_ae_eq_of_addHaar (volume : Measure Model4) 3 z
  have hd : Module.finrank ℝ Model4 < 2 * 3 := by simp [Model4]
  obtain ⟨q, hq, hqz⟩ := Wkp.exists_continuousOn_ae_eq hd z'
  have he := ae_restrict_eq_of_addHaar (Module.finBasis ℝ Model4).addHaar volume (V : Set Model4)
  refine ⟨q, hq, hz.symm.trans ?_⟩
  rw [he]
  exact hvol.symm.trans hqz

end IndexTheory.Analysis
