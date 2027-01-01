import Continuation.SignatureContinuousObservation.Agreement
import Continuation.SignatureBoundedSmoothObservation.Volume
import Continuation.SignatureTensorL2.VolumeSupport

/-! Continuous global representatives obtained from chart observations of one fixed tensor probe. -/
noncomputable section
open Bundle Set Filter MeasureTheory TopologicalSpace DifferentialGeometry TauCeti
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace Smoothability

/-- On a compact space with an open-positive measure, locally continuous representatives
of the same almost-everywhere function glue to a single continuous representative. -/
theorem exists_continuousMap_ae_eq_of_locally {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (u : X → ℝ)
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ f : X → ℝ, ContinuousOn f U ∧ u =ᵐ[μ.restrict U] f) :
    ∃ f : C(X, ℝ), u =ᵐ[μ] f := by
  classical
  choose U hx f hf hu using h
  let v := fun x => f x x
  have heq (i : X) : EqOn v (f i) (U i) := by
    intro x hxi
    have ha : u =ᵐ[μ.restrict ((U x : Set X) ∩ U i)] f x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hu x)
    have hb : u =ᵐ[μ.restrict ((U x : Set X) ∩ U i)] f i :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hu i)
    exact Measure.eqOn_open_of_ae_eq (ha.symm.trans hb) ((U x).isOpen.inter (U i).isOpen)
      ((hf x).mono inter_subset_left) ((hf i).mono inter_subset_right) ⟨hx x, hxi⟩
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun x =>
    ((hf x).continuousAt ((U x).isOpen.mem_nhds (hx x))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((U x).isOpen.mem_nhds (hx x)) fun _ hy => heq x hy)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => mem_iUnion_of_mem x (hx x))
  refine ⟨⟨v, hv⟩, ?_⟩
  have hall : ∀ᵐ y ∂μ, ∀ i : s, y ∈ U i.val → u y = f i.val y :=
    Filter.eventually_all.mpr fun i =>
      (ae_restrict_iff' (U i.val).isOpen.measurableSet).mp (hu i.val)
  filter_upwards [hall] with y hy
  obtain ⟨x, hx'⟩ := mem_iUnion.mp (hs (mem_univ y))
  obtain ⟨hxs, hyx⟩ := mem_iUnion.mp hx'
  exact (hy ⟨x, hxs⟩ hyx).trans (heq x hyx).symm

end Smoothability

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Continuity on inner chart opens for one fixed smooth test tensor gives a global
continuous representative of its native scalar volume observation. The bounded observation
map may be any extension with the original smooth core law. -/
theorem exists_continuous_volumeObservation_of_chartObservation
    (g : SmoothRiemannianMetric I M) {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))
    (T : TensorL2 0 k g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hT : ∀ S : SmoothCcTensor g 0 k,
      T (S : TensorL2 0 k g) =ᵐ[riemannianVolumeMeasure I M g] smoothTensorObservation g B ⟨S⟩)
    (u : TensorL2 0 k g)
    (hreg : ∀ (a : M) (K : Set M) (hK : IsCompact K)
      (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω V : Opens E)
      (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K), IsCompact (closure (V : Set E)) →
      closure (V : Set E) ⊆ Ω → ∃ f : E → ℝ, ContinuousOn f V ∧
        (tensorL2ChartObservation g B a hK ha Ω hΩ u : E → ℝ)
          =ᵐ[(Module.finBasis ℝ E).addHaar.restrict V] f) :
    ∃ f : C(M, ℝ), T u =ᵐ[riemannianVolumeMeasure I M g] f := by
  let vol := riemannianVolumeMeasure I M g
  let _ : vol.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  apply Smoothability.exists_continuousMap_ae_eq_of_locally vol (T u)
  intro a
  let χ := extChartAt (H := H) (M := M) I a
  have ha₀ : χ a ∈ interior χ.target :=
    I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  obtain ⟨K₀, hK₀, hk, ht⟩ := exists_compact_subset isOpen_interior ha₀
  let Ω : Opens E := ⟨interior K₀, isOpen_interior⟩
  have ht' : K₀ ⊆ χ.target := ht.trans interior_subset
  let K := χ.symm '' K₀
  have hK : IsCompact K :=
    hK₀.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) a).mono ht')
  have ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet := by
    rintro _ ⟨y, hy, rfl⟩
    simpa only [χ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      χ.map_target (ht' hy)
  have hΩ : (Ω : Set E) ⊆ χ '' K := by
    intro y hy
    have hy₀ : y ∈ K₀ := interior_subset hy
    exact ⟨χ.symm y, ⟨y, hy₀, rfl⟩, χ.right_inv (ht' hy₀)⟩
  obtain ⟨L, hL, hxL, hLΩ⟩ := exists_compact_subset Ω.isOpen hk
  let V : Opens E := ⟨interior L, isOpen_interior⟩
  have hVL : closure (V : Set E) ⊆ L := closure_minimal interior_subset hL.isClosed
  have hV := hL.of_isClosed_subset isClosed_closure hVL
  have hVΩ := hVL.trans hLΩ
  obtain ⟨f, hf, he⟩ := hreg a K hK ha Ω V hΩ hV hVΩ
  let U : Opens M := ⟨χ.source ∩ χ ⁻¹' (V : Set E),
    (continuousOn_extChartAt (I := I) a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) V.isOpen⟩
  refine ⟨U, ⟨mem_extChartAt_source a, hxL⟩, f ∘ χ, ?_, ?_⟩
  · exact hf.comp ((continuousOn_extChartAt (I := I) a).mono inter_subset_left) (fun _ hx => hx.2)
  · exact (volumeObservation_ae_eq_chartObservation g B T hT u a hK ha Ω V hΩ
      (subset_closure.trans hVΩ)).trans
        (Smoothability.ae_comp_extChartAt_riemannianVolumeMeasure g a V.isOpen he)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
