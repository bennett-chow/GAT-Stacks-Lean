import Continuation.DiracParametricVolume.OriginalVolume
import Mathlib.Topology.Bases

/-! Global change of variables for the original metric volume on an actual partial chart. -/
noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LindelofSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The raw parametric density pushes forward to the original volume on the entire target. -/
theorem map_paramDensity_eq_riemannianVolume (g : SmoothRiemannianMetric I M)
    (Ψ : OpenPartialHomeomorph E M) (he : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ Ψ.source) :
    let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    Measure.map Ψ (((modelHaar (E := E)).restrict Ψ.source).withDensity
      (fun w => ENNReal.ofReal (paramDensity g Ψ w))) =
        (TauCeti.riemannianVolume I M).restrict Ψ.target := by
  dsimp only
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let d : E → ℝ≥0∞ := fun w => ENNReal.ofReal (paramDensity g Ψ w)
  let μs := ((modelHaar (E := E)).withDensity d).restrict Ψ.source
  let ν := Measure.map Ψ μs
  let μ := TauCeti.riemannianVolume I M
  have hΨ : AEMeasurable Ψ μs :=
    Ψ.continuousOn.aemeasurable Ψ.open_source.measurableSet
  let U : M → Set E := fun a => Ψ.source ∩ Ψ ⁻¹' (chartAt H a).source
  let V : M → Set M := fun a => Ψ.target ∩ (chartAt H a).source
  have hUopen : ∀ a, IsOpen (U a) := fun a =>
    Ψ.isOpen_inter_preimage (chartAt H a).open_source
  have hUall : ⋃ a, U a = Ψ.source := by
    ext w
    simp only [mem_iUnion, U, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨a, hw, _⟩
      exact hw
    · intro hw
      exact ⟨Ψ w, hw, mem_chart_source H (Ψ w)⟩
  obtain ⟨C, hC, hCU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUopen
  rw [hUall] at hCU
  have hCV : ⋃ a ∈ C, V a = Ψ.target := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, hy⟩ := mem_iUnion₂.mp hy
      exact hy.1
    · intro hy
      have hw : Ψ.symm y ∈ ⋃ a ∈ C, U a := by
        rw [hCU]
        exact Ψ.map_target hy
      obtain ⟨a, ha, hw⟩ := mem_iUnion₂.mp hw
      refine mem_iUnion₂.mpr ⟨a, ha, hy, ?_⟩
      simpa only [mem_preimage, Ψ.right_inv hy] using hw.2
  have hlocal : ∀ a, ν.restrict (V a) = μ.restrict (V a) := by
    intro a
    ext Z hZ
    rw [Measure.restrict_apply hZ, Measure.restrict_apply hZ]
    let A := Z ∩ V a
    have hA : MeasurableSet A :=
      hZ.inter (Ψ.open_target.inter (chartAt H a).open_source).measurableSet
    have hAT : A ⊆ Ψ.target := fun _ hy => hy.2.1
    let B := Ψ.symm '' A
    have hB : MeasurableSet B :=
      Ψ.symm.measurableSet_image_of_subset_source hA hAT
    have hBS : B ⊆ Ψ.source := by
      rintro _ ⟨y, hy, rfl⟩
      exact Ψ.map_target (hAT hy)
    have hBA : Ψ '' B = A := Ψ.image_symm_image_of_subset_target hAT
    have hBC : ∀ w ∈ B, Ψ w ∈ (chartAt H a).source := by
      rintro _ ⟨y, hy, rfl⟩
      simpa only [Ψ.right_inv (hAT hy)] using hy.2.2
    have hpre : Ψ ⁻¹' A ∩ Ψ.source = B := by
      rw [inter_comm]
      exact (Ψ.symm_image_eq_source_inter_preimage hAT).symm
    change ν A = μ A
    calc
      ν A = μs (Ψ ⁻¹' A) := Measure.map_apply_of_aemeasurable hΨ hA
      _ = ((modelHaar (E := E)).withDensity d) B := by
        rw [Measure.restrict_apply' Ψ.open_source.measurableSet, hpre]
      _ = ∫⁻ w in B, d w ∂(modelHaar (E := E)) := withDensity_apply d hB
      _ = μ (Ψ '' B) := (riemannianVolume_image_param g a Ψ he hB hBS hBC).symm
      _ = μ A := congrArg μ hBA
  have hglue : ν.restrict Ψ.target = μ.restrict Ψ.target := by
    rw [← hCV]
    exact (Measure.restrict_biUnion_congr hC).2 (fun a _ => hlocal a)
  have hν : ν.restrict Ψ.target = ν := by
    ext Z hZ
    rw [Measure.restrict_apply hZ]
    change Measure.map Ψ μs (Z ∩ Ψ.target) = Measure.map Ψ μs Z
    rw [Measure.map_apply_of_aemeasurable hΨ (hZ.inter Ψ.open_target.measurableSet),
      Measure.map_apply_of_aemeasurable hΨ hZ]
    change ((modelHaar (E := E)).withDensity d).restrict Ψ.source _ =
      ((modelHaar (E := E)).withDensity d).restrict Ψ.source _
    rw [Measure.restrict_apply' Ψ.open_source.measurableSet,
      Measure.restrict_apply' Ψ.open_source.measurableSet]
    congr 1
    ext w
    exact ⟨fun hw => ⟨hw.1.1, hw.2⟩, fun hw => ⟨⟨hw.1, Ψ.map_source hw.2⟩, hw.2⟩⟩
  rw [hν] at hglue
  simpa only [ν, μs, d, μ, restrict_withDensity Ψ.open_source.measurableSet] using hglue

end DifferentialGeometry.Integral.Measure
