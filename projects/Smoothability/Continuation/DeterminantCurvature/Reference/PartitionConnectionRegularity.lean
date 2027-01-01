import Continuation.DeterminantCurvature.Reference.PartitionConnection
import Continuation.DeterminantCurvature.Reference.PartitionRegularity

/-! Selected original donor slice. Fixed provenance and serial order: provenance.json.
No compiler acceptance is claimed by this extraction. -/

namespace IndexTheory.Index.Spin4.DeterminantConnection4
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

variable [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- The descended connection takes genuine smooth sections to genuine smooth
cotangent-valued sections on the original determinant bundle. -/
theorem contMDiff_partitionConnection (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet)
    {s : ∀ x, C.determinantCore.Fiber x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace ℂ C.determinantCore.Fiber))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, partitionConnection C ρ s y⟩ : TotalSpace (E →L[ℝ] ℂ)
        (fun y => TangentSpace I y →L[ℝ] C.determinantCore.Fiber y))) := by
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  let : MemTrivializationAtlas (C.determinantRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hscoord : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (coreChartCoordinates C.determinantRealCore i s) x :=
    ((C.determinantRealCore.localTriv i).contMDiffAt_section_iff hx).mp hs.contMDiffAt
  have hd := Helpers.contMDiffAt_mvfderiv_hom hscoord
  have hα := Helpers.contMDiffAt_complex_smul_cotangent hscoord
    (contMDiffAt_partitionForm C ρ hρ i hx)
  have hsum := hd.add_section hα
  rw [contMDiffAt_hom_bundle] at hsum ⊢
  refine ⟨contMDiffAt_id, hsum.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  ext v
  simp only [ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rw [C.determinantRealCore.trivializationAt_continuousLinearMapAt hy]
  have hf := partitionConnection_localFormula C ρ hρ
    ((hs y).mdifferentiableAt (by simp)) i hy
    ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)
  change (C.determinantCore.localTriv i
    ⟨y, partitionConnection C ρ s y
      ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)⟩).2 = _
  simpa only [Pi.add_apply, add_apply, smul_apply, smul_eq_mul, mul_comm] using hf

/-- Actual bundle-valued smoothness, in the standard connection typeclass. -/
theorem partitionConnection_contMDiff (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) :
    (partitionConnection C ρ).ContMDiffCovariantDerivative ∞ := by
  constructor
  constructor
  intro s hs
  rw [contMDiffOn_univ] at hs ⊢
  exact contMDiff_partitionConnection C ρ hρ (by simpa using hs)

end
end IndexTheory.Index.Spin4.DeterminantConnection4
