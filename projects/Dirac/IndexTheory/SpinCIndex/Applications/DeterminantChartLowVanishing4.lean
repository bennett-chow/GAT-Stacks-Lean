import IndexTheory.SpinCIndex.Applications.RelativeRegionCohomology
import IndexTheory.SpinCIndex.Applications.SmoothRelativeLowVanishing
import IndexTheory.SpinCIndex.Applications.DeterminantLocalChart4
import IndexTheory.SpinCIndex.Applications.DeterminantRelativeClass4

/-!
# Low-degree vanishing on actual determinant chart regions

Reuse the Pro restricted-chart construction and the proved real/smooth product
vanishing. Every open subset of the original base chart is allowed, including
empty, disconnected and noncontractible overlaps. No replacement bundle occurs.
-/
noncomputable section
open Bundle TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantChartLowVanishing4
open IndexTheory.Index.Spin4 IndexTheory.DeRham
open DeterminantTotalSpaceGeometry4 DeterminantLocalChart4 RelativeRegionCohomology
variable {H M : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  (C : SpinCCocycle4 I M ι)
local notation "J" => I.prod 𝓘(ℝ, ℂ)

private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i,rfl⟩⟩

/-- The actual total space above an open region of the original base. -/
def totalRegion (U : Opens M) : Opens C.determinantCore.TotalSpace :=
  ⟨(fun p => p.proj) ⁻¹' (U : Set M), U.isOpen.preimage (projection_contMDiff C).continuous⟩

/-- Restrict the original unitary chart, preserving the original total-space points. -/
def restrictedHomeomorph (i : ι) (U : Opens M) (hU : U ≤ chartBase C i) :
    totalRegion C U ≃ₜ U × ℂ :=
  (C.determinantCore.localTriv i).preimageHomeomorph hU

theorem restrictedHomeomorph_contMDiff (i : ι) (U : Opens M) (hU : U ≤ chartBase C i) :
    ContMDiff J J ∞ (restrictedHomeomorph C i U hU) := by
  have heq : (restrictedHomeomorph C i U hU : totalRegion C U → U × ℂ) =
      fun p => (⟨p.val.proj,p.property⟩,(C.determinantCore.localTriv i p.val).2) :=
    funext fun p => (C.determinantCore.localTriv i).preimageHomeomorph_apply hU p
  rw [heq]
  apply ContMDiff.prodMk
  · intro p
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact ((projection_contMDiff C).comp contMDiff_subtype_val).contMDiffAt
  · intro p
    exact (((C.determinantCore.localTriv i).contMDiffOn.contMDiffAt
      ((C.determinantCore.localTriv i).open_source.mem_nhds (hU p.property))).comp p
      contMDiff_subtype_val.contMDiffAt).snd

theorem restrictedHomeomorph_symm_contMDiff (i : ι) (U : Opens M) (hU : U ≤ chartBase C i) :
    ContMDiff J J ∞ (restrictedHomeomorph C i U hU).symm := by
  intro p
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have h : ContMDiffAt J J ∞ (fun q : U × ℂ => (q.1.val,q.2)) p :=
    (contMDiff_subtype_val.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd
  exact ((C.determinantCore.localTriv i).contMDiffOn_symm.contMDiffAt
    ((C.determinantCore.localTriv i).open_target.mem_nhds
      (by rw [Trivialization.mem_target]; exact hU p.1.property))).comp p h

theorem restrictedHomeomorph_norm (i : ι) (U : Opens M) (hU : U ≤ chartBase C i)
    (p : totalRegion C U) : ‖(restrictedHomeomorph C i U hU p).2‖ = ‖p.val.snd‖ := by
  have hp := localTriv_norm_sq C i p.val
  change ‖(C.determinantCore.localTriv i p.val).2‖ ^ 2 = ‖p.val.snd‖ ^ 2 at hp
  change ‖(C.determinantCore.localTriv i p.val).2‖ = ‖p.val.snd‖
  nlinarith [norm_nonneg (C.determinantCore.localTriv i p.val).2,norm_nonneg p.val.snd]

theorem restrictedHomeomorph_exterior (i : ι) (U : Opens M) (hU : U ≤ chartBase C i)
    (p : totalRegion C U) :
    p ∈ RelativePairDetectionContract.onOpen
      (DeterminantRelativeClass4.exterior (C := C) : Set C.determinantCore.TotalSpace) (totalRegion C U) ↔
      restrictedHomeomorph C i U hU p ∈ SmoothRelativeLowVanishing.productExterior U := by
  change p.val ∈ DeterminantRelativeClass4.exterior ↔ 2 < ‖(restrictedHomeomorph C i U hU p).2‖
  rw [DeterminantRelativeClass4.mem_exterior_iff,restrictedHomeomorph_norm]

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

include I in
omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Open chart bases inherit sigma-compactness from the existing manifold assumptions. -/
theorem openBase_sigmaCompact (U : Opens M) : SigmaCompactSpace U := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := U.isOpen.locallyCompactSpace
  infer_instance

/-- The actual determinant exterior pair above any open subset of one original
chart has vanishing H⁰ and H¹. No overlap topology assumption is added. -/
theorem zero_and_one (i : ι) (U : Opens M) (hU : U ≤ chartBase C i) :
    Subsingleton (RegionGroup J (DeterminantRelativeClass4.exterior (C := C)) (totalRegion C U) 0) ∧
      Subsingleton (RegionGroup J (DeterminantRelativeClass4.exterior (C := C)) (totalRegion C U) 1) := by
  have := openBase_sigmaCompact (I := I) U
  let e := restrictedHomeomorph C i U hU
  have hf : Set.MapsTo e
      (RelativePairDetectionContract.onOpen (DeterminantRelativeClass4.exterior (C := C) :
        Set C.determinantCore.TotalSpace) (totalRegion C U))
      (SmoothRelativeLowVanishing.productExterior U : Set (U × ℂ)) :=
    fun p hp => (restrictedHomeomorph_exterior C i U hU p).mp hp
  have hg : Set.MapsTo e.symm (SmoothRelativeLowVanishing.productExterior U : Set (U × ℂ))
      (RelativePairDetectionContract.onOpen (DeterminantRelativeClass4.exterior (C := C) :
        Set C.determinantCore.TotalSpace) (totalRegion C U)) := by
    intro p hp
    apply (restrictedHomeomorph_exterior C i U hU (e.symm p)).mpr
    change e (e.symm p) ∈ _
    rwa [e.apply_symm_apply]
  have h0 := (RelativeCohomologyFunctor.map_bijective J e.toEquiv
    (restrictedHomeomorph_contMDiff C i U hU) (restrictedHomeomorph_symm_contMDiff C i U hU) hf hg 0).surjective
  have h1 := (RelativeCohomologyFunctor.map_bijective J e.toEquiv
    (restrictedHomeomorph_contMDiff C i U hU) (restrictedHomeomorph_symm_contMDiff C i U hU) hf hg 1).surjective
  have hz := SmoothRelativeLowVanishing.product_exterior_cohomology_zero_and_one (M := U) I
  constructor
  · have := hz.1
    exact h0.subsingleton
  · have := hz.2
    exact h1.subsingleton

end IndexTheory.SpinCIndex.DeterminantChartLowVanishing4
