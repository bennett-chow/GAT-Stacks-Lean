import IndexTheory.SpinCIndex.Applications.RelativeFiniteCoverDetection
import IndexTheory.SpinCIndex.Applications.DeterminantChartLowVanishing4
import IndexTheory.SpinCIndex.Applications.DeterminantChartRelative4

/-!
# Finite-cover real detection on the original determinant line

Construct the actual overlap vanishings from restricted original unitary
charts and reuse finite real/smooth detection. Compactness concerns the original
base, never the total space. Whole-chart comparisons retain their original maps.
-/
noncomputable section
open TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantFiniteDetection4
open IndexTheory.Index.Spin4 IndexTheory.DeRham
open DeterminantLocalChart4 DeterminantChartLowVanishing4 RelativeRegionCohomology
variable {H M : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  (C : SpinCCocycle4 I M ι)
local notation "J" => I.prod 𝓘(ℝ, ℂ)
local notation "S" => DeterminantRelativeClass4.exterior (C := C)

theorem totalRegion_sup (U V : Opens M) :
    totalRegion C (U ⊔ V) = totalRegion C U ⊔ totalRegion C V := rfl

theorem totalRegion_inf (U V : Opens M) :
    totalRegion C (U ⊓ V) = totalRegion C U ⊓ totalRegion C V := rfl

theorem totalRegion_finset_sup {κ : Type*} (U : κ → Opens M) (t : Finset κ) :
    totalRegion C (t.sup U) = t.sup (fun i => totalRegion C (U i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | @insert i t hit ih => simp only [Finset.sup_insert,totalRegion_sup,ih]

/-- An actual finite original chart cover exists on every compact base,
including the empty base. -/
theorem finite_chart_cover [CompactSpace M] : ∃ t : Finset ι, t.sup (chartBase C) = ⊤ := by
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover C.baseSet C.isOpen_baseSet
    (show Set.univ ⊆ ⋃ i, C.baseSet i from fun x _ => Set.mem_iUnion.mpr ⟨C.indexAt x,C.mem_baseSet_at x⟩)
  refine ⟨t,?_⟩
  apply le_antisymm le_top
  intro x _
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨hit,hxi⟩ := Set.mem_iUnion.mp hi
  exact (show chartBase C i ≤ t.sup (chartBase C) from Finset.le_sup hit) hxi


variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Actual H¹ vanishing for every chart-versus-finite-union overlap. -/
theorem overlap_vanishing (i : ι) (t : Finset ι) :
    Subsingleton (RegionGroup J S
      (totalRegion C (chartBase C i) ⊓ t.sup (fun j => totalRegion C (chartBase C j))) 1) := by
  rw [← totalRegion_finset_sup,← totalRegion_inf]
  exact (zero_and_one C i (chartBase C i ⊓ t.sup (chartBase C)) inf_le_left).2

/-- Detect actual degree-two relative classes on any finite original chart cover.
No overlap vanishing, connectedness or nonempty hypothesis is supplied. -/
theorem finite_detect (t : Finset ι) (hcover : t.sup (chartBase C) = ⊤)
    (x y : relCohomology J C.determinantCore.TotalSpace (S : Set C.determinantCore.TotalSpace) 2)
    (hxy : ∀ i, i ∈ t →
      relCohomologyMap (Subtype.val : totalRegion C (chartBase C i) → C.determinantCore.TotalSpace)
        contMDiff_subtype_val (show Set.MapsTo Subtype.val
          (RelativePairDetectionContract.onOpen (S : Set C.determinantCore.TotalSpace)
            (totalRegion C (chartBase C i))) (S : Set C.determinantCore.TotalSpace) from fun _ h => h) 2 x =
      relCohomologyMap (Subtype.val : totalRegion C (chartBase C i) → C.determinantCore.TotalSpace)
        contMDiff_subtype_val (show Set.MapsTo Subtype.val
          (RelativePairDetectionContract.onOpen (S : Set C.determinantCore.TotalSpace)
            (totalRegion C (chartBase C i))) (S : Set C.determinantCore.TotalSpace) from fun _ h => h) 2 y) : x = y := by
  apply RelativeFiniteCoverDetection.global_detect J S
    (fun i => totalRegion C (chartBase C i)) 1 (overlap_vanishing C) t ?_ x y hxy
  rw [← totalRegion_finset_sup,hcover]
  rfl


/-- Equality on the whole original product charts detects actual global
relative degree-two classes. The compact base supplies the finite cover, and
all real/smooth overlap vanishings are proved above. -/
theorem unique_of_chart_pullbacks [CompactSpace M]
    (x y : relCohomology J C.determinantCore.TotalSpace (S : Set C.determinantCore.TotalSpace) 2)
    (hxy : ∀ i,
      relCohomologyMap (chartEmbedding C i) (chartEmbedding_contMDiff C i)
        (DeterminantChartRelative4.chartEmbedding_mapsTo_exterior (C := C) i) 2 x =
      relCohomologyMap (chartEmbedding C i) (chartEmbedding_contMDiff C i)
        (DeterminantChartRelative4.chartEmbedding_mapsTo_exterior (C := C) i) 2 y) : x = y := by
  obtain ⟨t,ht⟩ := finite_chart_cover C
  apply finite_detect C t ht x y
  intro i _hi
  let U := chartBase C i
  let T := totalRegion C U
  let e := restrictedHomeomorph C i U le_rfl
  let R := RelativePairDetectionContract.onOpen (S : Set C.determinantCore.TotalSpace) T
  have hf : Set.MapsTo e R (DeterminantChartRelative4.chartExterior (C := C) i) :=
    fun p hp => (restrictedHomeomorph_exterior C i U le_rfl p).mp hp
  have hg : Set.MapsTo e.symm (DeterminantChartRelative4.chartExterior (C := C) i) R := by
    intro p hp
    apply (restrictedHomeomorph_exterior C i U le_rfl (e.symm p)).mpr
    change e (e.symm p) ∈ _
    rwa [e.apply_symm_apply]
  let r := relCohomologyMap (I := J) (Subtype.val : T → C.determinantCore.TotalSpace)
    contMDiff_subtype_val (show Set.MapsTo (Subtype.val : T → C.determinantCore.TotalSpace)
      R (S : Set C.determinantCore.TotalSpace) from fun _ h => h) 2
  let q := relCohomologyMap e.symm (restrictedHomeomorph_symm_contMDiff C i U le_rfl) hg 2
  have hq : Function.Injective q :=
    (RelativeCohomologyFunctor.map_bijective J e.toEquiv.symm
      (restrictedHomeomorph_symm_contMDiff C i U le_rfl)
      (restrictedHomeomorph_contMDiff C i U le_rfl) hg hf 2).injective
  change r x = r y
  apply hq
  change (q.comp r) x = (q.comp r) y
  have hqr : q.comp r =
      relCohomologyMap (chartEmbedding C i) (chartEmbedding_contMDiff C i)
        (DeterminantChartRelative4.chartEmbedding_mapsTo_exterior (C := C) i) 2 :=
    RelativeCohomologyFunctor.map_comp J _ _ _ _ _ _ _
  rw [hqr]
  exact hxy i

end IndexTheory.SpinCIndex.DeterminantFiniteDetection4
