/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.RegularEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RegularProjectGerm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Exterior

/-! # The canonical smooth exterior above a regular potential threshold

The exterior is an actual open submanifold of the whole regular locus.
Its map back to the underlying orbifold is inclusion and its metric is the
restriction of the previously constructed regular metric. At a regular lift
of any orbifold chart the differential is identified with the known sheet map.
-/
noncomputable section
open Set Filter Bundle Manifold Topology
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- The open superlevel in the manifold of all regular points. -/
def SmoothFunction.regularSuperlevel (f : SmoothFunction A) (b : ℝ) :
    TopologicalSpace.Opens A.regularOpen :=
  ⟨{x | b < f x.val},isOpen_lt continuous_const (f.continuous.comp continuous_subtype_val)⟩

variable [T2Space X]
/-- The regular superlevel with its restricted smooth metric is an actual
smooth exterior whenever every point of the full superlevel is regular. -/
def RiemannianMetric.superlevelExterior (g : RiemannianMetric A) (f : SmoothFunction A) (b : ℝ)
    (hr : ∀ x, b < f x → A.Regular x) (hne : Nonempty (f.regularSuperlevel b)) :
    SmoothExterior g f (f.regularSuperlevel b) := by
  let O := f.regularSuperlevel b
  let : Nonempty O := hne
  let j (x : O) : X := x.val.val
  let hj : IsOpenEmbedding j :=
    A.regularOpen.isOpen.isOpenEmbedding_subtypeVal.comp O.isOpen.isOpenEmbedding_subtypeVal
  let e := hj.toOpenPartialHomeomorph j
  have ht : e.target = {p | b < f p} := by
    rw [show e.target = range j from hj.toOpenPartialHomeomorph_target j]
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · exact fun h => ⟨⟨⟨p,hr p h⟩,h⟩,rfl⟩
  have hh {p : X} (hp : p ∈ e.target) : b < f p := by rwa [ht] at hp
  let base : A.regularOpen := (Classical.choice hne).val
  have hsub (p : X) (z : (A.chart p).Domain) (hz : (A.chart p).project z ∈ e.target) :
      (e.symm ((A.chart p).project z)).val = A.regularProject base p z := by
    have h := e.right_inv hz
    have hR := hr _ (hh hz)
    rw [A.regularProject_of_regular base p z hR]
    exact Subtype.ext h
  have hF (p : X) (z : (A.chart p).Domain) (hz : (A.chart p).project z ∈ e.target) :
      IsLocalDiffeomorphAt model model ∞ (e.symm ∘ (A.chart p).project) z := by
    let F := e.symm ∘ (A.chart p).project
    have hreg := A.regularProject_local base p (⟨z,hr _ (hh hz)⟩ : A.regularSheet p)
    apply IsLocalDiffeomorphAt.of_comp_left (isLocalDiffeomorph_subtype_val O (F z)) _
      ((e.symm.continuousAt hz).comp (A.chart p).continuous_project.continuousAt)
    apply IsLocalDiffeomorphAt.of_eventuallyEq _ hreg
    filter_upwards [(A.chart p).continuous_project.continuousAt (e.open_target.mem_nhds hz)]
      with u hu using hsub p u hu
  refine ⟨e,rfl,b,ht,fun p hp => hr p (hh hp),hF,g.regularMetric.restrictOpen O,
    ⟨fun x => f.regularPotential x.val,f.regularPotential.contMDiff.comp
      (isLocalDiffeomorph_subtype_val O).contMDiff⟩,fun _ => rfl,?_⟩
  intro p z hz a w
  let F := e.symm ∘ (A.chart p).project
  let z' : A.regularSheet p := ⟨z,hr _ (hh hz)⟩
  have hbase : (F z).val = A.sheetMap p z' := Subtype.ext (e.right_inv hz)
  have hev : (Subtype.val : O → A.regularOpen) ∘ F =ᶠ[𝓝 z] A.regularProject base p := by
    filter_upwards [(A.chart p).continuous_project.continuousAt (e.open_target.mem_nhds hz)]
      with u hu using hsub p u hu
  have hd (v : V) : mfderiv model model F z v = mfderiv model model (A.sheetMap p) z' v := by
    have h := DFunLike.congr_fun (hev.mfderiv_eq (I := model) (I' := model)) v
    rw [DifferentialGeometry.Topology.mfderiv_subtypeVal_comp] at h
    exact h.trans (A.regularProject_derivative base p z' v)
  change (g.lift p).inner z a w = g.regularMetric.inner (F z).val
    (mfderiv model model F z a) (mfderiv model model F z w)
  let Q (q : A.regularOpen) (v w : V) := g.regularMetric.inner q v w
  exact (g.regularMetric_sheet p z' a w).trans
    (show Q (A.sheetMap p z') (mfderiv model model (A.sheetMap p) z' a)
        (mfderiv model model (A.sheetMap p) z' w) =
      Q (F z).val (mfderiv model model F z a) (mfderiv model model F z w) from by
        rw [hd a,hd w,hbase])

end BryantOrbifold
