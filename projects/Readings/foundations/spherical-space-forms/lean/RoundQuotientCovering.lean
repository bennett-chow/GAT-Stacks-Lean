import DifferentialGeometry.Geometry.Metric.Sphere.QuotientDescent
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Covering.Basic

namespace QuotientLocalSheets

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A section onto an open set gives an open partial homeomorphism for the projection. -/
theorem sheet_of_open_section (p : X → Y) (hp : Continuous p) {y : Y}
    (W : TopologicalSpace.Opens Y) (V : TopologicalSpace.Opens X) (hy : y ∈ W)
    (s : W ≃ₜ V) (section_eq : ∀ w : W, p (s w) = (w : Y)) :
    ∃ e : OpenPartialHomeomorph X Y, y ∈ e.target ∧ Set.EqOn p e e.source := by
  let _ : Nonempty X := ⟨(s ⟨y, hy⟩ : X)⟩
  have hrestrict : (fun v : V ↦ p v) = (Subtype.val : W → Y) ∘ s.symm := by
    funext z
    simpa using section_eq (s.symm z)
  have hemb : Topology.IsOpenEmbedding ((fun v : V ↦ p v)) := by
    rw [hrestrict]
    exact W.isOpen.isOpenEmbedding_subtypeVal.comp s.symm.isOpenEmbedding
  have hi : Set.InjOn p V := fun _ ha _ hb h ↦ congrArg Subtype.val (hemb.injective (a₁ := ⟨_, ha⟩) (a₂ := ⟨_, hb⟩) h)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    hi.toPartialEquiv hp.continuousOn hemb.isOpenMap V.isOpen
  refine ⟨e, ?_, fun _ _ ↦ rfl⟩
  exact ⟨s ⟨y, hy⟩, (s ⟨y, hy⟩).2, section_eq ⟨y, hy⟩⟩

/-- One open sheet above each basepoint and transitivity on fibers supply a local
homeomorphism at every point of the total space. -/
theorem isLocalHomeomorph_of_sheet_translates (p : X → Y)
    (sheet : ∀ y, ∃ e : OpenPartialHomeomorph X Y, y ∈ e.target ∧ Set.EqOn p e e.source)
    (transitive : ∀ u x, p u = p x → ∃ d : X ≃ₜ X, d u = x ∧ ∀ z, p (d z) = p z) :
    IsLocalHomeomorph p := by
  apply IsLocalHomeomorph.mk
  intro x
  obtain ⟨e, hx, he⟩ := sheet (p x)
  have hu := e.map_target hx
  obtain ⟨d, hd, hinv⟩ :=
    transitive (e.symm (p x)) x ((he hu).trans (e.right_inv hx))
  refine ⟨d.symm.toOpenPartialHomeomorph.trans e, ⟨Set.mem_univ x, ?_⟩, ?_⟩
  · change d.symm x ∈ e.source
    rwa [← hd, d.symm_apply_apply]
  · intro z hz
    change p z = e (d.symm z)
    exact (by simpa using hinv (d.symm z) : p z = p (d.symm z)).trans (he hz.2)

/-- A continuous self-map over a locally homeomorphic projection from a connected
Hausdorff space is the identity if it fixes one point. -/
theorem eq_id_of_fixed_point [PreconnectedSpace X] [T2Space X] {p : X → Y}
    (hp : IsLocalHomeomorph p) (d : X → X) (hd : Continuous d) (hproject : p ∘ d = p)
    (x : X) (fixed : d x = x) : d = id :=
  (T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocallyInjective hd continuous_id hproject x fixed

#print axioms sheet_of_open_section
#print axioms isLocalHomeomorph_of_sheet_translates
#print axioms eq_id_of_fixed_point

end QuotientLocalSheets

open Metric Module
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.RoundQuotientData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)] [NeZero n]
variable (D : RoundQuotientData E n)

/-- A section at each point of the base supplies a lift of that point. -/
theorem proj_surjective : Function.Surjective D.proj := by
  intro y
  let s := D.section_at y
  exact ⟨s.s ⟨y, s.mem⟩, s.isSec ⟨y, s.mem⟩⟩

/-- The open sections and the orbit-fiber condition give inverse charts at every lift. -/
theorem proj_isLocalHomeomorph : IsLocalHomeomorph D.proj := by
  apply QuotientLocalSheets.isLocalHomeomorph_of_sheet_translates
  · intro y
    let s := D.section_at y
    exact QuotientLocalSheets.sheet_of_open_section D.proj D.proj_smooth.continuous
      s.W s.V s.mem s.s.toHomeomorph s.isSec
  · intro a b hab
    obtain ⟨γ, hγ⟩ := D.proj_eq_imp a b hab
    exact ⟨(sphereDiffeo (n := n) (D.ρ γ)).toHomeomorph, hγ, D.proj_smul γ⟩

/-- The given map out of the compact sphere is a covering projection. -/
theorem proj_isCoveringMap : IsCoveringMap D.proj := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  apply IsCoveringMapOn.of_openPartialHomeomorph D.proj_smooth.continuous
  intro x _
  obtain ⟨e, hx, he⟩ := D.proj_isLocalHomeomorph x
  exact ⟨e, hx, he.symm⟩

/-- A point stabilizer in the presented group is precisely the kernel of its representation. -/
theorem sphereDiffeo_fixed_iff (γ : D.Γ) (x : sphere (0 : E) 1) :
    sphereDiffeo (n := n) (D.ρ γ) x = x ↔ D.ρ γ = 1 := by
  constructor
  · intro hfix
    have hfr : 1 < finrank ℝ E := by
      rw [show finrank ℝ E = n + 1 from Fact.out]
      exact Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))
    letI : PreconnectedSpace (sphere (0 : E) 1) :=
      Subtype.preconnectedSpace (isPreconnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank hfr) (0 : E) 1)
    have hevery := QuotientLocalSheets.eq_id_of_fixed_point D.proj_isLocalHomeomorph
      (sphereDiffeo (n := n) (D.ρ γ)) (sphereDiffeo (n := n) (D.ρ γ)).continuous
      (funext (D.proj_smul γ)) x hfix
    apply sphereDiffeo_inj (E := E) (n := n)
    apply Diffeomorph.ext
    intro z
    exact congrFun hevery z
  · intro hid
    rw [hid]
    rfl

#print axioms proj_surjective
#print axioms proj_isLocalHomeomorph
#print axioms proj_isCoveringMap
#print axioms sphereDiffeo_fixed_iff

end DifferentialGeometry.Geometry.RoundQuotientData
