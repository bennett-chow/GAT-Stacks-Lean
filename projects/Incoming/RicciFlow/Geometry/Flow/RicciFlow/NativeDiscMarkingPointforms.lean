/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointinitial
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # The two background forms from scalar potentials on the resolution -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

/-- A closed real form with the prescribed Levi values on every chart and
every open restriction. The second slot always uses the actual complex structure. -/
def nativeDiscPointBackground {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (H : Y → E → ℝ)
    (C : Form E Y 2) : Prop :=
  IsClosedReal11 C ∧
  (∀ p, ∀ z ∈ U p, ∀ w,
    let x := (c p).symm z
    let v := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c p).symm z w
    nativeDiscLevi (H p) z w = C x ![v, J x v]) ∧
  ∀ (Ω : TopologicalSpace.Opens Y) (hn : Nonempty Ω),
    let B := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C
    let S := fun p => (c p).subtypeRestr hn
    ∀ p, ∀ z ∈ U p ∩ (S p).target, ∀ w,
      let x := (S p).symm z
      let v := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z w
      nativeDiscLevi (H p) z w = B x ![v, J x v]

/-- Smooth scalar potentials with pluriharmonic differences determine a unique
closed real (1,1) form. No positivity or rank is needed for gluing. -/
def nativeDiscMarkingPointformsContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ∞ Y]
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (H : Y → E → ℝ),
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
    (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
    (∀ p, ∀ z ∈ U p, ContDiffAt ℝ ∞ (H p) z) →
    (∀ y p, y ∈ (c p).source → c p y ∈ U p → ∀ w,
      nativeDiscLevi (H y - H p ∘ c p ∘ (c y).symm) (c y y) w = 0) →
    ∃! C : Form E Y 2, nativeDiscPointBackground c U H C

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
open private fubini_unique from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFubini
open private open_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, Y; ℝ⟯

private lemma forms_extension [T2Space Y] (c : OpenPartialHomeomorph Y E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) (U : Set E) (ho : IsOpen U)
    (H : E → ℝ) (hs : ∀ z ∈ U, ContDiffAt ℝ ∞ H z)
    (x : Y) (hx : x ∈ c.source) (hu : c x ∈ U) :
    ∃ L : Sc, ⇑L =ᶠ[𝓝 x] H ∘ c := by
  have h : ∀ y ∈ c.source ∩ c ⁻¹' U, ContMDiffAt II 𝓘(ℝ) ∞ (H ∘ c) y := by
    intro y hy
    exact (contMDiffAt_iff_contDiffAt.mpr (hs _ hy.2)).comp y
      (contMDiffAt_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hy.1)
  obtain ⟨L, hL⟩ := smooth_extension (isCompact_singleton (x := x))
    (c.isOpen_inter_preimage ho) (singleton_subset_iff.mpr ⟨hx, hu⟩) _ h
  exact ⟨L, hL x rfl⟩

omit [FiniteDimensional ℂ E] in
private lemma forms_ext (A B : Form E Y 2) (ha : FCapacityCanonicalApproximation.IsReal11 A)
    (hb : FCapacityCanonicalApproximation.IsReal11 B)
    (c : OpenPartialHomeomorph Y E) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y)
    (x : Y) (hx : x ∈ c.source)
    (hd : ∀ w, let v := mfderiv II II c.symm (c x) w
      let y := c.symm (c x)
      A y ![v, J y v] = B y ![v, J y v]) :
    A x = B x := by
  have hr := ComplexManifold.maximalAtlas_real hc
  have hm : c.MDifferentiable II II :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hr).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hr).mdifferentiableOn (by simp)⟩
  have he : A (c.symm (c x)) = B (c.symm (c x)) := by
    apply fubini_unique _ _ ha hb
    intro v
    obtain ⟨w, rfl⟩ := (hm.symm.mfderiv_bijective (c.map_source hx)).2 v
    exact hd w
  rwa [c.left_inv hx] at he

private lemma forms_compare (L R : Sc) (c : OpenPartialHomeomorph Y E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) (x : Y) (hx : x ∈ c.source)
    (f g : E → ℝ) (hf : f =ᶠ[𝓝 (c x)] ⇑L ∘ c.symm)
    (hg : g =ᶠ[𝓝 (c x)] ⇑R ∘ c.symm)
    (hz : ∀ w, nativeDiscLevi (f - g) (c x) w = 0) :
    manifoldDdc J L L.contMDiff x = manifoldDdc J R R.contMDiff x := by
  have h := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)
  obtain ⟨hs, hl⟩ := native_disc_intrinsic_levi L c.symm _ f h hf
  obtain ⟨ht, hr⟩ := native_disc_intrinsic_levi R c.symm _ g h hg
  apply forms_ext _ _ (isReal11_manifoldDdc L.contMDiff) (isReal11_manifoldDdc R.contMDiff)
    c hc x hx
  intro w
  refine (hl w).symm.trans (Eq.trans ?_ (hr w))
  have hv := (native_disc_affine_levi f g (c x) (-1) 0 hs ht).2 w
  have he : (fun z => f z + -1 * g z + 0) = f - g := by
    funext z
    simp only [Pi.sub_apply, neg_one_mul, add_zero, sub_eq_add_neg]
  rw [he, neg_one_mul, ← sub_eq_add_neg] at hv
  exact sub_eq_zero.mp (hv.symm.trans (hz w))

omit [FiniteDimensional ℂ E] in
private lemma forms_restrict (C : Form E Y 2) (c : OpenPartialHomeomorph Y E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y)
    (Ω : TopologicalSpace.Opens Y) (hn : Nonempty Ω) (z : E) (hz : z ∈ c.target)
    (hs : z ∈ (c.subtypeRestr hn).target) (w : E) :
    let S := c.subtypeRestr hn
    let x := S.symm z
    let v := mfderiv II II S.symm z w
    let u := mfderiv II II c.symm z w
    C (c.symm z) ![u, J (c.symm z) u] =
      DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C x
        ![v, J x v] := by
  intro S x v u
  have he : (Subtype.val : Ω → Y) ∘ S.symm =ᶠ[𝓝 z] c.symm := by
    filter_upwards [S.open_target.mem_nhds hs] with a ha
    exact c.subtypeRestr_symm_apply hn ha
  have hd : ContMDiffAt II II ∞ S.symm z := by
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact (contMDiffAt_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc)
      hz).congr_of_eventuallyEq he
  have hder := mfderiv_comp z
    (contMDiff_subtype_val (I := II) (U := Ω) (n := ∞) (S.symm z) |>.mdifferentiableAt
      (by decide)) (hd.mdifferentiableAt (by decide))
  rw [he.mfderiv_eq] at hder
  have hvec : u = v :=
    (DFunLike.congr_fun hder w).trans (mfderiv_subtype_val_apply Ω x v)
  have hp : (x : Y) = c.symm z := he.self_of_nhds
  rw [open_pair, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
  rw [hvec, hp]

private lemma forms_glue (L : Y → Sc) (B : Y → Form E Y 2)
    (hb : ∀ x, B x = manifoldDdc J (L x) (L x).contMDiff)
    (he : ∀ x, ∀ᶠ y in 𝓝 x, B y y = B x y) :
    ∃ C : Form E Y 2, IsClosedReal11 C ∧ ∀ x, C x = B x x := by
  let C : Form E Y 2 := ⟨fun x => B x x, by
    intro x
    apply ((B x).contMDiff x).congr_of_eventuallyEq
    filter_upwards [he x] with y hy
    exact congrArg (fun v : TangentSpace II y [⋀^Fin 2]→L[ℝ] ℝ =>
      TotalSpace.mk' (E := fun z : Y => TangentSpace II z [⋀^Fin 2]→L[ℝ] ℝ)
        (E [⋀^Fin 2]→L[ℝ] ℝ) y v) hy⟩
  refine ⟨C, ⟨?_, ?_⟩, fun _ => rfl⟩
  · apply ContMDiffSection.ext
    intro x
    rw [DifferentialForm.exteriorDerivative_congr_of_eventuallyEq
      (α := C) (α' := B x) (he x), hb, exteriorDerivative_manifoldDdc]
  · intro x
    change ∀ v w, B x x ![J x v, J x w] = B x x ![v, w]
    rw [hb]
    exact isReal11_manifoldDdc (L x).contMDiff x

/-- Compare smooth extensions at the center of each transition. Polarizing
there identifies the full two-form. Its differential is checked locally. -/
theorem native_disc_marking_pointforms : nativeDiscMarkingPointformsContract := by
  intro E _ _ _ Y _ _ _ _ c U H hc hu hs hz
  choose L hL using fun y => forms_extension (c y) (hc y) (U y) (hu y).2.1
    (H y) (hs y) y (hu y).1 (hu y).2.2.2
  let B := fun y => manifoldDdc J (L y) (L y).contMDiff
  have hmatch (y p : Y) (hy : y ∈ (c p).source) (hw : c p y ∈ U p)
      (R : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯) (hr : ⇑R =ᶠ[𝓝 y] H p ∘ c p) :
      B y y = manifoldDdc J R R.contMDiff y := by
    have ht := (c y).map_source (hu y).1
    have hd : Tendsto (c y).symm (𝓝 (c y y)) (𝓝 y) := by
      simpa only [ContinuousAt, (c y).left_inv (hu y).1] using (c y).continuousAt_symm ht
    refine forms_compare (L y) R (c y) (hc y) y (hu y).1 _ _ ?_ ?_ (hz y p hy hw)
    · filter_upwards [(hL y).comp_tendsto hd, (c y).open_target.mem_nhds ht] with z h ha
      exact (congrArg (H y) ((c y).right_inv ha).symm).trans h.symm
    · exact hr.symm.comp_tendsto hd
  have he (x : Y) : ∀ᶠ y in 𝓝 x, B y y = B x y := by
    have hh : ∀ᶠ y in 𝓝 x, c x y ∈ U x :=
      ((c x).continuousAt (hu x).1).eventually ((hu x).2.1.eventually_mem (hu x).2.2.2)
    filter_upwards [(c x).open_source.mem_nhds (hu x).1, hh,
      (hL x).eventuallyEq_nhds] with y hy hw hr
    exact hmatch y x hy hw (L x) hr
  obtain ⟨C, hC, hB⟩ := forms_glue L B (fun _ => rfl) he
  have hchart (p : Y) (z : E) (h : z ∈ U p) (w : E) :
      let x := (c p).symm z
      let v := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c p).symm z w
      nativeDiscLevi (H p) z w = C x ![v, J x v] := by
    intro x v
    have ht := (hu p).2.2.1 h
    have hx : x ∈ (c p).source := (c p).map_target ht
    have hw : c p x ∈ U p := ((c p).right_inv ht).symm ▸ h
    obtain ⟨R, hr⟩ := forms_extension (c p) (hc p) (U p) (hu p).2.1 _ (hs p) x hx hw
    have hk : H p =ᶠ[𝓝 z] ⇑R ∘ (c p).symm := by
      filter_upwards [hr.comp_tendsto ((c p).continuousAt_symm ht),
        (c p).open_target.mem_nhds ht] with u hu' ha
      exact (congrArg (H p) ((c p).right_inv ha).symm).trans hu'.symm
    rw [hB, hmatch x p hx hw R hr]
    exact (native_disc_intrinsic_levi R _ _ _ (contMDiffAt_symm_of_mem_maximalAtlas
      (hc p) ht) hk).2 w
  refine ⟨C, ⟨hC, hchart, ?_⟩, ?_⟩
  · intro Ω hn _ _ p z h w
    exact (hchart p z h.1 w).trans
      (forms_restrict C (c p) (hc p) Ω hn z ((hu p).2.2.1 h.1) h.2 w)
  · intro D hD
    apply ContMDiffSection.ext
    intro x
    apply forms_ext D C hD.1.2 hC.2 (c x) (hc x) x (hu x).1
    exact fun w => (hD.2.1 x _ (hu x).2.2.2 w).symm.trans (hchart x _ (hu x).2.2.2 w)

end DifferentialGeometry.PDE.RicciFlow
end
