/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-! # A connected compact transverse surface has one radial sheet

The proof uses a continuous height that distinguishes points of each fiber.
It applies to the radial projection of an embedded transverse torus as well as
to other local homeomorphisms with ordered fibers.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace RicciFlowStacksProject.RadialGraph

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
variable {p : E → B} {h : E → ℝ}

/-- The pairs for which the second point lies strictly below the first on one fiber. -/
private def below (p : E → B) (h : E → ℝ) : Set (E × E) :=
  {v | p v.2 = p v.1 ∧ h v.2 < h v.1}

private theorem below_closed (hp : IsLocalHomeomorph p) (hh : Continuous h)
    (hsep : Function.Injective fun x => (p x, h x)) : IsClosed (below p h) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hn
  by_cases hxy : p y = p x
  · by_cases hsame : x = y
    · subst y
      obtain ⟨U, hU, hx, hinj⟩ := hp.isLocallyInjective x
      have hN := (hU.prod hU).mem_nhds (show (x,x) ∈ U ×ˢ U from ⟨hx, hx⟩)
      filter_upwards [hN] with z hz
      intro hrel
      have eq := hinj hz.2 hz.1 hrel.1
      exact (ne_of_lt hrel.2) (congrArg h eq)
    · have hne : h x ≠ h y := fun he => hsame (hsep (Prod.ext hxy.symm he))
      have hstrict : h x < h y := lt_of_le_of_ne
        (le_of_not_gt fun ht => hn (show (x,y) ∈ below p h from ⟨hxy, ht⟩)) hne
      have op : IsOpen {z : E × E | h z.1 < h z.2} :=
        isOpen_lt (hh.comp continuous_fst) (hh.comp continuous_snd)
      filter_upwards [op.mem_nhds hstrict] with z hz
      exact fun hrel => (not_lt.mpr (le_of_lt hz)) hrel.2
  · have op : IsOpen {z : E × E | p z.2 ≠ p z.1} :=
      (isClosed_eq (hp.continuous.comp continuous_snd)
        (hp.continuous.comp continuous_fst)).isOpen_compl
    filter_upwards [op.mem_nhds hxy] with z hz
    exact fun hrel => hz hrel.1

omit [T2Space B] in
private theorem above_open (hp : IsLocalHomeomorph p) (hh : Continuous h) :
    IsOpen (Prod.fst '' below p h) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨⟨x, y⟩, ⟨hpy, hy⟩, rfl⟩
  obtain ⟨a, hya, hax⟩ := exists_between hy
  have U : IsOpen (p '' (h ⁻¹' Iio a)) := hp.isOpenMap _ (isOpen_Iio.preimage hh)
  have V : IsOpen (p ⁻¹' (p '' (h ⁻¹' Iio a))) := U.preimage hp.continuous
  have hx : x ∈ p ⁻¹' (p '' (h ⁻¹' Iio a)) := ⟨y, hya, hpy⟩
  filter_upwards [V.mem_nhds hx, ((isOpen_Ioi.preimage hh).mem_nhds hax)] with z hz ha
  obtain ⟨w, hw, hpz⟩ := hz
  exact ⟨(z,w), ⟨hpz, lt_trans hw ha⟩, rfl⟩

/-- A connected compact space with a locally invertible projection and
distinct real heights in each fiber projects injectively. -/
theorem projection_injective [CompactSpace E] [T2Space E] [PreconnectedSpace E]
    (hp : IsLocalHomeomorph p) (hh : Continuous h)
    (hsep : Function.Injective fun x => (p x, h x)) : Function.Injective p := by
  intro x y heq
  let A := Prod.fst '' below p h
  have hA : IsClopen A :=
    ⟨((below_closed hp hh hsep).isCompact.image continuous_fst).isClosed, above_open hp hh⟩
  have hnonempty : (univ : Set E).Nonempty := ⟨x, trivial⟩
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMinOn hnonempty hh.continuousOn
  have hmA : m ∉ A := by
    rintro ⟨⟨b, a⟩, hr, rfl⟩
    exact (not_lt.mpr (hm (mem_univ a))) hr.2
  have empty : A = ∅ := (isClopen_iff.mp hA).resolve_right (fun hu => hmA (hu ▸ mem_univ m))
  apply hsep
  refine Prod.ext heq (le_antisymm ?_ ?_)
  · by_contra! h
    have : x ∈ A := ⟨(x,y), ⟨heq.symm, h⟩, rfl⟩
    simp only [empty, notMem_empty] at this
  · by_contra! h
    have : y ∈ A := ⟨(y,x), ⟨heq, h⟩, rfl⟩
    simp only [empty, notMem_empty] at this

/-- Over a connected base, every radial line meets the compact connected
transverse surface in exactly one point, continuously in the basepoint. -/
theorem radial_graph [CompactSpace E] [T2Space E] [ConnectedSpace E] [PreconnectedSpace B]
    (hp : IsLocalHomeomorph p) (hh : Continuous h)
    (hsep : Function.Injective fun x => (p x, h x)) :
    ∃ e : E ≃ₜ B, (⇑e : E → B) = p ∧
      ∃ u : C(B, ℝ), (fun x => (p x, h x)) = fun x => (p x, u (p x)) := by
  have hRange : IsClopen (range p) :=
    ⟨isCompact_range hp.continuous |>.isClosed, hp.isOpenMap.isOpen_range⟩
  have hsurj : Function.Surjective p := range_eq_univ.mp
    ((isClopen_iff.mp hRange).resolve_left (range_nonempty p).ne_empty)
  let e := hp.toHomeomorphOfBijective ⟨projection_injective hp hh hsep, hsurj⟩
  refine ⟨e, rfl, ⟨h ∘ e.symm, hh.comp e.symm.continuous⟩, ?_⟩
  funext x
  change (p x, h x) = (p x, h (e.symm (e x)))
  rw [e.symm_apply_apply]

/-- A subset of a product whose first projection is locally invertible is
literally the graph of a single continuous height under the compactness
and connectedness hypotheses. -/
theorem embedded_surface_is_graph [PreconnectedSpace B] (S : Set (B × ℝ))
    [CompactSpace S] [ConnectedSpace S]
    (hp : IsLocalHomeomorph fun x : S => (x : B × ℝ).1) :
    ∃ u : C(B, ℝ), S = {z | z.2 = u z.1} := by
  let proj := fun x : S => (x : B × ℝ).1
  let height := fun x : S => (x : B × ℝ).2
  have hh : Continuous height := continuous_snd.comp continuous_subtype_val
  have hj : Function.Injective fun x => (proj x, height x) :=
    fun _ _ h => Subtype.ext h
  obtain ⟨e, he, u, h⟩ := radial_graph hp hh hj
  have huv (x : S) : height x = u (proj x) := congrArg Prod.snd (congrFun h x)
  refine ⟨u, Set.ext fun z => ⟨fun hz => huv ⟨z, hz⟩, fun hz => ?_⟩⟩
  let a := e.symm z.1
  have ha : proj a = z.1 := by
    change (fun x : S => (x : B × ℝ).1) (e.symm z.1) = z.1
    rw [← he, e.apply_symm_apply]
  have hza : (a : B × ℝ) = z := Prod.ext ha ((huv a).trans (ha ▸ hz.symm))
  exact hza ▸ a.property

/-- Slide an entire product in its real coordinate. At time one this takes
the graph of u to the constant level c and remains a homeomorphism for every t. -/
def levelSlide (u : C(B, ℝ)) (c t : ℝ) : B × ℝ ≃ₜ B × ℝ where
  toFun z := (z.1, z.2 + t * (c - u z.1))
  invFun z := (z.1, z.2 - t * (c - u z.1))
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [T2Space B] in
theorem continuous_slide (u : C(B, ℝ)) (c : ℝ) :
    Continuous (fun v : ℝ × (B × ℝ) => levelSlide u c v.1 v.2) := by
  change Continuous (fun v : ℝ × (B × ℝ) => (v.2.1, v.2.2 + v.1 * (c-u v.2.1)))
  fun_prop

/-- The isotopy begins at the identity and ends on the selected level, with the
original basepoint of every point fixed throughout. -/
theorem straightens_transverse_surface [PreconnectedSpace B] (S : Set (B × ℝ))
    [CompactSpace S] [ConnectedSpace S]
    (hp : IsLocalHomeomorph fun x : S => (x : B × ℝ).1) (c : ℝ) :
    ∃ J : ℝ → (B × ℝ ≃ₜ B × ℝ),
      Continuous (fun v : ℝ × (B × ℝ) => J v.1 v.2) ∧
      (∀ z, J 0 z = z) ∧ (∀ t z, (J t z).1 = z.1) ∧
      J 1 '' S = {z | z.2 = c} := by
  obtain ⟨u, hS⟩ := embedded_surface_is_graph S hp
  refine ⟨levelSlide u c, continuous_slide u c, fun z => ?_, fun _ _ => rfl, ?_⟩
  · simp [levelSlide]
  · rw [hS]
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      change v.2 + 1 * (c - u v.1) = c
      rw [show v.2 = u v.1 from hv]
      simp
    · intro hz
      refine ⟨(z.1, u z.1), rfl, Prod.ext rfl ?_⟩
      change u z.1 + 1 * (c - u z.1) = z.2
      rw [show z.2 = c from hz]
      simp

omit [T2Space B] in
/-- On B × {0,1} each sheet projects locally homeomorphically, yet there are two
points of different height in every fiber. This tests the connectedness assumption. -/
theorem two_sheets (b : B) :
    IsLocalHomeomorph (Prod.fst : B × Bool → B) ∧
    ¬Function.Injective (Prod.fst : B × Bool → B) := by
  constructor
  · apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    let U : Set (B × Bool) := Prod.snd ⁻¹' {x.2}
    have hU : IsOpen U := (isOpen_discrete _).preimage continuous_snd
    refine ⟨U, hU.mem_nhds (mem_singleton _), ?_⟩
    apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_fst.comp continuous_subtype_val) _
      (isOpenMap_fst.comp hU.isOpenEmbedding_subtypeVal.isOpenMap)
    intro v w h
    apply Subtype.ext
    exact Prod.ext h ((show v.val.2 = x.2 from v.property).trans
      (show w.val.2 = x.2 from w.property).symm)
  · intro hj
    have h := hj (a₁ := (b,false)) (a₂ := (b,true)) rfl
    exact Bool.false_ne_true (congrArg Prod.snd h)

/-- The projection of a genuine graph is a homeomorphism. -/
def graphChart (u : C(B, ℝ)) : B ≃ₜ {z : B × ℝ | z.2 = u z.1} where
  toFun x := ⟨(x,u x), rfl⟩
  invFun z := z.val.1
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl z.property.symm)
  continuous_toFun := (continuous_id.prodMk u.continuous).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

/-- An actual compact two-torus can be placed at any continuous radial height.
Pass its image through the transverse-surface theorem. -/
theorem torus_graph_calibration (u : C(Circle × Circle, ℝ)) (c : ℝ) :
    let S := {z : (Circle × Circle) × ℝ | z.2 = u z.1}
    ∃ J : ℝ → ((Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ),
      Continuous (fun v : ℝ × ((Circle × Circle) × ℝ) => J v.1 v.2) ∧
      (∀ z, J 0 z = z) ∧ (∀ t z, (J t z).1 = z.1) ∧
      J 1 '' S = {z | z.2 = c} := by
  let S := {z : (Circle × Circle) × ℝ | z.2 = u z.1}
  let e := graphChart u
  let : CompactSpace S := e.compactSpace
  let : ConnectedSpace S := e.connectedSpace_iff.mp inferInstance
  exact straightens_transverse_surface S e.symm.isLocalHomeomorph c

end RicciFlowStacksProject.RadialGraph

end

/-! # Smooth straightening in a radial product collar -/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace RicciFlowStacksProject.RadialGraph

variable {V H E B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace E] [ChartedSpace H E] [TopologicalSpace B] [ChartedSpace H B]

/-- The slide along the real coordinate is a diffeomorphism on the entire product,
with inverse given by the opposite displacement. -/
def smoothLevelSlide {u : B → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (c t : ℝ) :
    (B × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (B × ℝ) where
  toFun z := (z.1, z.2 + t * (c - u z.1))
  invFun z := (z.1, z.2 - t * (c - u z.1))
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := contMDiff_fst.prodMk <|
    contMDiff_snd.add (contMDiff_const.mul (contMDiff_const.sub (hu.comp contMDiff_fst)))
  contMDiff_invFun := contMDiff_fst.prodMk <|
    contMDiff_snd.sub (contMDiff_const.mul (contMDiff_const.sub (hu.comp contMDiff_fst)))

/-- The product diffeomorphisms vary smoothly with the time parameter. -/
theorem smooth_level_slide_family {u : B → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (c : ℝ) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun v : ℝ × (B × ℝ) => smoothLevelSlide hu c v.1 v.2) := by
  change ContMDiff _ _ ∞ (fun v : ℝ × (B × ℝ) => (v.2.1, v.2.2 + v.1 * (c - u v.2.1)))
  exact contMDiff_snd.fst.prodMk <| contMDiff_snd.snd.add <|
    contMDiff_fst.mul (contMDiff_const.sub (hu.comp contMDiff_snd.fst))

variable [FiniteDimensional ℝ V] [I.Boundaryless] [IsManifold I ∞ E] [IsManifold I ∞ B]
  [T2Space E] [T2Space B] [CompactSpace E] [ConnectedSpace E] [PreconnectedSpace B]

/-- A compact connected transverse surface in a product with a real interval is a
single smooth graph. The horizontal differential is tested on the original map.
The inverse of its horizontal projection parametrizes the graph globally. -/
theorem smooth_transverse_graph (φ : E → B × ℝ) (hφ : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ φ)
    (hj : Injective φ) (htrans : ∀ x, Injective (mfderiv I I (fun x => (φ x).1) x)) :
    ∃ e : E ≃ₘ⟮I, I⟯ B, (∀ x, e x = (φ x).1) ∧
      ∃ u : B → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧ range φ = {z | z.2 = u z.1} := by
  let p := fun x => (φ x).1
  let h := fun x => (φ x).2
  have hl := DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
    (I := I) (J := I) p hφ.fst htrans rfl
  obtain ⟨e₀, he₀, _, _⟩ := radial_graph hl.isLocalHomeomorph hφ.snd.continuous hj
  have hbij : Bijective p := he₀ ▸ e₀.bijective
  let e := hl.diffeomorphOfBijective hbij
  let u := h ∘ e.symm
  refine ⟨e, fun _ => rfl, u, hφ.snd.comp e.symm.contMDiff, ?_⟩
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change h x = h (e.symm (e x))
    rw [e.symm_apply_apply]
  · intro hz
    refine ⟨e.symm z.1, Prod.ext (e.apply_symm_apply _) ?_⟩
    exact hz.symm

/-- A smooth isotopy through diffeomorphisms, fixing the base coordinate, sends
the given transverse embedded surface exactly onto the constant-height torus. -/
theorem smoothly_straightens (φ : E → B × ℝ) (hφ : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ φ)
    (hj : Injective φ) (htrans : ∀ x, Injective (mfderiv I I (fun x => (φ x).1) x)) (c : ℝ) :
    ∃ J : ℝ → ((B × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (B × ℝ)),
      ContMDiff ((𝓘(ℝ, ℝ)).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun v : ℝ × (B × ℝ) => J v.1 v.2) ∧
      (∀ z, J 0 z = z) ∧ (∀ t z, (J t z).1 = z.1) ∧
      J 1 '' range φ = {z | z.2 = c} := by
  obtain ⟨_, _, u, hu, hS⟩ := smooth_transverse_graph φ hφ hj htrans
  refine ⟨smoothLevelSlide hu c, smooth_level_slide_family hu c, fun z => ?_, fun _ _ => rfl, ?_⟩
  · change (z.1, z.2 + 0 * (c - u z.1)) = z
    simp
  · rw [hS]
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      change v.2 + 1 * (c - u v.1) = c
      rw [show v.2 = u v.1 from hv]
      simp
    · intro hz
      refine ⟨(z.1, u z.1), rfl, Prod.ext rfl ?_⟩
      change u z.1 + 1 * (c - u z.1) = z.2
      rw [show z.2 = c from hz]
      simp

end RicciFlowStacksProject.RadialGraph

end
