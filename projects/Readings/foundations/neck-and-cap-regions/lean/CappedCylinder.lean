/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Topology.Homeomorph.SphereExtension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Restore a neck joining two capped children

The theorem restore takes homeomorphisms of the two children to the round
three-sphere, the conclusion of Brown's bicollared sphere theorem on each
marked sphere, and a decomposition of the parent into the two exteriors and
the neck. It constructs a homeomorphism of the parent to the round sphere.
The attaching maps are recovered from the overlaps. We use Yuan Liao's
radial extension in DifferentialGeometry to match them.

The bicollar theorem, the origin of the pieces from surgery, and the
induction over the record are separate arguments in the book.
-/

open Metric Set Topology
noncomputable section
namespace RicciFlow.Topology.CappedCylinder

variable {E : Type*} [NormedAddCommGroup E]
variable {X : Type*} [TopologicalSpace X]

abbrev D (V : Type*) [NormedAddCommGroup V] := closedBall (0 : V) 1
abbrev S (V : Type*) [NormedAddCommGroup V] := sphere (0 : V) 1
abbrev Faces (V : Type*) [NormedAddCommGroup V] := D V × S ℝ
abbrev Wall (V : Type*) [NormedAddCommGroup V] := S V × D ℝ

def inc {V : Type*} [NormedAddCommGroup V] (u : S V) : D V :=
  ⟨u.val, sphere_subset_closedBall u.property⟩

abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev R4 := EuclideanSpace ℝ (Fin 4)

def BallPair (B T : Set X) : Prop :=
  ∃ e : D R3 ≃ₜ B, ∀ v, (e v).val ∈ T ↔ ‖v.val‖ = 1

def BothSides (T : Set X) : Prop :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ Tᶜ = U ∪ V ∧
    IsConnected U ∧ IsConnected V ∧ BallPair Uᶜ T ∧ BallPair Vᶜ T

-- BEGIN READER fills
theorem fills {A T U : Set X} (hA : IsOpen A) (closed : IsClosed (A ∪ T))
    (ne : A.Nonempty) (hU : IsConnected U) (incl : A ⊆ U) (miss : U ⊆ Tᶜ) : A = U := by
  have cover : U ⊆ A ∪ (A ∪ T)ᶜ := by
    intro x hx
    by_cases hx' : x ∈ A
    · exact Or.inl hx'
    · exact Or.inr (fun h => Or.elim h hx' (miss hx))
  have dis : Disjoint A (A ∪ T)ᶜ :=
    disjoint_left.mpr fun _ ha h => h (Or.inl ha)
  rcases hU.isPreconnected.subset_or_subset hA closed.isOpen_compl dis cover with h | h
  · exact incl.antisymm h
  · obtain ⟨x, hx⟩ := ne
    exact False.elim (h (incl hx) (Or.inl hx))
-- END READER fills

-- BEGIN READER exterior
theorem exterior {A T : Set X} (hA : IsOpen A) (conn : IsConnected A)
    (closed : IsClosed (A ∪ T)) (miss : A ⊆ Tᶜ) (sides : BothSides T) :
    BallPair Aᶜ T := by
  obtain ⟨U, V, ou, ov, dis, eq, cu, cv, bu, bv⟩ := sides
  rw [eq] at miss
  rcases conn.isPreconnected.subset_or_subset ou ov dis miss with h | h
  · have m : U ⊆ Tᶜ := by rw [eq]; exact subset_union_left
    rwa [fills hA closed conn.nonempty cu h m]
  · have m : V ⊆ Tᶜ := by rw [eq]; exact subset_union_right
    rwa [fills hA closed conn.nonempty cv h m]
-- END READER exterior

-- BEGIN READER transport
theorem transport {Y : Type*} [TopologicalSpace Y] {B T : Set Y} {C K : Set X}
    (e : B ≃ₜ C) (hit : ∀ v : B, (e v).val ∈ K ↔ v.val ∈ T)
    (pair : BallPair B T) : BallPair C K := by
  obtain ⟨h, boundary⟩ := pair
  exact ⟨h.trans e, fun v => (hit _).trans (boundary v)⟩
-- END READER transport

-- BEGIN READER two
theorem two {Y : Type*} [TopologicalSpace Y] (g : Y × S ℝ → X)
    (c : ∀ z, Continuous fun y => g (y, z)) : Continuous g := by
  have : Finite (S ℝ) := (show (sphere (0 : ℝ) 1).Finite by
    rw [Real.sphere_eq_pair 0 zero_le_one]
    exact (Set.finite_singleton _).insert _).to_subtype
  apply continuous_iff_continuousAt.mpr
  intro p
  apply ((c p.2).comp continuous_fst).continuousAt.congr
  have near : Prod.snd ⁻¹' {p.2} ∈ 𝓝 p :=
    ((isOpen_discrete {p.2}).preimage continuous_snd).mem_nhds rfl
  filter_upwards [near] with q h
  have e : q.2 = p.2 := h
  exact congrArg g (Prod.ext rfl e.symm)
-- END READER two

-- BEGIN READER matching
theorem matching {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space X]
    {s t : Y → X} (cs : Continuous s) (ct : Continuous t)
    (is : Function.Injective s) (it : Function.Injective t) (eq : range s = range t) :
    ∃ f : Y ≃ₜ Y, ∀ u, s (f u) = t u := by
  let h := (cs.isClosedEmbedding is).isEmbedding.toHomeomorph
  let k := (ct.isClosedEmbedding it).isEmbedding.toHomeomorph
  let d := k.trans (Homeomorph.setCongr eq.symm)
  refine ⟨d.trans h.symm, fun u => ?_⟩
  exact congrArg Subtype.val (h.apply_symm_apply (d u))
-- END READER matching

def flat (p : Faces E) : S (E × ℝ) :=
  ⟨(p.1.val, p.2.val), by
    rw [mem_sphere_zero_iff_norm, Prod.norm_mk, mem_sphere_zero_iff_norm.mp p.2.property]
    exact max_eq_right (mem_closedBall_zero_iff.mp p.1.property)⟩

def band (p : Wall E) : S (E × ℝ) :=
  ⟨(p.1.val, p.2.val), by
    rw [mem_sphere_zero_iff_norm, Prod.norm_mk, mem_sphere_zero_iff_norm.mp p.1.property]
    exact max_eq_left (mem_closedBall_zero_iff.mp p.2.property)⟩

abbrev Pieces (V : Type*) [NormedAddCommGroup V] := Faces V ⊕ Wall V

def shell : Pieces E → S (E × ℝ) := Sum.elim flat band

-- BEGIN READER model
theorem model : Continuous (shell (E := E)) ∧ Function.Surjective (shell (E := E)) := by
  constructor
  · have a : Continuous (flat (E := E)) := by unfold flat; fun_prop
    have b : Continuous (band (E := E)) := by unfold band; fun_prop
    exact a.sumElim b
  · rintro ⟨⟨v, t⟩, h⟩
    rw [mem_sphere_zero_iff_norm, Prod.norm_mk] at h
    obtain ⟨hv, ht⟩ := max_le_iff.mp h.le
    rcases le_total ‖v‖ ‖t‖ with h' | h'
    · rw [max_eq_right h'] at h
      exact ⟨.inl (⟨v, mem_closedBall_zero_iff.mpr hv⟩,
        ⟨t, mem_sphere_zero_iff_norm.mpr h⟩), rfl⟩
    · rw [max_eq_left h'] at h
      exact ⟨.inr (⟨v, mem_sphere_zero_iff_norm.mpr h⟩,
        ⟨t, mem_closedBall_zero_iff.mpr ht⟩), rfl⟩
-- END READER model

-- BEGIN READER descend
theorem descend {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [T2Space B] [T2Space X]
    {q : A → B} {f : A → X} (cq : Continuous q) (sq : Function.Surjective q)
    (cf : Continuous f) (sf : Function.Surjective f)
    (hf : ∀ x y, q x = q y ↔ f x = f y) :
    ∃ e : B ≃ₜ X, ∀ a, e (q a) = f a := by
  have h := IsQuotientMap.of_surjective_continuous sq cq
  have : CompactSpace B := sq.compactSpace cq
  choose r hr using sq
  let d := fun x => f (r x)
  have eq : ∀ a, d (q a) = f a := fun a => (hf _ _).mp (hr _)
  have inj : Function.Injective d := fun x y hx =>
    (hr x).symm.trans (((hf _ _).mpr hx).trans (hr y))
  have sur : Function.Surjective d := by
    intro x
    obtain ⟨a, rfl⟩ := sf x
    exact ⟨q a, eq a⟩
  have cd : Continuous d := by
    apply h.continuous_iff.mpr
    rwa [show d ∘ q = f from funext eq]
  let b := Equiv.ofBijective d ⟨inj, sur⟩
  exact ⟨(show Continuous b from cd).homeoOfEquivCompactToT2, eq⟩
-- END READER descend

variable {a : Faces E → X} {b : Wall E → X}

-- BEGIN READER rim
omit [TopologicalSpace X] in
theorem rim (ib : Function.Injective b)
    (seam : ∀ (u : S E) (z : S ℝ), a (inc u, z) = b (u, inc z))
    (contact : ∀ p q, a p = b q → ‖p.1.val‖ = 1)
    (p : Faces E) (q : Wall E) : flat p = band q ↔ a p = b q := by
  rcases p with ⟨v, z⟩
  rcases q with ⟨u, t⟩
  constructor
  · intro h
    have d : (v.val, z.val) = (u.val, t.val) := congrArg Subtype.val h
    have e : v = inc u := Subtype.ext (congrArg Prod.fst d)
    have l : t = inc z := Subtype.ext (congrArg Prod.snd d.symm)
    rw [e, l, seam]
  · intro h
    let w : S E := ⟨v.val, mem_sphere_zero_iff_norm.mpr (contact _ _ h)⟩
    have hw : inc w = v := rfl
    have eq := seam w z
    rw [hw] at eq
    rw [← ib (eq.symm.trans h)]
    rfl
-- END READER rim

-- BEGIN READER glue
theorem glue [ProperSpace E] [T2Space X]
    (ca : Continuous a) (ia : Function.Injective a)
    (cb : Continuous b) (ib : Function.Injective b)
    (seam : ∀ (u : S E) (z : S ℝ), a (inc u, z) = b (u, inc z))
    (contact : ∀ p q, a p = b q → ‖p.1.val‖ = 1)
    (cover : ∀ x, x ∈ range a ∪ range b) :
    ∃ e : S (E × ℝ) ≃ₜ X, (∀ p, e (flat p) = a p) ∧ ∀ q, e (band q) = b q := by
  have sf : Function.Surjective (Sum.elim a b) := by
    intro x
    rcases cover x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨.inl p, rfl⟩
    · exact ⟨.inr q, rfl⟩
  have fi : Function.Injective (flat (E := E)) := by
    intro p q h
    have d := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst d)) (Subtype.ext (congrArg Prod.snd d))
  have bi : Function.Injective (band (E := E)) := by
    intro p q h
    have d := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst d)) (Subtype.ext (congrArg Prod.snd d))
  have hf : ∀ x y, shell x = shell y ↔ Sum.elim a b x = Sum.elim a b y := by
    rintro (x|x) (y|y)
    · exact fi.eq_iff.trans ia.eq_iff.symm
    · exact rim ib seam contact x y
    · exact eq_comm.trans ((rim ib seam contact y x).trans eq_comm)
    · exact bi.eq_iff.trans ib.eq_iff.symm
  obtain ⟨e, eq⟩ := descend model.1 model.2 (ca.sumElim cb) sf hf
  exact ⟨e, fun p => eq (.inl p), fun q => eq (.inr q)⟩
-- END READER glue

open DifferentialGeometry.Topology

variable [NormedSpace ℝ E]

def adjust (f : S ℝ → S E ≃ₜ S E) (p : Faces E) : Faces E :=
  (closedBallHomeomorphExtension (f p.2) p.1, p.2)

-- BEGIN READER ends
theorem ends (f : S ℝ → S E ≃ₜ S E) :
    Continuous (adjust f) ∧ Function.Bijective (adjust f) := by
  constructor
  · apply two
    intro z
    exact (closedBallHomeomorphExtension (f z)).continuous.prodMk continuous_const
  · constructor
    · rintro ⟨v, z⟩ ⟨w, t⟩ h
      have eq : z = t := congrArg Prod.snd h
      subst t
      exact Prod.ext ((closedBallHomeomorphExtension (f z)).injective
        (congrArg Prod.fst h)) rfl
    · rintro ⟨v, z⟩
      exact ⟨((closedBallHomeomorphExtension (f z)).symm v, z),
        Prod.ext ((closedBallHomeomorphExtension (f z)).apply_symm_apply v) rfl⟩
-- END READER ends

-- BEGIN READER twisted
theorem twisted [ProperSpace E] [T2Space X]
    (ca : Continuous a) (ia : Function.Injective a)
    (cb : Continuous b) (ib : Function.Injective b)
    (f : S ℝ → S E ≃ₜ S E)
    (seam : ∀ (u : S E) (z : S ℝ), a (inc (f z u), z) = b (u, inc z))
    (contact : ∀ p q, a p = b q → ‖p.1.val‖ = 1)
    (cover : ∀ x, x ∈ range a ∪ range b) :
    ∃ e : S (E × ℝ) ≃ₜ X, (∀ p, e (flat p) = a (adjust f p)) ∧
      ∀ q, e (band q) = b q := by
  apply glue (ca.comp (ends f).1) (ia.comp (ends f).2.1) cb ib
  · intro u z
    have h : closedBallHomeomorphExtension (f z) (inc u) = inc (f z u) :=
      closedBallHomeomorphExtension_apply_sphere _ _
    simp only [Function.comp_apply, adjust, h, seam]
  · intro p q h
    exact (norm_sphereRadialHomeomorph (f p.2) p.1.val).symm.trans (contact _ _ h)
  · intro x
    rcases cover x with ⟨p, rfl⟩ | h
    · obtain ⟨p, rfl⟩ := (ends f).2.2 p
      exact Or.inl ⟨p, rfl⟩
    · exact Or.inr h
-- END READER twisted

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

-- BEGIN READER away
theorem away (h : E ≃L[ℝ] F) (x : S E) : ‖h x.val‖ ≠ 0 := by
  have v := mem_sphere_zero_iff_norm.mp x.property
  intro hz
  have e := h.injective ((norm_eq_zero.mp hz).trans (map_zero h).symm)
  rw [e, norm_zero] at v
  exact zero_ne_one v
-- END READER away

def ray (h : E ≃L[ℝ] F) (x : S E) : S F :=
  ⟨‖h x.val‖⁻¹ • h x.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (away h x)]⟩

-- BEGIN READER back
theorem back (h : E ≃L[ℝ] F) (x : S E) : ray h.symm (ray h x) = x := by
  apply Subtype.ext
  simp only [ray, map_smul, h.symm_apply_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    mem_sphere_zero_iff_norm.mp x.property, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ (away h x), one_smul]
-- END READER back

-- BEGIN READER continuous_ray
theorem continuous_ray (h : E ≃L[ℝ] F) : Continuous (ray h) := by
  have c := h.continuous.comp (continuous_subtype_val (p := (· ∈ sphere (0 : E) 1)))
  exact ((c.norm.inv₀ (away h)).smul c).subtype_mk _
-- END READER continuous_ray

def roundSphere (h : E ≃L[ℝ] F) : S E ≃ₜ S F where
  toFun := ray h
  invFun := ray h.symm
  left_inv := back h
  right_inv := back h.symm
  continuous_toFun := continuous_ray h
  continuous_invFun := continuous_ray h.symm

-- BEGIN READER reconstruction
theorem reconstruction [T2Space X] {m : Faces R3 → X} {n : Wall R3 → X}
    (cm : Continuous m) (im : Function.Injective m)
    (cn : Continuous n) (i : Function.Injective n)
    (f : S ℝ → S R3 ≃ₜ S R3)
    (seam : ∀ (u : S R3) (z : S ℝ), m (inc (f z u), z) = n (u, inc z))
    (contact : ∀ p q, m p = n q → ‖p.1.val‖ = 1)
    (cover : ∀ x, x ∈ range m ∪ range n) :
    Nonempty (X ≃ₜ S R4) := by
  obtain ⟨e, _⟩ := twisted cm im cn i f seam contact cover
  obtain ⟨h⟩ : Nonempty ((R3 × ℝ) ≃L[ℝ] R4) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      simp [Module.finrank_prod, R3, R4, finrank_euclideanSpace])
  exact ⟨e.symm.trans (roundSphere h)⟩
-- END READER reconstruction

-- BEGIN READER move
theorem move {A T : Set X} (e : X ≃ₜ S R4) (hA : IsOpen A) (conn : IsConnected A)
    (closed : IsClosed (A ∪ T)) (miss : A ⊆ Tᶜ) (sides : BothSides (e '' T)) :
    BallPair Aᶜ T := by
  have cl : IsClosed (e '' A ∪ e '' T) := by
    rw [← image_union]
    exact e.isClosedMap _ closed
  have off : e '' A ⊆ (e '' T)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact miss hx ((e.injective.mem_set_image).mp h)
  have h := exterior (e.isOpenMap _ hA) (conn.image e e.continuous.continuousOn) cl off sides
  let f : ↥(Aᶜ) ≃ₜ ↥((e '' A)ᶜ) :=
    e.subtype (fun _ => not_congr e.injective.mem_set_image.symm)
  apply transport f.symm _ h
  intro v
  obtain ⟨v, rfl⟩ := f.surjective v
  rw [f.symm_apply_apply]
  exact e.injective.mem_set_image.symm
-- END READER move

-- BEGIN READER faces
theorem faces {C : S ℝ → Set X} {K : Set X}
    (pair : ∀ z, BallPair (C z) K)
    (sep : ∀ z w, z ≠ w → Disjoint (C z) (C w)) :
    ∃ m : Faces R3 → X, Continuous m ∧ Function.Injective m ∧
      (∀ z, range (fun v => m (v, z)) = C z) ∧ (∀ p, m p ∈ K ↔ ‖p.1.val‖ = 1) := by
  unfold BallPair at pair
  choose e he using pair
  let m : Faces R3 → X := fun p => (e p.2 p.1).val
  refine ⟨m, two _ (fun z => (e z).continuous.subtype_val), ?_, ?_, fun p => he p.2 p.1⟩
  · rintro ⟨v, z⟩ ⟨u, w⟩ h
    by_cases eq : z = w
    · subst w
      exact Prod.ext ((e z).injective (Subtype.ext h)) rfl
    · have hv : m (v, z) ∈ C z := (e z v).property
      rw [h] at hv
      exact False.elim (disjoint_left.mp (sep z w eq) hv (e w u).property)
  · intro z
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact (e z v).property
    · intro hx
      exact ⟨(e z).symm ⟨x, hx⟩, congrArg Subtype.val ((e z).apply_symm_apply _)⟩
-- END READER faces

-- BEGIN READER rings
omit [TopologicalSpace X] in
theorem rings {m : Faces R3 → X} {n : Wall R3 → X} {C : S ℝ → Set X}
    (chart : ∀ z, range (fun v => m (v, z)) = C z)
    (edge : ∀ p, m p ∈ range n ↔ ‖p.1.val‖ = 1)
    (meet : ∀ z, C z ∩ range n = range (fun u => n (u, inc z))) (z : S ℝ) :
    range (fun u => m (inc u, z)) = range (fun u => n (u, inc z)) := by
  rw [← meet, ← chart]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨⟨inc u, rfl⟩, (edge _).mpr (mem_sphere_zero_iff_norm.mp u.property)⟩
  · rintro ⟨⟨v, rfl⟩, h⟩
    have hv : ‖v.val‖ = 1 := (edge (v, z)).mp h
    let u : S R3 := ⟨v.val, mem_sphere_zero_iff_norm.mpr hv⟩
    have e : inc u = v := rfl
    exact ⟨u, congrArg (fun w => m (w, z)) e⟩
-- END READER rings

-- BEGIN READER assemble
theorem assemble [T2Space X] {C : S ℝ → Set X} {n : Wall R3 → X}
    (cn : Continuous n) (i : Function.Injective n)
    (pair : ∀ z, BallPair (C z) (range n))
    (sep : ∀ z w, z ≠ w → Disjoint (C z) (C w))
    (meet : ∀ z, C z ∩ range n = range (fun u => n (u, inc z)))
    (cover : ∀ x, (∃ z, x ∈ C z) ∨ x ∈ range n) :
    Nonempty (X ≃ₜ S R4) := by
  obtain ⟨m, cm, im, chart, edge⟩ := faces pair sep
  have maps (z : S ℝ) : ∃ f : S R3 ≃ₜ S R3, ∀ u, m (inc (f u), z) = n (u, inc z) := by
    apply matching _ _ _ _ (rings chart edge meet z)
    · unfold inc; fun_prop
    · fun_prop
    · intro x y h
      have e : inc x = inc y := congrArg Prod.fst (im h)
      exact Subtype.ext (congrArg (fun u : D R3 => u.val) e)
    · intro x y h
      exact congrArg Prod.fst (i h)
  choose f hf using maps
  apply reconstruction cm im cn i f (fun u z => hf z u)
  · exact fun p q h => (edge p).mp ⟨q, h.symm⟩
  · intro x
    rcases cover x with ⟨z, h⟩ | h
    · rw [← chart] at h
      obtain ⟨v, rfl⟩ := h
      exact Or.inl ⟨(v, z), rfl⟩
    · exact Or.inr h
-- END READER assemble

-- BEGIN READER restore
theorem restore [T2Space X] {C : S ℝ → Set X} {n : Wall R3 → X}
    {Y : S ℝ → Type*} [∀ z, TopologicalSpace (Y z)]
    (A T : ∀ z, Set (Y z)) (e : ∀ z, Y z ≃ₜ S R4)
    (ho : ∀ z, IsOpen (A z)) (conn : ∀ z, IsConnected (A z))
    (closed : ∀ z, IsClosed (A z ∪ T z)) (off : ∀ z, A z ⊆ (T z)ᶜ)
    (sides : ∀ z, BothSides (e z '' T z))
    (g : ∀ z, ↥((A z)ᶜ) ≃ₜ C z)
    (hit : ∀ z v, (g z v).val ∈ range n ↔ v.val ∈ T z)
    (cn : Continuous n) (i : Function.Injective n)
    (sep : ∀ z w, z ≠ w → Disjoint (C z) (C w))
    (meet : ∀ z, C z ∩ range n = range (fun u => n (u, inc z)))
    (cover : ∀ x, (∃ z, x ∈ C z) ∨ x ∈ range n) :
    Nonempty (X ≃ₜ S R4) := by
  apply assemble cn i _ sep meet cover
  intro z
  exact transport (g z) (hit z) (move (e z) (ho z) (conn z) (closed z) (off z) (sides z))
-- END READER restore

end RicciFlow.Topology.CappedCylinder
