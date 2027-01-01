import IndexTheory.DeRham.SSetImageCupPairingMap
import IndexTheory.Topology.ExteriorCollarFrontier
import DifferentialGeometry.Topology.Homology.SingularPair
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Invariance of the image-pairing signature and stability under collar shifts

Isometric bilinear forms have the same positive and negative indices. Hence the signature of
the image cup pairing of a simplicial pair is unchanged by an isomorphism of pairs, and by a
homeomorphism of topological pairs, when the relative class is pushed forward. Rescaling the
collar coordinate of an exterior collar is a homeomorphism fixing the core that carries each
truncation and its frontier onto any other, so these signatures do not depend on the
truncation parameter. Smoothness and orientation of the shift are not treated here.
-/
/-!
# Stable signature of ALE cores: the collar shift and invariance of the image pairing (E05)

Topological part of E05.

* **Collar shift.** For `a > 0` the collar rescaling `e(z, t) ↦ e(z, a t)` (the identity on the
  core `K`) is a homeomorphism of `M`. For `T, T' > 0` it carries the truncation `K_T` onto
  `K_{T'}` and its frontier onto the frontier, so it gives a homeomorphism of pairs
  `(K_T, ∂K_T) ≃ (K_{T'}, ∂K_{T'})`.
* **Invariance.** An isomorphism of simplicial pairs (in particular a homeomorphism of
  topological pairs) carrying a relative class `c` to `c'` makes the image cup pairings
  isometric, so their positive and negative inertia indices agree.

No boundary signature is defined here; the results are stated for an arbitrary relative class
`c` and its pushforward.
-/

noncomputable section

open Set CategoryTheory

universe u

namespace IndexTheory

/-! ### Signature invariance under isomorphisms of pairs -/

section Signature

open IndexTheory.DeRham DifferentialGeometry.Topology.SingularPair

/-- An isometry of bilinear forms is an isometry of the associated quadratic forms. -/
def bilinIsometryEquivToQuadratic {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] {B₁ : LinearMap.BilinForm ℝ M₁}
    {B₂ : LinearMap.BilinForm ℝ M₂} (e : LinearMap.BilinForm.IsometryEquiv B₁ B₂) :
    QuadraticMap.IsometryEquiv (LinearMap.BilinMap.toQuadraticMap B₁)
      (LinearMap.BilinMap.toQuadraticMap B₂) where
  toLinearEquiv := e.toLinearEquiv
  map_app' m := e.map_app' m m

/-- Isometric bilinear forms have the same positive index. -/
theorem sigPos_eq_of_bilinIsometryEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] {B₁ : LinearMap.BilinForm ℝ M₁}
    {B₂ : LinearMap.BilinForm ℝ M₂} (e : LinearMap.BilinForm.IsometryEquiv B₁ B₂) :
    sigPos (LinearMap.BilinMap.toQuadraticMap B₁) = sigPos (LinearMap.BilinMap.toQuadraticMap B₂) :=
  QuadraticMap.Equivalent.sigPos_eq ⟨bilinIsometryEquivToQuadratic e⟩

/-- Isometric bilinear forms have the same negative index. -/
theorem sigNeg_eq_of_bilinIsometryEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] {B₁ : LinearMap.BilinForm ℝ M₁}
    {B₂ : LinearMap.BilinForm ℝ M₂} (e : LinearMap.BilinForm.IsometryEquiv B₁ B₂) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap B₁) = sigNeg (LinearMap.BilinMap.toQuadraticMap B₂) :=
  QuadraticMap.Equivalent.sigNeg_eq ⟨bilinIsometryEquivToQuadratic e⟩

/-- **Invariance of the positive index** of the image cup pairing under an isomorphism of pairs
`e : P ≅ Q`, with the class `c` pushed forward to `e_* c`. -/
theorem sigPos_ssetImageCupPairing_iso {P Q : SSetPair.{u}} (e : P ≅ Q) (k : ℕ)
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k)) :
    sigPos (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing Q k
        (SSetPair.homologyMap e.hom (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k) c))) =
      sigPos (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing P k c)) :=
  sigPos_eq_of_bilinIsometryEquiv (ssetImageCupPairingIsometry e k c)

/-- **Invariance of the negative index** of the image cup pairing under an isomorphism of
pairs. -/
theorem sigNeg_ssetImageCupPairing_iso {P Q : SSetPair.{u}} (e : P ≅ Q) (k : ℕ)
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k)) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing Q k
        (SSetPair.homologyMap e.hom (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k) c))) =
      sigNeg (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing P k c)) :=
  sigNeg_eq_of_bilinIsometryEquiv (ssetImageCupPairingIsometry e k c)

/-- **A homeomorphism of topological pairs** `h : X ≃ₜ Y` with `h(A) = B` gives an isomorphism
of the singular pairs; its forward map is `pairMap h`. -/
def pairIsoOfHomeomorph {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (h : X ≃ₜ Y)
    (hAB : h '' A = B) : pair X A ≅ pair Y B where
  hom := pairMap (TopCat.ofHom (h : C(X, Y))) (fun x hx => by
    rw [← hAB]
    exact mem_image_of_mem h hx)
  inv := pairMap (TopCat.ofHom (h.symm : C(Y, X))) (fun y hy => by
    rw [← hAB] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    change h.symm (h x) ∈ A
    rw [h.symm_apply_apply]
    exact hx)
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = 𝟙 _
      rw [← Functor.map_comp]
      refine (congrArg TopCat.toSSet.map ?_).trans (TopCat.toSSet.map_id _)
      ext x
      exact h.symm_apply_apply _
    · change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = 𝟙 _
      rw [← Functor.map_comp]
      refine (congrArg TopCat.toSSet.map ?_).trans (TopCat.toSSet.map_id _)
      ext x
      exact h.symm_apply_apply x
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext
    · change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = 𝟙 _
      rw [← Functor.map_comp]
      refine (congrArg TopCat.toSSet.map ?_).trans (TopCat.toSSet.map_id _)
      ext x
      exact h.apply_symm_apply _
    · change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = 𝟙 _
      rw [← Functor.map_comp]
      refine (congrArg TopCat.toSSet.map ?_).trans (TopCat.toSSet.map_id _)
      ext x
      exact h.apply_symm_apply x

/-- **Topological invariance of the positive index**: a homeomorphism of pairs carrying `c` to
`h_* c` preserves the positive index of the image cup pairing. -/
theorem sigPos_ssetImageCupPairing_homeomorph {X Y : TopCat.{u}} {A : Set X} {B : Set Y}
    (h : X ≃ₜ Y) (hAB : h '' A = B) (k : ℕ)
    (c : (pair X A).homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k)) :
    sigPos (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing (pair Y B) k
        (SSetPair.homologyMap (pairIsoOfHomeomorph h hAB).hom (ModuleCat.of ℝ (ULift.{u} ℝ))
          (2 * k) c))) =
      sigPos (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing (pair X A) k c)) :=
  sigPos_ssetImageCupPairing_iso (pairIsoOfHomeomorph h hAB) k c

/-- **Topological invariance of the negative index.** -/
theorem sigNeg_ssetImageCupPairing_homeomorph {X Y : TopCat.{u}} {A : Set X} {B : Set Y}
    (h : X ≃ₜ Y) (hAB : h '' A = B) (k : ℕ)
    (c : (pair X A).homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k)) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing (pair Y B) k
        (SSetPair.homologyMap (pairIsoOfHomeomorph h hAB).hom (ModuleCat.of ℝ (ULift.{u} ℝ))
          (2 * k) c))) =
      sigNeg (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing (pair X A) k c)) :=
  sigNeg_ssetImageCupPairing_iso (pairIsoOfHomeomorph h hAB) k c

end Signature

/-! ### The collar shift -/

section CollarShift

variable {L : Type*} {M : Type u} [TopologicalSpace L] [TopologicalSpace M] {K : Set M}
  (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))

/-- The collar rescaling `(z, t) ↦ (z, a t)` of `L × [0, ∞)`. -/
def collarScaleCoord (a : ℝ) (ha : 0 < a) (q : L × Ici (0 : ℝ)) : L × Ici (0 : ℝ) :=
  (q.1, ⟨a * q.2.val, mul_nonneg ha.le q.2.property⟩)

omit [TopologicalSpace L] in
private theorem collarScaleCoord_comp {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a * b = c) (q : L × Ici (0 : ℝ)) :
    collarScaleCoord a ha (collarScaleCoord b hb q) = collarScaleCoord c hc q := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change a * (b * q.2.val) = c * q.2.val
  rw [← habc, mul_assoc]

private theorem continuous_collarScaleCoord (a : ℝ) (ha : 0 < a) :
    Continuous (collarScaleCoord (L := L) a ha) :=
  continuous_fst.prodMk ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

open Classical in
/-- **The collar rescaling of `M`**: `e(z, t) ↦ e(z, a t)` on the collar, the identity on the
interior of the core. -/
def collarScale (a : ℝ) (ha : 0 < a) (x : M) : M :=
  if hx : x ∈ (interior K)ᶜ then (e (collarScaleCoord a ha (e.symm ⟨x, hx⟩)) : M) else x

theorem collarScale_apply_collar (a : ℝ) (ha : 0 < a) (q : L × Ici (0 : ℝ)) :
    collarScale e a ha (e q : M) = e (collarScaleCoord a ha q) := by
  unfold collarScale
  simp only [Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta, Homeomorph.symm_apply_apply]

private theorem collarScale_of_mem_interior (a : ℝ) (ha : 0 < a) {x : M} (hx : x ∈ interior K) :
    collarScale e a ha x = x := by
  unfold collarScale
  simp only [mem_compl_iff, hx, not_true_eq_false, ↓reduceDIte]

/-- The collar rescaling is the identity on the core `K`. -/
theorem collarScale_of_mem_core
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (a : ℝ) (ha : 0 < a) {x : M} (hx : x ∈ K) : collarScale e a ha x = x := by
  by_cases hi : x ∈ interior K
  · exact collarScale_of_mem_interior e a ha hi
  · obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
    have hxq : (e q : M) = x := congrArg Subtype.val hq
    subst hxq
    have h0 := hzero (e q) hx
    rw [e.symm_apply_apply] at h0
    have hc : collarScaleCoord a ha q = q := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change a * q.2.val = q.2.val
      rw [h0, mul_zero]
    rw [collarScale_apply_collar, hc]

private theorem collarScale_comp {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a * b = c) (x : M) :
    collarScale e a ha (collarScale e b hb x) = collarScale e c hc x := by
  by_cases hi : x ∈ interior K
  · rw [collarScale_of_mem_interior e b hb hi, collarScale_of_mem_interior e a ha hi,
      collarScale_of_mem_interior e c hc hi]
  · obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
    have hxq : (e q : M) = x := congrArg Subtype.val hq
    subst hxq
    rw [collarScale_apply_collar, collarScale_apply_collar, collarScale_apply_collar,
      collarScaleCoord_comp ha hb hc habc]

private theorem continuous_collarScale (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (a : ℝ) (ha : 0 < a) : Continuous (collarScale e a ha) := by
  have h1 : ContinuousOn (collarScale e a ha) K :=
    continuousOn_id.congr (fun x hx => collarScale_of_mem_core e hzero a ha hx)
  have h2 : ContinuousOn (collarScale e a ha) (interior K)ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hr : (interior K)ᶜ.domRestrict (collarScale e a ha) =
        fun y => (e (collarScaleCoord a ha (e.symm y)) : M) := by
      funext y
      have h := collarScale_apply_collar e a ha (e.symm y)
      rw [e.apply_symm_apply] at h
      exact h
    rw [hr]
    exact continuous_subtype_val.comp
      (e.continuous.comp ((continuous_collarScaleCoord a ha).comp e.symm.continuous))
  have hu : K ∪ (interior K)ᶜ = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ interior K
    · exact Or.inl (interior_subset hx)
    · exact Or.inr hx
  have h := h1.union_of_isClosed h2 hK isOpen_interior.isClosed_compl
  rw [hu, continuousOn_univ] at h
  exact h

/-- **The collar rescaling homeomorphism** of `M` (inverse: rescaling by `a⁻¹`). -/
def collarScaleHomeomorph (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (a : ℝ) (ha : 0 < a) : M ≃ₜ M where
  toFun := collarScale e a ha
  invFun := collarScale e a⁻¹ (inv_pos.mpr ha)
  left_inv x := by
    rw [collarScale_comp e (inv_pos.mpr ha) ha one_pos (inv_mul_cancel₀ ha.ne')]
    by_cases hi : x ∈ interior K
    · exact collarScale_of_mem_interior e 1 one_pos hi
    · obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
      have hxq : (e q : M) = x := congrArg Subtype.val hq
      subst hxq
      rw [collarScale_apply_collar]
      congr 2
      exact Prod.ext rfl (Subtype.ext (one_mul _))
  right_inv x := by
    rw [collarScale_comp e ha (inv_pos.mpr ha) one_pos (mul_inv_cancel₀ ha.ne')]
    by_cases hi : x ∈ interior K
    · exact collarScale_of_mem_interior e 1 one_pos hi
    · obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
      have hxq : (e q : M) = x := congrArg Subtype.val hq
      subst hxq
      rw [collarScale_apply_collar]
      congr 2
      exact Prod.ext rfl (Subtype.ext (one_mul _))
  continuous_toFun := continuous_collarScale e hK hzero a ha
  continuous_invFun := continuous_collarScale e hK hzero a⁻¹ (inv_pos.mpr ha)

private theorem mem_truncation_collar_iff {q : L × Ici (0 : ℝ)} (hq : (e q : M) ∉ K) (S : ℝ) :
    (e q : M) ∈ exteriorCollarTruncation e S ↔ q.2.val ≤ S := by
  unfold exteriorCollarTruncation
  constructor
  · rintro (h | ⟨q', hq', heq⟩)
    · exact absurd h hq
    · have hqq : q' = q := e.injective (Subtype.ext heq)
      rw [← hqq]
      exact hq'
  · intro h
    exact Or.inr ⟨q, h, rfl⟩

private theorem collarScale_mem_truncation_iff
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (a : ℝ) (ha : 0 < a) (S : ℝ) (x : M) :
    collarScale e a ha x ∈ exteriorCollarTruncation e (a * S) ↔
      x ∈ exteriorCollarTruncation e S := by
  by_cases hxK : x ∈ K
  · rw [collarScale_of_mem_core e hzero a ha hxK]
    exact ⟨fun _ => subset_exteriorCollarTruncation e S hxK,
      fun _ => subset_exteriorCollarTruncation e _ hxK⟩
  · have hi : x ∈ (interior K)ᶜ := fun h => hxK (interior_subset h)
    obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
    have hxq : (e q : M) = x := congrArg Subtype.val hq
    subst hxq
    have hK' : (e (collarScaleCoord a ha q) : M) ∉ K := by
      intro h
      have h0 := hzero _ h
      rw [e.symm_apply_apply] at h0
      have h0' : a * q.2.val = 0 := h0
      have hq0 : q.2.val = 0 := by
        rcases mul_eq_zero.mp h0' with h1 | h1
        · exact absurd h1 ha.ne'
        · exact h1
      apply hxK
      have hc : collarScaleCoord a ha q = q := by
        refine Prod.ext rfl (Subtype.ext ?_)
        change a * q.2.val = q.2.val
        rw [hq0, mul_zero]
      rw [hc] at h
      exact h
    rw [collarScale_apply_collar, mem_truncation_collar_iff e hK',
      mem_truncation_collar_iff e hxK]
    change a * q.2.val ≤ a * S ↔ q.2.val ≤ S
    exact ⟨fun h => le_of_mul_le_mul_left h ha, fun h => mul_le_mul_of_nonneg_left h ha.le⟩

/-- **Collar shift of truncations.** For `T, T' > 0` the rescaling by `T'/T` carries `K_T`
onto `K_{T'}` and `∂K_T` onto `∂K_{T'}`, and it is the identity on the core `K`. -/
theorem collarScaleHomeomorph_truncation (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    collarScaleHomeomorph e hK hzero (T' / T) (div_pos hT' hT) '' exteriorCollarTruncation e T =
        exteriorCollarTruncation e T' ∧
      collarScaleHomeomorph e hK hzero (T' / T) (div_pos hT' hT) ''
          frontier (exteriorCollarTruncation e T) = frontier (exteriorCollarTruncation e T') ∧
      ∀ x ∈ K, collarScaleHomeomorph e hK hzero (T' / T) (div_pos hT' hT) x = x := by
  have himage : collarScaleHomeomorph e hK hzero (T' / T) (div_pos hT' hT) ''
      exteriorCollarTruncation e T = exteriorCollarTruncation e T' := by
    have hTT : T' / T * T = T' := div_mul_cancel₀ T' hT.ne'
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hm := (collarScale_mem_truncation_iff e hzero (T' / T) (div_pos hT' hT) T x).mpr hx
      rw [hTT] at hm
      exact hm
    · intro hy
      refine ⟨(collarScaleHomeomorph e hK hzero (T' / T) (div_pos hT' hT)).symm y, ?_,
        (collarScaleHomeomorph e hK hzero (T' / T) (div_pos hT' hT)).apply_symm_apply y⟩
      rw [← collarScale_mem_truncation_iff e hzero (T' / T) (div_pos hT' hT) T, hTT]
      have hh := (collarScaleHomeomorph e hK hzero (T' / T) (div_pos hT' hT)).apply_symm_apply y
      change collarScale e (T' / T) (div_pos hT' hT)
        ((collarScaleHomeomorph e hK hzero (T' / T) (div_pos hT' hT)).symm y) = y at hh
      rw [hh]
      exact hy
  refine ⟨himage, ?_, fun x hx => collarScale_of_mem_core e hzero _ _ hx⟩
  rw [Homeomorph.image_frontier, himage]

/-- **The collar shift as a homeomorphism of truncations** `K_T ≃ₜ K_{T'}`. -/
def truncationShift (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    exteriorCollarTruncation e T ≃ₜ exteriorCollarTruncation e T' :=
  ((collarScaleHomeomorph e hK hzero (T' / T) (div_pos hT' hT)).image
    (exteriorCollarTruncation e T)).trans
    (Homeomorph.setCongr (collarScaleHomeomorph_truncation e hK hzero hT hT').1)

/-- The truncation shift is the collar rescaling. -/
theorem truncationShift_apply (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (x : exteriorCollarTruncation e T) :
    (truncationShift e hK hzero hT hT' x : M) = collarScale e (T' / T) (div_pos hT' hT) x :=
  rfl

/-- The boundary `∂K_T = frontier K_T`, as a subset of the space `K_T`. -/
def truncationBoundary (T : ℝ) : Set (TopCat.of (exteriorCollarTruncation e T)) :=
  {x : exteriorCollarTruncation e T | (x : M) ∈ frontier (exteriorCollarTruncation e T)}

/-- **The truncation shift is a homeomorphism of pairs** `(K_T, ∂K_T) ≃ (K_{T'}, ∂K_{T'})`. -/
theorem truncationShift_image_boundary (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    truncationShift e hK hzero hT hT' '' truncationBoundary e T = truncationBoundary e T' := by
  have hfr := (collarScaleHomeomorph_truncation e hK hzero hT hT').2.1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (truncationShift e hK hzero hT hT' x : M) ∈ frontier (exteriorCollarTruncation e T')
    rw [← hfr]
    exact ⟨x, hx, rfl⟩
  · intro hy
    have hy' : (y : M) ∈ frontier (exteriorCollarTruncation e T') := hy
    rw [← hfr] at hy'
    obtain ⟨x0, hx0, hx0y⟩ := hy'
    have hmem : x0 ∈ exteriorCollarTruncation e T :=
      (isClosed_exteriorCollarTruncation hK e hzero hT.le).frontier_subset hx0
    exact ⟨⟨x0, hmem⟩, hx0, Subtype.ext hx0y⟩

open IndexTheory.DeRham DifferentialGeometry.Topology.SingularPair in
/-- **Stability of the positive index under the collar shift.** For any relative class `c` of
`(K_T, ∂K_T)` in degree `2k`, the image cup pairing of `(K_{T'}, ∂K_{T'})` against the
pushed-forward class has the same positive index. -/
theorem sigPos_truncation_shift (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (k : ℕ)
    (c : (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)).homology
      (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k)) :
    sigPos (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
        (pair (TopCat.of (exteriorCollarTruncation e T')) (truncationBoundary e T')) k
        (SSetPair.homologyMap (pairIsoOfHomeomorph (truncationShift e hK hzero hT hT')
          (truncationShift_image_boundary e hK hzero hT hT')).hom
          (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k) c))) =
      sigPos (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
        (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)) k c)) :=
  sigPos_ssetImageCupPairing_homeomorph _ _ k c

open IndexTheory.DeRham DifferentialGeometry.Topology.SingularPair in
/-- **Stability of the negative index under the collar shift.** -/
theorem sigNeg_truncation_shift (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (k : ℕ)
    (c : (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)).homology
      (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k)) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
        (pair (TopCat.of (exteriorCollarTruncation e T')) (truncationBoundary e T')) k
        (SSetPair.homologyMap (pairIsoOfHomeomorph (truncationShift e hK hzero hT hT')
          (truncationShift_image_boundary e hK hzero hT hT')).hom
          (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k) c))) =
      sigNeg (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
        (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)) k c)) :=
  sigNeg_ssetImageCupPairing_homeomorph _ _ k c

end CollarShift

end IndexTheory
