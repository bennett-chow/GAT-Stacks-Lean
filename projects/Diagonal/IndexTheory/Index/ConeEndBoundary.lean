import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ZeroAugmentation
import DifferentialGeometry.Topology.Homology.RelativeOpenEmbedding
import DifferentialGeometry.Topology.Homology.CompactHomologyLocalGenerators
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linter

/-!
# The boundary of a relative fundamental class along a proper cone end

Let `X` be a Hausdorff space and `e : (0,1) × L → X` an open embedding of a cylinder on a
compact space `L`, whose closed part `e((0,3/4] × L)` is closed in `X` (the end is proper).
Put `A = e((0,1/2) × L)`. Suppose `w ∈ H_{d+1}(X, A)` is a relative fundamental class in
the local sense: it restricts to a generator of `H_{d+1}(X, X ∖ {x})` at every point
`x ∉ A` (one collar point suffices). Suppose also that `L` embeds in a real normed space on an affine hyperplane
`ℓ = 1`, and that `H_d(L)` is infinite cyclic.

Then for `d ≥ 1` the connecting image `∂w ∈ H_d(A)` is the image of a generator of
`H_d(L)` under the actual slice `y ↦ e(1/4, y)`. For `d = 0` and path-connected `L`, no
such `w` exists.

The proof maps `X` onto the closed cone on `L`, collapsing everything outside the end to
the apex. The cone is contractible, so its long exact sequence identifies its relative
homology with `H_d(L)`. The local generator at one point of the collar fixes the unit.

No manifold structure on `X`, and no orientation beyond the local generator property of
`w`, is assumed.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ConeEndBoundary
open Set Topology Filter DifferentialGeometry.Topology

section Generators
variable {G : Type*} [AddCommGroup G]

/-- If `k • y` generates an infinite cyclic group, then `k = ±1`. -/
theorem eq_one_or_neg_one_of_smul_generator {k : ℤ} {y : G}
    (h : Function.Bijective (fun z : ℤ => z • (k • y))) : k = 1 ∨ k = -1 := by
  obtain ⟨l, hl⟩ := h.2 y
  simp only at hl
  have h1 : k * l = 1 := h.1 (by
    simp only
    rw [one_smul, mul_comm, mul_smul, smul_comm l k (k • y), hl])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Zero never generates. -/
theorem not_bijective_smul_zero : ¬ Function.Bijective (fun z : ℤ => z • (0 : G)) := fun h =>
  absurd (h.1 (show (0 : ℤ) • (0 : G) = (1 : ℤ) • 0 by simp)) (by decide)

end Generators

section Convex

private theorem convex_lt {a b c s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : a < c) (hb : b < c) :
    (1 - s) * a + s * b < c := by
  rcases le_total a b with h | h <;> nlinarith

private theorem lt_convex {a b c s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : c < a) (hb : c < b) :
    c < (1 - s) * a + s * b := by
  rcases le_total a b with h | h <;> nlinarith

end Convex

section Cone
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [TopologicalSpace L]

/-- The closed cone `{s • j y : 0 ≤ s ≤ 1}` on the image of `j`. -/
private def cone (j : C(L, V)) : Set V := {x | ∃ s ∈ Icc (0 : ℝ) 1, ∃ y, x = s • j y}

private theorem smul_mem_cone (j : C(L, V)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : L) :
    s • j y ∈ cone j :=
  ⟨s, hs, y, rfl⟩

private theorem starConvex_cone (j : C(L, V)) : StarConvex ℝ 0 (cone j) := by
  rintro _ ⟨s, hs, y, rfl⟩ a b ha hb hab
  refine ⟨b * s, ⟨mul_nonneg hb hs.1, ?_⟩, y, ?_⟩
  · nlinarith [hs.1, hs.2]
  · rw [smul_zero, zero_add, smul_smul]

private theorem contractibleSpace_cone [Nonempty L] (j : C(L, V)) : ContractibleSpace (cone j) :=
  (starConvex_cone j).contractibleSpace
    ⟨0, 0, ⟨le_rfl, zero_le_one⟩, Classical.arbitrary L, (zero_smul ℝ _).symm⟩

private theorem apply_smul_of_affine {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (s : ℝ) (y : L) : ℓ (s • j y) = s := by
  rw [map_smul, hj, smul_eq_mul, mul_one]

/-- The part of the cone strictly above the apex level `ℓ = 0`. -/
private def conePos (ℓ : V →L[ℝ] ℝ) (j : C(L, V)) : Set V := {x | x ∈ cone j ∧ 0 < ℓ x}

omit [NormedSpace ℝ V] in
private theorem isEmbedding_of_injective [CompactSpace L] {j : C(L, V)} (hinj : Function.Injective j) :
    IsEmbedding j :=
  (j.continuous.isClosedEmbedding hinj).isEmbedding

private theorem normalize_eq {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1) {s : ℝ}
    (hs : 0 < s) (y : L) : (ℓ (s • j y))⁻¹ • (s • j y) = j y := by
  rw [apply_smul_of_affine hj, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

private theorem normalize_mem_range {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (x : conePos ℓ j) : (ℓ x.1)⁻¹ • x.1 ∈ range j := by
  obtain ⟨⟨s, -, y, hx⟩, hpos⟩ := x.2
  rw [hx] at hpos ⊢
  rw [apply_smul_of_affine hj] at hpos
  exact ⟨y, (normalize_eq hj hpos y).symm⟩

/-- The angular part `x ↦ j⁻¹ (x / ℓ x)` of the positive cone. -/
private def ang [CompactSpace L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) : C(conePos ℓ j, L) :=
  ⟨fun x => (isEmbedding_of_injective hinj).toHomeomorph.symm
      ⟨(ℓ x.1)⁻¹ • x.1, normalize_mem_range hj x⟩,
    (isEmbedding_of_injective hinj).toHomeomorph.symm.continuous.comp
      ((((ℓ.continuous.comp continuous_subtype_val).inv₀ (fun x => x.2.2.ne')).smul
        continuous_subtype_val).subtype_mk _)⟩

private theorem j_ang [CompactSpace L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) (x : conePos ℓ j) : j (ang hj hinj x) = (ℓ x.1)⁻¹ • x.1 := by
  have h := congrArg Subtype.val ((isEmbedding_of_injective hinj).toHomeomorph.apply_symm_apply
    ⟨(ℓ x.1)⁻¹ • x.1, normalize_mem_range hj x⟩)
  change j ((isEmbedding_of_injective hinj).toHomeomorph.symm _) = _
  simpa only [IsEmbedding.toHomeomorph_apply_coe] using h

private theorem ang_smul [CompactSpace L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) {s : ℝ} (hs : 0 < s) (y : L) (hx : s • j y ∈ conePos ℓ j) :
    ang hj hinj ⟨s • j y, hx⟩ = y :=
  hinj (by rw [j_ang hj hinj, normalize_eq hj hs y])

/-- The outer part `ℓ > 1/3` of the cone, which deformation retracts onto the base. -/
private def outer (ℓ : V →L[ℝ] ℝ) (j : C(L, V)) : Set (cone j) := {x | 1 / 3 < ℓ x.1}

/-- The base inclusion `y ↦ j y` into the outer part. -/
private def baseIncl {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1) : C(L, outer ℓ j) :=
  ⟨fun y => ⟨⟨j y, 1, ⟨zero_le_one, le_rfl⟩, y, (one_smul ℝ _).symm⟩,
      show 1 / 3 < ℓ (j y) by rw [hj]; norm_num⟩,
    (j.continuous.subtype_mk _).subtype_mk _⟩

/-- The radial retraction of the outer part onto the base. -/
private def outerRetract [CompactSpace L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) : C(outer ℓ j, L) :=
  (ang hj hinj).comp ⟨fun x => ⟨x.1.1, x.1.2, by linarith [show 1 / 3 < ℓ x.1.1 from x.2]⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private theorem outer_eq [CompactSpace L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) (x : outer ℓ j) :
    ∃ s : ℝ, 1 / 3 < s ∧ s ≤ 1 ∧ (x.1.1 : V) = s • j (outerRetract hj hinj x) := by
  obtain ⟨s, hs, y, hx⟩ := x.1.2
  have h3 : 1 / 3 < ℓ x.1.1 := x.2
  rw [hx, apply_smul_of_affine hj] at h3
  refine ⟨s, h3, hs.2, ?_⟩
  have hy : outerRetract hj hinj x = y := by
    change ang hj hinj ⟨x.1.1, _⟩ = y
    have hmem : s • j y ∈ conePos ℓ j := hx ▸ ⟨x.1.2, by linarith [show 1 / 3 < ℓ x.1.1 from x.2]⟩
    have h := ang_smul hj hinj (by linarith : (0 : ℝ) < s) y hmem
    convert h using 2
    exact Subtype.ext hx
  rw [hy, hx]

private theorem outerRetract_baseIncl [CompactSpace L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)}
    (hj : ∀ y, ℓ (j y) = 1) (hinj : Function.Injective j) :
    (outerRetract hj hinj).comp (baseIncl hj) = ContinuousMap.id L := by
  ext y
  have hmem : (1 : ℝ) • j y ∈ conePos ℓ j :=
    ⟨smul_mem_cone j ⟨zero_le_one, le_rfl⟩ y, by rw [apply_smul_of_affine hj]; norm_num⟩
  have h := ang_smul hj hinj one_pos y hmem
  change ang hj hinj ⟨j y, _⟩ = y
  convert h using 2
  exact Subtype.ext (one_smul ℝ _).symm

/-- The straight-line homotopy from the identity of the outer part to its retraction. -/
private def outerHomotopy [CompactSpace L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) :
    ContinuousMap.Homotopy (ContinuousMap.id (outer ℓ j))
      ((baseIncl hj).comp (outerRetract hj hinj)) where
  toFun q := ⟨⟨(1 - (q.1 : ℝ)) • q.2.1.1 + (q.1 : ℝ) • j (outerRetract hj hinj q.2), by
      obtain ⟨s, hs3, hs1, hx⟩ := outer_eq hj hinj q.2
      rw [hx, smul_smul, ← add_smul]
      refine smul_mem_cone j ⟨?_, ?_⟩ _
      · nlinarith [q.1.2.1, q.1.2.2]
      · nlinarith [q.1.2.1, q.1.2.2]⟩, by
      obtain ⟨s, hs3, hs1, hx⟩ := outer_eq hj hinj q.2
      change 1 / 3 < ℓ ((1 - (q.1 : ℝ)) • q.2.1.1 + (q.1 : ℝ) • j (outerRetract hj hinj q.2))
      rw [hx, smul_smul, ← add_smul, apply_smul_of_affine hj]
      have h := lt_convex q.1.2.1 q.1.2.2 hs3 (show (1 : ℝ) / 3 < 1 by norm_num)
      linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (j.continuous.comp ((outerRetract hj hinj).continuous.comp continuous_snd)))
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    simp [baseIncl]

/-- The retraction is injective on homology. -/
private theorem outerRetract_injective [CompactSpace L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)}
    (hj : ∀ y, ℓ (j y) = 1) (hinj : Function.Injective j) (n : ℕ) :
    Function.Injective (integralSingularHomologyMap n (outerRetract hj hinj)) := by
  have h : (integralSingularHomologyMap n (baseIncl hj)).comp
      (integralSingularHomologyMap n (outerRetract hj hinj)) = LinearMap.id := by
    rw [← integralSingularHomologyMap_comp,
      ← integralSingularHomologyMap_homotopic n ⟨outerHomotopy hj hinj⟩, integralSingularHomologyMap_id]
  intro a b hab
  have := congrArg (integralSingularHomologyMap n (baseIncl hj)) hab
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, h] at this
  exact this

private theorem outerRetract_comp_baseIncl_homology [CompactSpace L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)}
    (hj : ∀ y, ℓ (j y) = 1) (hinj : Function.Injective j) (n : ℕ) (c : integralSingularHomology n L) :
    integralSingularHomologyMap n (outerRetract hj hinj) (integralSingularHomologyMap n (baseIncl hj) c) = c := by
  rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, outerRetract_baseIncl,
    integralSingularHomologyMap_id, LinearMap.id_apply]

end Cone

section End
variable {X : Type} [TopologicalSpace X] {L : Type} [TopologicalSpace L]

/-- The part `e((0,δ) × L)` of the end. -/
def endSet (e : C(Ioo (0 : ℝ) 1 × L, X)) (δ : ℝ) : Set X := e '' {p | (p.1 : ℝ) < δ}

/-- The quarter-radius slice `y ↦ e(1/4, y)` of the end, inside `e((0,1/2) × L)`. -/
def slice (e : C(Ioo (0 : ℝ) 1 × L, X)) : C(L, endSet e (1 / 2)) :=
  ⟨fun y => ⟨e (⟨1 / 4, by norm_num, by norm_num⟩, y), ⟨_, show (1 / 4 : ℝ) < 1 / 2 by norm_num, rfl⟩⟩,
    (e.continuous.comp (Continuous.prodMk continuous_const continuous_id :
      Continuous fun y : L => ((⟨1 / 4, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1), y))).subtype_mk _⟩

private theorem mem_range_of_mem_endSet (e : C(Ioo (0 : ℝ) 1 × L, X)) {δ : ℝ} {x : X}
    (hx : x ∈ endSet e δ) : x ∈ range e := by
  obtain ⟨p, -, rfl⟩ := hx
  exact ⟨p, rfl⟩

/-- The cylinder coordinates of a point in the image of the end. -/
private def coord (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) : C(range e, Ioo (0 : ℝ) 1 × L) :=
  ⟨he.isEmbedding.toHomeomorph.symm, he.isEmbedding.toHomeomorph.symm.continuous⟩

private theorem coord_apply (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) (p : Ioo (0 : ℝ) 1 × L) :
    coord e he ⟨e p, p, rfl⟩ = p :=
  IsEmbedding.toHomeomorph_symm_apply he.isEmbedding p

private theorem e_coord (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) (x : range e) :
    e (coord e he x) = x := by
  obtain ⟨_, p, rfl⟩ := x
  rw [coord_apply]

/-- The projection of `e((0,1/2) × L)` to `L`. -/
private def endProj (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) : C(endSet e (1 / 2), L) :=
  ⟨fun x => (coord e he ⟨x.1, mem_range_of_mem_endSet e x.2⟩).2,
    continuous_snd.comp ((coord e he).continuous.comp
      (continuous_subtype_val.subtype_mk _))⟩

private theorem endProj_comp_slice (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) :
    (endProj e he).comp (slice e) = ContinuousMap.id L := by
  ext y
  exact congrArg Prod.snd (coord_apply e he _)

private theorem coord_lt (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) (x : endSet e (1 / 2)) :
    ((coord e he ⟨x.1, mem_range_of_mem_endSet e x.2⟩).1 : ℝ) < 1 / 2 := by
  obtain ⟨_, p, hp, rfl⟩ := x
  simp only [coord_apply]
  exact hp

/-- The radial homotopy from the identity of `e((0,1/2) × L)` to slice after projection. -/
private def endHomotopy (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) :
    ContinuousMap.Homotopy (ContinuousMap.id (endSet e (1 / 2))) ((slice e).comp (endProj e he)) where
  toFun q :=
    let c := coord e he ⟨q.2.1, mem_range_of_mem_endSet e q.2.2⟩
    have hc0 : 0 < (c.1 : ℝ) := c.1.2.1
    have hc2 : (c.1 : ℝ) < 1 / 2 := coord_lt e he q.2
    ⟨e (⟨(1 - (q.1 : ℝ)) * c.1 + (q.1 : ℝ) * (1 / 4),
        lt_convex q.1.2.1 q.1.2.2 hc0 (by norm_num),
        convex_lt q.1.2.1 q.1.2.2 (by linarith) (by norm_num)⟩, c.2),
      ⟨_, show (1 - (q.1 : ℝ)) * c.1 + (q.1 : ℝ) * (1 / 4) < 1 / 2 from
        convex_lt q.1.2.1 q.1.2.2 hc2 (by norm_num), rfl⟩⟩
  continuous_toFun := by
    have hc : Continuous fun q : unitInterval × endSet e (1 / 2) =>
        coord e he ⟨q.2.1, mem_range_of_mem_endSet e q.2.2⟩ :=
      (coord e he).continuous.comp ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    refine Continuous.subtype_mk (e.continuous.comp (Continuous.prodMk ?_ (continuous_snd.comp hc))) _
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_fst.comp hc))).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  map_zero_left x := by
    apply Subtype.ext
    change e (⟨(1 - 0) * _ + 0 * (1 / 4), _⟩, _) = x.1
    have h := e_coord e he ⟨x.1, mem_range_of_mem_endSet e x.2⟩
    convert h using 3
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    change e (⟨(1 - 1) * _ + 1 * (1 / 4), _⟩, _) = e (⟨1 / 4, _⟩, _)
    congr 2
    apply Subtype.ext
    simp

private theorem endProj_injective (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) (n : ℕ) :
    Function.Injective (integralSingularHomologyMap n (endProj e he)) := by
  have h : (integralSingularHomologyMap n (slice e)).comp
      (integralSingularHomologyMap n (endProj e he)) = LinearMap.id := by
    rw [← integralSingularHomologyMap_comp,
      ← integralSingularHomologyMap_homotopic n ⟨endHomotopy e he⟩, integralSingularHomologyMap_id]
  intro a b hab
  have := congrArg (integralSingularHomologyMap n (slice e)) hab
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, h] at this
  exact this

end End

section Collapse
variable {X : Type} [TopologicalSpace X] {L : Type} [TopologicalSpace L]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The radial profile `t ↦ max 0 (1 - 4t/3)`: one at the end, zero beyond radius `3/4`. -/
private def radial (t : ℝ) : ℝ := max 0 (1 - 4 / 3 * t)

private theorem radial_of_le {t : ℝ} (ht : t ≤ 3 / 4) : radial t = 1 - 4 / 3 * t :=
  max_eq_right (by linarith)

private theorem radial_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : radial t = 0 :=
  max_eq_left (by linarith)

private theorem radial_mem {t : ℝ} (ht : 0 ≤ t) : radial t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩

open Classical in
/-- The collapse of `X` to the cone: the end is mapped radially, everything else to `0`. -/
private def collapseFun (j : C(L, V)) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) (x : X) : V :=
  if hx : x ∈ range e then radial (coord e he ⟨x, hx⟩).1 • j (coord e he ⟨x, hx⟩).2 else 0

private theorem collapseFun_apply (j : C(L, V)) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (p : Ioo (0 : ℝ) 1 × L) : collapseFun j e he (e p) = radial p.1 • j p.2 := by
  rw [collapseFun, dite_eq_left ⟨p, rfl⟩, coord_apply]

private theorem collapseFun_continuous (j : C(L, V)) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) : Continuous (collapseFun j e he) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range e
  · obtain ⟨p, rfl⟩ := hx
    apply he.continuousAt_iff.1
    have h : collapseFun j e he ∘ e = fun p => radial p.1 • j p.2 :=
      funext (collapseFun_apply j e he)
    rw [h]
    exact (((continuous_const.max (continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))))).smul (j.continuous.comp continuous_snd)).continuousAt
  · have hxQ : x ∈ (e '' {p | (p.1 : ℝ) ≤ 3 / 4})ᶜ := fun h => hx (image_subset_range _ _ h)
    have hzero : collapseFun j e he =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hxQ] with x' hx'
      by_cases hr : x' ∈ range e
      · obtain ⟨p, rfl⟩ := hr
        have hp : 3 / 4 ≤ (p.1 : ℝ) := le_of_not_ge fun h => hx' ⟨p, h, rfl⟩
        rw [collapseFun_apply, radial_of_ge hp, zero_smul]
      · rw [collapseFun, dite_eq_right hr]
    exact continuousAt_const.congr hzero.symm

private theorem collapseFun_mem [Nonempty L] (j : C(L, V)) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (x : X) : collapseFun j e he x ∈ cone j := by
  by_cases hx : x ∈ range e
  · obtain ⟨p, rfl⟩ := hx
    rw [collapseFun_apply]
    exact smul_mem_cone j (radial_mem p.1.2.1.le) _
  · rw [collapseFun, dite_eq_right hx]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, Classical.arbitrary L, (zero_smul ℝ _).symm⟩

/-- The collapse map `X → cone`. -/
private def collapse [Nonempty L] (j : C(L, V)) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) : C(X, cone j) :=
  ⟨fun x => ⟨collapseFun j e he x, collapseFun_mem j e he x⟩,
    (collapseFun_continuous j e he hclosed).subtype_mk _⟩

private theorem collapse_apply [Nonempty L] (j : C(L, V)) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) (p : Ioo (0 : ℝ) 1 × L) :
    (collapse j e he hclosed (e p) : V) = radial p.1 • j p.2 :=
  collapseFun_apply j e he p

private theorem collapse_mapsTo [Nonempty L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) :
    MapsTo (collapse j e he hclosed) (endSet e (1 / 2)) (outer ℓ j) := by
  rintro _ ⟨p, hp, rfl⟩
  change 1 / 3 < ℓ (collapse j e he hclosed (e p) : V)
  rw [collapse_apply, apply_smul_of_affine hj, radial_of_le (by linarith [show (p.1 : ℝ) < 1 / 2 from hp])]
  linarith [show (p.1 : ℝ) < 1 / 2 from hp]

private theorem outerRetract_comp_collapse [Nonempty L] [CompactSpace L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)}
    (hj : ∀ y, ℓ (j y) = 1) (hinj : Function.Injective j)
    (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) :
    (outerRetract hj hinj).comp
        (singularPairRestriction (collapse j e he hclosed) (collapse_mapsTo hj e he hclosed)) =
      endProj e he := by
  ext x
  obtain ⟨_, p, hp, rfl⟩ := x
  have hp2 : (p.1 : ℝ) < 1 / 2 := hp
  have hr : 0 < radial p.1 := by rw [radial_of_le (by linarith)]; linarith
  have hmem : radial p.1 • j p.2 ∈ conePos ℓ j :=
    ⟨smul_mem_cone j (radial_mem p.1.2.1.le) _, by rw [apply_smul_of_affine hj]; exact hr⟩
  have h := ang_smul hj hinj hr p.2 hmem
  change ang hj hinj ⟨(collapse j e he hclosed (e p) : V), _⟩ = (coord e he ⟨e p, _⟩).2
  rw [coord_apply]
  convert h using 2
  exact Subtype.ext (collapse_apply j e he hclosed p)

end Collapse

section Chart
variable {X : Type} [TopologicalSpace X] {L : Type} [TopologicalSpace L]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The part `t < 3/4` of the cylinder, where the collapse is an open embedding. -/
private def inner (L : Type) : Set (Ioo (0 : ℝ) 1 × L) := {p | (p.1 : ℝ) < 3 / 4}

private theorem isOpen_inner : IsOpen (inner L) :=
  isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const

/-- The open part `0 < ℓ < 1` of the cone. -/
private def coneMid (ℓ : V →L[ℝ] ℝ) (j : C(L, V)) : Set (cone j) := {x | 0 < ℓ x.1 ∧ ℓ x.1 < 1}

private theorem isOpen_coneMid (ℓ : V →L[ℝ] ℝ) (j : C(L, V)) : IsOpen (coneMid ℓ j) :=
  (isOpen_lt continuous_const (ℓ.continuous.comp continuous_subtype_val)).inter
    (isOpen_lt (ℓ.continuous.comp continuous_subtype_val) continuous_const)

/-- The cylinder part `t < 3/4` is homeomorphic to the open middle of the cone. -/
private def innerHomeomorph [CompactSpace L] {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) : inner L ≃ₜ coneMid ℓ j where
  toFun p := ⟨⟨(1 - 4 / 3 * (p.1.1 : ℝ)) • j p.1.2,
      smul_mem_cone j ⟨by linarith [show (p.1.1 : ℝ) < 3 / 4 from p.2], by linarith [p.1.1.2.1]⟩ _⟩, by
      change 0 < ℓ ((1 - 4 / 3 * (p.1.1 : ℝ)) • j p.1.2) ∧ ℓ ((1 - 4 / 3 * (p.1.1 : ℝ)) • j p.1.2) < 1
      rw [apply_smul_of_affine hj]
      exact ⟨by linarith [show (p.1.1 : ℝ) < 3 / 4 from p.2], by linarith [p.1.1.2.1]⟩⟩
  invFun x := ⟨(⟨3 / 4 * (1 - ℓ x.1.1), by nlinarith [x.2.2], by nlinarith [x.2.1]⟩,
      ang hj hinj ⟨x.1.1, x.1.2, x.2.1⟩), show 3 / 4 * (1 - ℓ x.1.1) < 3 / 4 by nlinarith [x.2.1]⟩
  left_inv p := by
    have hs : 0 < 1 - 4 / 3 * (p.1.1 : ℝ) := by linarith [show (p.1.1 : ℝ) < 3 / 4 from p.2]
    have hmem : (1 - 4 / 3 * (p.1.1 : ℝ)) • j p.1.2 ∈ conePos ℓ j :=
      ⟨smul_mem_cone j ⟨hs.le, by linarith [p.1.1.2.1]⟩ _, by rw [apply_smul_of_affine hj]; exact hs⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change 3 / 4 * (1 - ℓ ((1 - 4 / 3 * (p.1.1 : ℝ)) • j p.1.2)) = p.1.1
      rw [apply_smul_of_affine hj]
      ring
    · exact ang_smul hj hinj hs p.1.2 hmem
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (1 - 4 / 3 * (3 / 4 * (1 - ℓ x.1.1))) • j (ang hj hinj ⟨x.1.1, x.1.2, x.2.1⟩) = x.1.1
    rw [j_ang, smul_smul, show 1 - 4 / 3 * (3 / 4 * (1 - ℓ x.1.1)) = ℓ x.1.1 by ring,
      mul_inv_cancel₀ x.2.1.ne', one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))).smul
        (j.continuous.comp (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Continuous.subtype_mk (continuous_const.mul (continuous_const.sub
        (ℓ.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))) _
    · exact (ang hj hinj).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

/-- The inner part of the end, as an open embedding into `X`. -/
private def innerEnd (e : C(Ioo (0 : ℝ) 1 × L, X)) : C(inner L, X) := e.comp ⟨Subtype.val, continuous_subtype_val⟩

private theorem isOpenEmbedding_innerEnd (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) :
    IsOpenEmbedding (innerEnd e) :=
  he.comp isOpen_inner.isOpenEmbedding_subtypeVal

private theorem isOpenEmbedding_collapse_innerEnd [Nonempty L] [CompactSpace L] {ℓ : V →L[ℝ] ℝ}
    {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1) (hinj : Function.Injective j)
    (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) :
    IsOpenEmbedding ((collapse j e he hclosed).comp (innerEnd e)) := by
  have h : ((collapse j e he hclosed).comp (innerEnd e) : inner L → cone j) =
      Subtype.val ∘ innerHomeomorph hj hinj := by
    funext p
    apply Subtype.ext
    change (collapse j e he hclosed (e p.1) : V) = (1 - 4 / 3 * (p.1.1 : ℝ)) • j p.1.2
    rw [collapse_apply, radial_of_le (le_of_lt p.2)]
  rw [h]
  exact (isOpen_coneMid ℓ j).isOpenEmbedding_subtypeVal.comp (innerHomeomorph hj hinj).isOpenEmbedding

end Chart

section LocalTransfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]

/-- Excision at a point along an open embedding. -/
theorem bijective_pointMap_of_isOpenEmbedding (n : ℕ) (f : C(X, Y)) (hf : IsOpenEmbedding f) (p : X) :
    Function.Bijective (integralRelativeHomologyMap n f
      (show MapsTo f ({p}ᶜ : Set X) ({f p}ᶜ : Set Y) from fun _ hx h => hx (hf.injective h))) := by
  have hmap := integralRelativeHomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image
    n f hf {p} (by rw [Set.image_singleton]; exact isClosed_singleton)
  have hmap' (B : Set Y) (hB : B = f '' ({p} : Set X)) (hAB : MapsTo f ({p}ᶜ : Set X) Bᶜ) :
      Function.Bijective (integralRelativeHomologyMap n f hAB) := by
    subst B
    exact hmap
  exact hmap' {f p} Set.image_singleton.symm _

end LocalTransfer

section Main
variable {X : Type} [TopologicalSpace X] [T2Space X] {L : Type} [TopologicalSpace L]
  [CompactSpace L] [Nonempty L] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [T2Space X] [CompactSpace L] [Nonempty L] in
/-- Restriction from `e((0,1/2) × L)` to the complement of a point outside it. -/
theorem endSet_mapsTo_point (e : C(Ioo (0 : ℝ) 1 × L, X)) {x : X} (hx : x ∉ endSet e (1 / 2)) :
    MapsTo (ContinuousMap.id X) (endSet e (1 / 2)) ({x}ᶜ : Set X) := fun x' hx' hxx => by
  simp only [ContinuousMap.id_apply, mem_singleton_iff] at hxx
  exact hx (hxx ▸ hx')

/-- The collar point `e(5/8, y)`. -/
def collarPoint (e : C(Ioo (0 : ℝ) 1 × L, X)) (y : L) : X := e (⟨5 / 8, by norm_num, by norm_num⟩, y)

omit [T2Space X] [CompactSpace L] [Nonempty L] in
theorem collarPoint_not_mem (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) (y : L) :
    collarPoint e y ∉ endSet e (1 / 2) := by
  rintro ⟨p, hp, hpe⟩
  have h := congrArg (fun q : Ioo (0 : ℝ) 1 × L => (q.1 : ℝ)) (he.injective hpe)
  simp only at h
  have hp' : (p.1 : ℝ) < 1 / 2 := hp
  linarith

omit [T2Space X] [CompactSpace L] in
private theorem collapse_collarPoint {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) (y : L) :
    ℓ (collapse j e he hclosed (collarPoint e y) : V) = 1 / 6 := by
  rw [collarPoint, collapse_apply, apply_smul_of_affine hj,
    radial_of_le (show ((5 / 8 : ℝ)) ≤ 3 / 4 by norm_num)]
  norm_num

omit [T2Space X] [CompactSpace L] in
/-- The image of the collar point lies outside the outer part of the cone. -/
private theorem outer_mapsTo_point {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) (y : L) :
    MapsTo (ContinuousMap.id (cone j)) (outer ℓ j)
      ({collapse j e he hclosed (collarPoint e y)}ᶜ : Set (cone j)) := fun x hx hxq => by
  simp only [ContinuousMap.id_apply, mem_singleton_iff] at hxq
  have h : 1 / 3 < ℓ (x : V) := hx
  rw [hxq, collapse_collarPoint hj e he hclosed y] at h
  norm_num at h

omit [T2Space X] [CompactSpace L] in
/-- The collar point is the only preimage of its image under the collapse. -/
private theorem eq_collarPoint {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) (y : L) {x : X}
    (hx : collapse j e he hclosed x = collapse j e he hclosed (collarPoint e y)) :
    x = collarPoint e y := by
  have hv := congrArg Subtype.val hx
  have hl := congrArg ℓ hv
  rw [collapse_collarPoint hj e he hclosed y] at hl
  by_cases hr : x ∈ range e
  · obtain ⟨p, rfl⟩ := hr
    rw [collapse_apply, apply_smul_of_affine hj] at hl
    have hp : (p.1 : ℝ) = 5 / 8 := by
      by_cases hle : (p.1 : ℝ) ≤ 3 / 4
      · rw [radial_of_le hle] at hl
        linarith
      · rw [radial_of_ge (le_of_lt (not_le.1 hle))] at hl
        norm_num at hl
    have hy : p.2 = y := by
      rw [collarPoint, collapse_apply, collapse_apply] at hv
      have hr' : radial p.1 = radial ((⟨5 / 8, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1) : ℝ) := by
        rw [hp]
      rw [hr'] at hv
      have h0 : radial ((⟨5 / 8, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1) : ℝ) ≠ 0 := by
        rw [radial_of_le (show ((5 / 8 : ℝ)) ≤ 3 / 4 by norm_num)]
        norm_num
      exact hinj (smul_right_injective V h0 hv)
    rw [collarPoint]
    congr 1
    exact Prod.ext (Subtype.ext hp) hy
  · have h0 : (collapse j e he hclosed x : V) = 0 := by
      change collapseFun j e he x = 0
      rw [collapseFun, dite_eq_right hr]
    rw [h0, map_zero] at hl
    norm_num at hl

omit [T2Space X] [CompactSpace L] in
private theorem collapse_mapsTo_point {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) (y : L) :
    MapsTo (collapse j e he hclosed) ({collarPoint e y}ᶜ : Set X)
      ({collapse j e he hclosed (collarPoint e y)}ᶜ : Set (cone j)) :=
  fun _ hx hq => hx (eq_collarPoint hj hinj e he hclosed y hq)

/-- The collar point as a point of the inner cylinder. -/
private def collarInner (y : L) : inner L :=
  ⟨(⟨5 / 8, by norm_num, by norm_num⟩, y), show ((5 / 8 : ℝ)) < 3 / 4 by norm_num⟩

omit [T2Space X] [CompactSpace L] [Nonempty L] in
private theorem innerEnd_mapsTo_point (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e) (y : L) :
    MapsTo (innerEnd e) ({collarInner y}ᶜ : Set (inner L)) ({innerEnd e (collarInner y)}ᶜ : Set X) := by
  intro x hx h
  exact hx ((isOpenEmbedding_innerEnd e he).injective h)

omit [T2Space X] in
private theorem collapse_innerEnd_mapsTo_point {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) (y : L) :
    MapsTo ((collapse j e he hclosed).comp (innerEnd e)) ({collarInner y}ᶜ : Set (inner L))
      ({(collapse j e he hclosed).comp (innerEnd e) (collarInner y)}ᶜ : Set (cone j)) := by
  intro x hx h
  exact hx ((isOpenEmbedding_collapse_innerEnd hj hinj e he hclosed).injective h)

/-- The pushforward of `w` to the cone restricts to a generator at the image of a collar
point. -/
private theorem collapse_local_generator {ℓ : V →L[ℝ] ℝ} {j : C(L, V)} (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) (n : ℕ)
    (w : integralRelativeHomology n (endSet e (1 / 2))) (y : L)
    (hw : Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap n (ContinuousMap.id X)
      (endSet_mapsTo_point e (collarPoint_not_mem e he y)) w)) :
    Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap n (ContinuousMap.id (cone j))
      (outer_mapsTo_point hj e he hclosed y)
      (integralRelativeHomologyMap n (collapse j e he hclosed) (collapse_mapsTo hj e he hclosed) w)) := by
  have hg := isOpenEmbedding_innerEnd e he
  have hF := isOpenEmbedding_collapse_innerEnd hj hinj e he hclosed
  obtain ⟨a, ha⟩ := (bijective_pointMap_of_isOpenEmbedding n (innerEnd e) hg (collarInner y)).2
    (integralRelativeHomologyMap n (ContinuousMap.id X) (endSet_mapsTo_point e (collarPoint_not_mem e he y)) w)
  have hga := (integralRelativeHomology_generator_bijective_iff_of_isOpenEmbedding n (innerEnd e) hg
    (collarInner y) a _ ha).2 hw
  have hFa := (integralRelativeHomology_generator_bijective_iff_of_isOpenEmbedding n
    ((collapse j e he hclosed).comp (innerEnd e)) hF (collarInner y) a _ rfl).1 hga
  have heq : integralRelativeHomologyMap n (ContinuousMap.id (cone j)) (outer_mapsTo_point hj e he hclosed y)
      (integralRelativeHomologyMap n (collapse j e he hclosed) (collapse_mapsTo hj e he hclosed) w) =
      integralRelativeHomologyMap n ((collapse j e he hclosed).comp (innerEnd e))
        (collapse_innerEnd_mapsTo_point hj hinj e he hclosed y) a := by
    calc _ = integralRelativeHomologyMap n ((ContinuousMap.id (cone j)).comp (collapse j e he hclosed))
            ((outer_mapsTo_point hj e he hclosed y).comp (collapse_mapsTo hj e he hclosed)) w :=
          (LinearMap.congr_fun (integralRelativeHomologyMap_comp n _ _ _ _) w).symm
      _ = integralRelativeHomologyMap n ((collapse j e he hclosed).comp (ContinuousMap.id X))
            ((collapse_mapsTo_point hj hinj e he hclosed y).comp
              (endSet_mapsTo_point e (collarPoint_not_mem e he y))) w := rfl
      _ = integralRelativeHomologyMap n (collapse j e he hclosed) (collapse_mapsTo_point hj hinj e he hclosed y)
            (integralRelativeHomologyMap n (ContinuousMap.id X)
              (endSet_mapsTo_point e (collarPoint_not_mem e he y)) w) :=
          LinearMap.congr_fun (integralRelativeHomologyMap_comp n _ _ _ _) w
      _ = integralRelativeHomologyMap n (collapse j e he hclosed) (collapse_mapsTo_point hj hinj e he hclosed y)
            (integralRelativeHomologyMap n (innerEnd e) (innerEnd_mapsTo_point e he y) a) := by
          rw [ha]
      _ = _ := (LinearMap.congr_fun (integralRelativeHomologyMap_comp n _ _ _ _) a).symm
  rw [heq]
  exact hFa

theorem generator_of_unit {G : Type*} [AddCommGroup G] {c : G}
    (hc : Function.Bijective (fun z : ℤ => z • c)) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    Function.Bijective (fun z : ℤ => z • (k • c)) := by
  rcases hk with rfl | rfl
  · simpa only [one_smul] using hc
  · have h : (fun z : ℤ => z • ((-1 : ℤ) • c)) = (fun z : ℤ => z • c) ∘ (fun z : ℤ => -z) := by
      funext z
      simp
    rw [h]
    exact hc.comp (Function.Involutive.bijective neg_neg)

omit [Nonempty L] in
/-- **Boundary of a relative fundamental class along a proper cone end, one-point form.**
For `d ≥ 1`, if `w` restricts to a generator of the local homology at one collar point
`e(5/8, y₀)`, then the connecting image of `w` is the image of a generator of `H_d(L)`
under the actual slice of the end. -/
theorem connecting_eq_slice_of_collar (ℓ : V →L[ℝ] ℝ) (j : C(L, V)) (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) {d : ℕ} (hd : d ≠ 0)
    {c₀ : integralSingularHomology d L} (hc₀ : Function.Bijective (fun z : ℤ => z • c₀))
    (w : integralRelativeHomology (d + 1) (endSet e (1 / 2))) (y₀ : L)
    (hw : Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap (d + 1) (ContinuousMap.id X)
      (endSet_mapsTo_point e (collarPoint_not_mem e he y₀)) w)) :
    ∃ c : integralSingularHomology d L, Function.Bijective (fun z : ℤ => z • c) ∧
      integralRelativeConnecting d (endSet e (1 / 2)) w = integralSingularHomologyMap d (slice e) c := by
  have : Nonempty L := ⟨y₀⟩
  have := contractibleSpace_cone j
  have hsub1 : Subsingleton (integralSingularHomology (d + 1) (cone j)) :=
    integralSingularHomology_subsingleton_of_contractible (d + 1) (Nat.succ_ne_zero d) _
  have hsub0 : Subsingleton (integralSingularHomology d (cone j)) :=
    integralSingularHomology_subsingleton_of_contractible d hd _
  have hinjδ : Function.Injective (integralRelativeConnecting d (outer ℓ j)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨z, hz⟩ := (integralRelative_exact_relative d (outer ℓ j) v).1 hv
    rw [← hz, Subsingleton.elim z 0, map_zero]
  obtain ⟨ζ, hζ⟩ := (integralRelative_exact_subspace d (outer ℓ j)
    (integralSingularHomologyMap d (baseIncl hj) c₀)).1 (Subsingleton.elim _ _)
  set u := integralRelativeHomologyMap (d + 1) (collapse j e he hclosed) (collapse_mapsTo hj e he hclosed) w
    with hu_def
  obtain ⟨k, hk⟩ := hc₀.2 (integralSingularHomologyMap d (outerRetract hj hinj)
    (integralRelativeConnecting d (outer ℓ j) u))
  simp only at hk
  have hu : u = k • ζ := by
    apply hinjδ
    apply outerRetract_injective hj hinj d
    rw [map_zsmul, map_zsmul, hζ, outerRetract_comp_baseIncl_homology, hk]
  have hgen := collapse_local_generator hj hinj e he hclosed (d + 1) w y₀ hw
  rw [← hu_def, hu, map_zsmul] at hgen
  have hk1 := eq_one_or_neg_one_of_smul_generator hgen
  have hnat := LinearMap.congr_fun (integralRelativeConnecting_natural d (collapse j e he hclosed)
    (collapse_mapsTo hj e he hclosed)) w
  simp only [LinearMap.comp_apply] at hnat
  have hproj : integralSingularHomologyMap d (endProj e he)
      (integralRelativeConnecting d (endSet e (1 / 2)) w) = k • c₀ := by
    rw [← outerRetract_comp_collapse hj hinj e he hclosed, integralSingularHomologyMap_comp,
      LinearMap.comp_apply, hnat, ← hu_def, hk]
  refine ⟨k • c₀, generator_of_unit hc₀ hk1, ?_⟩
  apply endProj_injective e he d
  rw [hproj, map_zsmul, map_zsmul, ← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, endProj_comp_slice,
    integralSingularHomologyMap_id, LinearMap.id_apply]

omit [Nonempty L] in
/-- In degree zero, no class along a proper cone end on a path-connected space restricts to
a local generator at a collar point. -/
theorem false_of_degree_zero_of_collar [PathConnectedSpace L] (ℓ : V →L[ℝ] ℝ) (j : C(L, V))
    (hj : ∀ y, ℓ (j y) = 1) (hinj : Function.Injective j) (e : C(Ioo (0 : ℝ) 1 × L, X))
    (he : IsOpenEmbedding e) (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4}))
    (w : integralRelativeHomology 1 (endSet e (1 / 2))) (y₀ : L)
    (hw : Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap 1 (ContinuousMap.id X)
      (endSet_mapsTo_point e (collarPoint_not_mem e he y₀)) w)) : False := by
  have := contractibleSpace_cone j
  have hsub1 : Subsingleton (integralSingularHomology 1 (cone j)) :=
    integralSingularHomology_subsingleton_of_contractible 1 one_ne_zero _
  have hinjδ : Function.Injective (integralRelativeConnecting 0 (outer ℓ j)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨z, hz⟩ := (integralRelative_exact_relative 0 (outer ℓ j) v).1 hv
    rw [← hz, Subsingleton.elim z 0, map_zero]
  have hincl : ∀ v : integralSingularHomology 0 (outer ℓ j),
      integralSingularHomologyMap 0 (singularSubspaceInclusion (outer ℓ j)) v = 0 → v = 0 := by
    intro v hv
    apply outerRetract_injective hj hinj 0
    rw [map_zero]
    apply (integralConnectedZeroAugmentationEquiv (X := L)).injective
    rw [map_zero]
    have h1 := LinearMap.congr_fun (integralZeroAugmentation_natural (outerRetract hj hinj)) v
    have h2 := LinearMap.congr_fun
      (integralZeroAugmentation_natural (singularSubspaceInclusion (outer ℓ j))) v
    simp only [LinearMap.comp_apply] at h1 h2
    change integralZeroAugmentation (integralSingularHomologyMap 0 (outerRetract hj hinj) v) = 0
    rw [h1, ← h2, hv, map_zero]
  set u := integralRelativeHomologyMap 1 (collapse j e he hclosed) (collapse_mapsTo hj e he hclosed) w
    with hu_def
  have hu : u = 0 := hinjδ (by
    rw [map_zero]
    exact hincl _ ((integralRelative_exact_subspace 0 (outer ℓ j)).apply_apply_eq_zero u))
  have hgen := collapse_local_generator hj hinj e he hclosed 1 w y₀ hw
  rw [← hu_def, hu, map_zero] at hgen
  exact not_bijective_smul_zero hgen

/-- **Boundary of a relative fundamental class along a proper cone end.** For `d ≥ 1`,
if `w` restricts to a local-homology generator at every point outside the end region, the
connecting image of `w` is the image of a generator of `H_d(L)` under the actual slice of
the end. -/
theorem connecting_eq_slice (ℓ : V →L[ℝ] ℝ) (j : C(L, V)) (hj : ∀ y, ℓ (j y) = 1)
    (hinj : Function.Injective j) (e : C(Ioo (0 : ℝ) 1 × L, X)) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4})) {d : ℕ} (hd : d ≠ 0)
    {c₀ : integralSingularHomology d L} (hc₀ : Function.Bijective (fun z : ℤ => z • c₀))
    (w : integralRelativeHomology (d + 1) (endSet e (1 / 2)))
    (hw : ∀ x (hx : x ∉ endSet e (1 / 2)), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap (d + 1) (ContinuousMap.id X) (endSet_mapsTo_point e hx) w)) :
    ∃ c : integralSingularHomology d L, Function.Bijective (fun z : ℤ => z • c) ∧
      integralRelativeConnecting d (endSet e (1 / 2)) w = integralSingularHomologyMap d (slice e) c :=
  connecting_eq_slice_of_collar ℓ j hj hinj e he hclosed hd hc₀ w (Classical.arbitrary L)
    (hw _ (collarPoint_not_mem e he _))

omit [Nonempty L] in
/-- In degree zero no relative fundamental class exists along a proper cone end on a
path-connected space. -/
theorem false_of_degree_zero [PathConnectedSpace L] (ℓ : V →L[ℝ] ℝ) (j : C(L, V))
    (hj : ∀ y, ℓ (j y) = 1) (hinj : Function.Injective j) (e : C(Ioo (0 : ℝ) 1 × L, X))
    (he : IsOpenEmbedding e) (hclosed : IsClosed (e '' {p | (p.1 : ℝ) ≤ 3 / 4}))
    (w : integralRelativeHomology 1 (endSet e (1 / 2)))
    (hw : ∀ x (hx : x ∉ endSet e (1 / 2)), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap 1 (ContinuousMap.id X) (endSet_mapsTo_point e hx) w)) : False :=
  false_of_degree_zero_of_collar ℓ j hj hinj e he hclosed w (Classical.arbitrary L)
    (hw _ (collarPoint_not_mem e he _))

end Main

end IndexTheory.Index.ConeEndBoundary
#lint- only unusedArguments simpNF checkType synTaut
