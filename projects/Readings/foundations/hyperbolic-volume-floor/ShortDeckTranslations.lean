import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent

/-! # The nilpotent core and a nondiscrete group at a cusp

A virtually nilpotent infinite group contains a normal subgroup of finite
index with a nonidentity central element. The geometric example uses the
actual isometry group of the hyperbolic upper half-plane. A translation and
a dilation preserve infinity, act freely, and give arbitrarily small
nonidentity displacements at the marked point.
-/

set_option autoImplicit false
noncomputable section
open Filter Metric Real Set
open scoped Topology UpperHalfPlane

namespace RicciFlow.Geometrization.ShortDeckTranslations

/-- A faithful group of short motions can use the central element of a
normal core, even if the supplied finite-index subgroup was not normal. -/
-- BEGIN READER normal_core_with_center
theorem normal_core_with_center {G : Type*} [Group G] [Infinite G]
    (h : Group.IsVirtuallyNilpotent G) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Group.IsNilpotent N ∧
      ∃ c : N, c ≠ 1 ∧ ∀ n : N, n * c = c * n := by
  obtain ⟨H, hH, hi⟩ := h
  let : Group.IsNilpotent H := hH
  let : H.FiniteIndex := hi
  let N := H.normalCore
  let : N.FiniteIndex := H.finiteIndex_normalCore
  let : Group.IsNilpotent N := Group.nilpotent_of_mulEquiv
    (Subgroup.subgroupOfEquivOfLe H.normalCore_le)
  have infiniteN : Infinite N := by
    by_contra! hfin
    let : Finite N := hfin
    have : Finite G := Finite.of_injective _
      (Subgroup.groupEquivQuotientProdSubgroup (s := N)).injective
    exact not_finite G
  let : Infinite N := infiniteN
  obtain ⟨c, hc⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (Group.IsNilpotent.center_ne_bot N)
  refine ⟨N, inferInstance, inferInstance, inferInstance, c.1, ?_, ?_⟩
  · intro he
    exact hc (Subtype.ext he)
  · exact Subgroup.mem_center_iff.mp c.property
-- END READER normal_core_with_center

/-- If other translates miss the component, two of its points in the same
ambient orbit are already in the same orbit of the prescribed stabilizer. -/
-- BEGIN READER same_orbit_in_component
theorem same_orbit_in_component {G X : Type*} [Group G] [MulAction G X]
    (E : Subgroup G) (C : Set X)
    (apart : ∀ g : G, g ∉ E → Disjoint ((g • ·) '' C) C)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    (∃ g : G, g • x = y) ↔ ∃ g : E, (g : G) • x = y := by
  constructor
  · rintro ⟨g, h⟩
    have hg : g ∈ E := by
      by_contra hbad
      exact Set.disjoint_left.mp (apart g hbad) ⟨x, hx, h⟩ hy
    exact ⟨⟨g,hg⟩,h⟩
  · rintro ⟨g,h⟩
    exact ⟨g,h⟩
-- END READER same_orbit_in_component

/-- A nonzero discrete group of complex periods cannot be normalized by a
nonunit dilation. The proof takes the limit inside the actual discrete subgroup. -/
-- BEGIN READER cusp_periods_force_unit_scale
theorem cusp_periods_force_unit_scale (Λ : AddSubgroup ℂ) [DiscreteTopology Λ]
    {a v : ℂ} (ha : a ≠ 0) (hv : v ∈ Λ) (hv0 : v ≠ 0)
    (norms : ∀ w : ℂ, w ∈ Λ ↔ a*w ∈ Λ) :
    ‖a‖ = 1 := by
  have impossible (b : ℂ) (hb : b ≠ 0) (hsmall : ‖b‖ < 1)
      (hmap : ∀ w ∈ Λ, b*w ∈ Λ) : False := by
    have hmem (k : ℕ) : b^k * v ∈ Λ := by
      induction k with
      | zero => simpa using hv
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        exact hmap _ ih
    let seq (k : ℕ) : Λ := ⟨b^k*v, hmem k⟩
    have ht : Tendsto seq atTop (𝓝 (0 : Λ)) := by
      apply tendsto_subtype_rng.mpr
      simpa only [Function.comp_apply, seq, ZeroMemClass.coe_zero, zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsmall).mul_const v
    obtain ⟨k, hk⟩ := (ht.eventually ((isOpen_discrete ({0} : Set Λ)).mem_nhds
      (Set.mem_singleton (0 : Λ)))).exists
    have he : (seq k : ℂ) = 0 := congrArg Subtype.val (Set.mem_singleton_iff.mp hk)
    exact (mul_ne_zero (pow_ne_zero k hb) hv0) he
  by_contra hbad
  rcases lt_or_gt_of_ne hbad with h | h
  · exact impossible a ha h (fun w hw => (norms w).mp hw)
  · apply impossible a⁻¹ (inv_ne_zero ha)
    · rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ h
    · intro w hw
      apply (norms _).mpr
      rwa [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
-- END READER cusp_periods_force_unit_scale

/-- Every nontrivial unit multiplier of a complex affine map fixes the
entire vertical line above its unique finite fixed boundary point. -/
-- BEGIN READER unit_multiplier_has_axis
theorem unit_multiplier_has_axis {a : ℂ} (b : ℂ) (ha : a ≠ 1) (hu : ‖a‖ = 1)
    (u : Set.Ioi (0 : ℝ)) :
    let z := b/(1-a)
    (a*z+b, ‖a‖ * (u : ℝ)) = (z, (u : ℝ)) := by
  dsimp
  apply Prod.ext
  · field_simp [sub_ne_zero.mpr ha.symm]
    ring
  · rw [hu, one_mul]
-- END READER unit_multiplier_has_axis

private abbrev scale := {a : ℝ // 0 < a}

private def affineFn (a : scale) (b : ℝ) (z : ℍ) : ℍ := b +ᵥ a • z

private theorem affine_re (a : scale) (b : ℝ) (z : ℍ) :
    (affineFn a b z).re = b + a * z.re := by
  simp [affineFn, UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re]

private theorem affine_im (a : scale) (b : ℝ) (z : ℍ) :
    (affineFn a b z).im = a * z.im := by
  simp [affineFn, UpperHalfPlane.pos_real_im]

/-- The map z ↦ az+b in a totally geodesic upper half-plane, with a>0
and b real. Its inverse is z ↦ (z-b)/a, and both preserve hyperbolic distance. -/
def affine (a : {r : ℝ // 0 < r}) (b : ℝ) : ℍ ≃ᵢ ℍ where
  toFun := affineFn a b
  invFun := affineFn ⟨a.val⁻¹, inv_pos.mpr a.2⟩ (-b/a)
  left_inv z := by
    apply UpperHalfPlane.ext_re_im <;> simp only [affine_re, affine_im] <;>
      field_simp [a.2.ne']
    ring
  right_inv z := by
    apply UpperHalfPlane.ext_re_im <;> simp only [affine_re, affine_im] <;>
      field_simp [a.2.ne']
    ring
  isometry_toFun := (UpperHalfPlane.isometry_real_vadd b).comp (UpperHalfPlane.isometry_pos_mul a)

private theorem affine_apply_re (a : scale) (b : ℝ) (z : ℍ) :
    (affine a b z).re = b + a * z.re := affine_re a b z

private theorem affine_apply_im (a : scale) (b : ℝ) (z : ℍ) :
    (affine a b z).im = a * z.im := affine_im a b z

private theorem affine_mul (a c : scale) (b d : ℝ) :
    affine a b * affine c d = affine ⟨a*c, mul_pos a.2 c.2⟩ (b + a*d) := by
  apply IsometryEquiv.ext
  intro z
  apply UpperHalfPlane.ext_re_im <;>
    simp [IsometryEquiv.mul_apply, affine_apply_re, affine_apply_im] <;> ring

private theorem affine_inv (a : scale) (b : ℝ) :
    (affine a b)⁻¹ = affine ⟨a.val⁻¹, inv_pos.mpr a.2⟩ (-b/a) := by
  ext z
  rfl

def shift := affine ⟨1, zero_lt_one⟩ 1
def dilate := affine ⟨2, by norm_num⟩ 0

def dyadicGroup : Subgroup (ℍ ≃ᵢ ℍ) := Subgroup.closure {shift, dilate}

private theorem dyadic_word {g : ℍ ≃ᵢ ℍ} (hg : g ∈ dyadicGroup) :
    ∃ (a : scale) (b : ℝ), g = affine a b := by
  change g ∈ Subgroup.closure {shift, dilate} at hg
  induction hg using Subgroup.closure_induction with
  | mem f hf =>
    rcases Set.mem_insert_iff.mp hf with rfl | h
    · exact ⟨_, _, rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨_, _, rfl⟩
  | one =>
    refine ⟨⟨1, by norm_num⟩, 0, ?_⟩
    apply IsometryEquiv.ext
    intro z
    apply UpperHalfPlane.ext_re_im <;> simp [affine_apply_re, affine_apply_im]
  | mul x y hx hy ix iy =>
    obtain ⟨a,b,rfl⟩ := ix
    obtain ⟨c,d,rfl⟩ := iy
    exact ⟨_, _, affine_mul a c b d⟩
  | inv x hx ix =>
    obtain ⟨a,b,rfl⟩ := ix
    exact ⟨_, _, affine_inv a b⟩

/-- Every nonidentity element of the actual group generated by the
translation and dilation acts without a fixed point in the upper half-plane. -/
-- BEGIN READER dyadic_action_free
theorem dyadic_action_free {g : ℍ ≃ᵢ ℍ} (hg : g ∈ dyadicGroup) (hne : g ≠ 1) (z : ℍ) :
    g z ≠ z := by
  obtain ⟨a,b,rfl⟩ := dyadic_word hg
  intro h
  have hi := congrArg UpperHalfPlane.im h
  rw [affine_apply_im] at hi
  have ha : (a : ℝ) = 1 := by nlinarith [z.im_pos]
  have hr := congrArg UpperHalfPlane.re h
  rw [affine_apply_re, ha] at hr
  have hb : b = 0 := by linarith
  apply hne
  apply IsometryEquiv.ext
  intro p
  apply UpperHalfPlane.ext_re_im <;> simp [affine_apply_re, affine_apply_im, ha, hb]
-- END READER dyadic_action_free

def conjugateShift : ℕ → (ℍ ≃ᵢ ℍ)
  | 0 => shift
  | n+1 => dilate⁻¹ * conjugateShift n * dilate

/-- The kth conjugate belongs to the generated group and equals the
translation by exactly 2⁻ᵏ as an entire hyperbolic isometry. -/
-- BEGIN READER conjugated_shift
theorem conjugated_shift (k : ℕ) :
    conjugateShift k ∈ dyadicGroup ∧
      conjugateShift k = affine ⟨1, zero_lt_one⟩ ((1/2 : ℝ)^k) := by
  have hd : dilate ∈ dyadicGroup := Subgroup.subset_closure (by simp)
  induction k with
  | zero =>
    exact ⟨Subgroup.subset_closure (by simp [conjugateShift]), by simp [conjugateShift, shift]⟩
  | succ n ih =>
    refine ⟨dyadicGroup.mul_mem (dyadicGroup.mul_mem (dyadicGroup.inv_mem hd) ih.1) hd, ?_⟩
    rw [conjugateShift, ih.2]
    unfold dilate
    rw [affine_inv, affine_mul, affine_mul]
    congr 1
    · apply Subtype.ext
      norm_num
    · simp [pow_succ]
      ring
-- END READER conjugated_shift

def mark : ℍ := ⟨⟨0,1⟩, by norm_num⟩

/-- Distances of the conjugates are computed in the actual hyperbolic metric
of curvature minus one; their lifted endpoints lie on the unit horocycle. -/
-- BEGIN READER conjugate_displacement
theorem conjugate_displacement (k : ℕ) :
    dist mark (conjugateShift k mark) = 2 * arsinh (((1/2 : ℝ)^k) / 2) := by
  let t := (1/2 : ℝ)^k
  have him : (conjugateShift k mark).im = 1 := by
    rw [(conjugated_shift k).2, affine_apply_im]
    norm_num [mark]
  have hre : (conjugateShift k mark).re = t := by
    rw [(conjugated_shift k).2, affine_apply_re]
    simp [mark,t]
  have hd : (mark : ℂ) - (conjugateShift k mark : ℍ) = -(t : ℂ) := by
    apply Complex.ext
    · change 0 - (conjugateShift k mark).re = -t
      rw [hre, zero_sub]
    · change 1 - (conjugateShift k mark).im = -0
      rw [him]
      norm_num
  rw [UpperHalfPlane.dist_eq, Complex.dist_eq, hd, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t), him]
  norm_num [mark, t]
-- END READER conjugate_displacement

/-- Every positive displacement threshold admits a nonidentity element of
this group moving the chosen interior point a positive distance below it. -/
-- BEGIN READER arbitrarily_short_translations
theorem arbitrarily_short_translations {ε : ℝ} (hε : 0 < ε) :
    ∃ γ ∈ dyadicGroup, γ ≠ 1 ∧ 0 < dist mark (γ mark) ∧ dist mark (γ mark) < ε := by
  have hlim : Tendsto (fun k : ℕ => dist mark (conjugateShift k mark)) atTop (𝓝 0) := by
    simp_rw [conjugate_displacement]
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
    simpa using tendsto_const_nhds.mul (Real.continuous_arsinh.continuousAt.tendsto.comp
      (hp.div_const 2))
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hε).exists
  have hpos : 0 < dist mark (conjugateShift k mark) := by
    rw [conjugate_displacement]
    exact mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by positivity))
  refine ⟨conjugateShift k,(conjugated_shift k).1,?_,hpos,hk⟩
  rintro he
  simp [he] at hpos
-- END READER arbitrarily_short_translations

end RicciFlow.Geometrization.ShortDeckTranslations

#print axioms RicciFlow.Geometrization.ShortDeckTranslations.normal_core_with_center
#print axioms RicciFlow.Geometrization.ShortDeckTranslations.cusp_periods_force_unit_scale
#print axioms RicciFlow.Geometrization.ShortDeckTranslations.unit_multiplier_has_axis
#print axioms RicciFlow.Geometrization.ShortDeckTranslations.dyadic_action_free
#print axioms RicciFlow.Geometrization.ShortDeckTranslations.conjugated_shift
#print axioms RicciFlow.Geometrization.ShortDeckTranslations.conjugate_displacement
#print axioms RicciFlow.Geometrization.ShortDeckTranslations.arbitrarily_short_translations
#print axioms RicciFlow.Geometrization.ShortDeckTranslations.same_orbit_in_component
