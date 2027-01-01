import IndexTheory.Geometry.ProductNeckDoubleMetric
import IndexTheory.Geometry.ProductNeckDoubleOrientAtlas
import IndexTheory.Integration.ProductVolume4

/-!
# The orientation of the double of a product-neck domain (D3)

The transitions of the three patches are the identity or the neck reflection
(`transition_id`, `transition_refl`). The reflection `(z, s) ↦ (z, −s)` reverses the time-first
orientation (`map_prodNeg_eq_neg`, `timeFirst_reflect`), so when the neck carries the time-first
orientation to `o`, the neck reflection reverses `o` (`neckReflect_orientation`). With `o` on the
positive and seam patches and `−o` on the negative patch the atlas is oriented, and the double
carries an orientation for which the positive patch preserves orientation
(`Domain.exists_orientation`).
-/

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace NeckDouble

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "IR" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))

section Transitions

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  [CompactSpace Y]
  {c : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞} {ε : ℝ} (hε : 0 < ε)
  (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) {K : Set M}
  (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
  (hK : IsCompact K) [Nonempty K] (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))

/-- The pairs of patches whose transition is the neck reflection. -/
def IsReflPair : DPatch → DPatch → Prop
  | .neg, .seam => True
  | .seam, .neg => True
  | _, _ => False

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- **Identity transitions.** -/
theorem transition_id (i j : DPatch) (hij : ¬ IsReflPair i j) :
    EqOn (fun x => (patch hε hsrc hside hK hfr j).symm (patch hε hsrc hside hK hfr i x)) id
      ((patch hε hsrc hside hK hfr i).trans (patch hε hsrc hside hK hfr j).symm).source := by
  classical
  have hid : ∀ (s : Set M) (f : M → M), EqOn f id s → EqOn f id s := fun _ _ h => h
  cases i <;> cases j
  -- pos → pos
  · exact hid _ _ fun x hx => (patch hε hsrc hside hK hfr .pos).left_inv hx.1

  -- pos → neg : empty
  · intro x hx
    exfalso
    have h1 : 0 < dHeight hε hsrc hside (patch hε hsrc hside hK hfr .pos x) :=
      (patch hε hsrc hside hK hfr .pos).map_source hx.1
    have h2 : dHeight hε hsrc hside (patch hε hsrc hside hK hfr .pos x) < 0 := hx.2
    linarith

  -- pos → seam : identity
  · refine hid _ _ fun x hx => ?_
    have hxK : x ∈ K := interior_subset hx.1
    have hw : |dHeight hε hsrc hside (patch hε hsrc hside hK hfr .pos x)| < ε / 2 := hx.2.1
    change (seamPatchM hε hsrc hside hK).symm (posPatch hε hsrc hside hfr hK x) = x
    rw [seamPatchM_symm_apply]
    have hp : posPatch hε hsrc hside hfr hK x = doublePositive (seamB c ε K) ⟨x, hxK⟩ := by
      change (if h : x ∈ K then _ else _) = _
      simp only [hxK, ↓reduceDIte]
    rw [hp, doubleFold_positive, dHeight_pos]
    change |dHeight hε hsrc hside (posPatch hε hsrc hside hfr hK x)| < ε / 2 at hw
    rw [hp, dHeight_pos] at hw
    have hlt : height c ε x < ε / 2 := by
      rwa [abs_of_nonneg (height_nonneg hε _)] at hw
    exact (eq_neck_of_height_lt hsrc hside hxK hlt).2.2

  -- neg → pos : empty
  · intro x hx
    exfalso
    have h1 : dHeight hε hsrc hside (patch hε hsrc hside hK hfr .neg x) < 0 :=
      (patch hε hsrc hside hK hfr .neg).map_source hx.1
    have h2 : 0 < dHeight hε hsrc hside (patch hε hsrc hside hK hfr .neg x) := hx.2
    linarith

  -- neg → neg
  · exact hid _ _ fun x hx => (patch hε hsrc hside hK hfr .neg).left_inv hx.1

  -- neg → seam : reflection
  · exact absurd trivial hij

  -- seam → pos : identity
  · refine hid _ _ fun x hx => ?_
    obtain ⟨hxT, hq⟩ := mem_seamPatchM_source hε hsrc hside hK hx.1
    have hpos : 0 < dHeight hε hsrc hside (seamPatchM hε hsrc hside hK x) := hx.2
    rw [seamPatchM_apply, seamFun_height hε hsrc hside hq] at hpos
    change ((doubleFold (seamB c ε K) (seamPatchM hε hsrc hside hK x) : K) : M) = x
    rw [seamPatchM_apply, seamFun_fold hε hside hq, abs_of_neg (by linarith), neg_neg, Prod.mk.eta]
    exact c.toPartialEquiv.right_inv hxT

  -- seam → neg : reflection
  · exact absurd trivial hij

  -- seam → seam
  · exact hid _ _ fun x hx => (patch hε hsrc hside hK hfr .seam).left_inv hx.1


omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- **Reflection transitions.** -/
theorem transition_refl (i j : DPatch) (hij : IsReflPair i j) :
    EqOn (fun x => (patch hε hsrc hside hK hfr j).symm (patch hε hsrc hside hK hfr i x)) (neckReflect (c := c))
        ((patch hε hsrc hside hK hfr i).trans (patch hε hsrc hside hK hfr j).symm).source ∧
      ((patch hε hsrc hside hK hfr i).trans (patch hε hsrc hside hK hfr j).symm).source ⊆
        {x | x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ))} := by
  classical
  have hrefl : ∀ (s : Set M) (f : M → M),
      s ⊆ {x | x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ))} →
      EqOn f (neckReflect (c := c)) s →
      EqOn f (neckReflect (c := c)) s ∧
        s ⊆ {x | x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ))} :=
    fun _ _ hs h => ⟨h, hs⟩
  have hhalf : ∀ x : M, c.symm x ∈ (univ ×ˢ Ioo (-(ε / 2)) (ε / 2) : Set (Y × ℝ)) →
      c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)) :=
    fun x hx => ⟨mem_univ _, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  cases i <;> cases j
  -- pos → pos
  · exact hij.elim

  -- pos → neg : empty
  · exact hij.elim

  -- pos → seam : identity
  · exact hij.elim

  -- neg → pos : empty
  · exact hij.elim

  -- neg → neg
  · exact hij.elim

  -- neg → seam : reflection
  · have hxdata : ∀ x ∈ ((patch hε hsrc hside hK hfr .neg).trans
        (patch hε hsrc hside hK hfr .seam).symm).source,
        x ∈ K ∧ height c ε x < ε / 2 := by
      intro x hx
      have hxK : x ∈ K := interior_subset hx.1
      have hw : |dHeight hε hsrc hside (patch hε hsrc hside hK hfr .neg x)| < ε / 2 := hx.2.1
      have hn : negPatch hε hsrc hside hfr hK x = doubleNegative (seamB c ε K) ⟨x, hxK⟩ := by
        change (if h : x ∈ K then _ else _) = _
        simp only [hxK, ↓reduceDIte]
      change |dHeight hε hsrc hside (negPatch hε hsrc hside hfr hK x)| < ε / 2 at hw
      rw [hn, dHeight_neg, abs_neg, abs_of_nonneg (height_nonneg hε _)] at hw
      exact ⟨hxK, hw⟩
    refine hrefl _ _ (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨hxK, hlt⟩ := hxdata x hx
      obtain ⟨hW, -, -⟩ := eq_neck_of_height_lt hsrc hside hxK hlt
      exact ⟨neckSet_subset_target hsrc hW, (symm_mem_of_mem_neckSet hsrc hW).1⟩
    · obtain ⟨hxK, hlt⟩ := hxdata x hx
      obtain ⟨-, hs2, -⟩ := eq_neck_of_height_lt hsrc hside hxK hlt
      change (seamPatchM hε hsrc hside hK).symm (negPatch hε hsrc hside hfr hK x) = neckReflect x
      have hn : negPatch hε hsrc hside hfr hK x = doubleNegative (seamB c ε K) ⟨x, hxK⟩ := by
        change (if h : x ∈ K then _ else _) = _
        simp only [hxK, ↓reduceDIte]
      rw [seamPatchM_symm_apply, hn, doubleFold_negative, dHeight_neg, neg_neg]
      unfold neckReflect
      rw [hs2, neg_neg]

  -- seam → pos : identity
  · exact hij.elim

  -- seam → neg : reflection
  · refine hrefl _ _ (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨hxT, hq⟩ := mem_seamPatchM_source hε hsrc hside hK hx.1
      exact ⟨hxT, hhalf x hq⟩
    · obtain ⟨hxT, hq⟩ := mem_seamPatchM_source hε hsrc hside hK hx.1
      have hneg : dHeight hε hsrc hside (seamPatchM hε hsrc hside hK x) < 0 := hx.2
      rw [seamPatchM_apply, seamFun_height hε hsrc hside hq] at hneg
      change ((doubleFold (seamB c ε K) (seamPatchM hε hsrc hside hK x) : K) : M) = neckReflect x
      rw [seamPatchM_apply, seamFun_fold hε hside hq, abs_of_pos (by linarith)]
      rfl

  -- seam → seam
  · exact hij.elim


end Transitions

section TimeFirst

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]

/-- The reflection `(u, r) ↦ (u, −r)` reverses every orientation of `E³ × ℝ`. -/
theorem map_prodNeg_eq_neg (x : Orientation ℝ (E3 × ℝ) (Fin 4)) :
    Orientation.map (Fin 4) ((LinearEquiv.refl ℝ E3).prodCongr (LinearEquiv.neg ℝ)) x = -x := by
  rw [Orientation.map_eq_neg_iff_det_neg x _ (by simp [Module.finrank_prod])]
  rw [LinearEquiv.coe_prodCongr, LinearMap.det_prodMap]
  have h2 : ((LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = (-1 : ℝ) • LinearMap.id := by
    ext; simp
  rw [h2, LinearMap.det_smul, Module.finrank_self, LinearEquiv.refl_toLinearMap, LinearMap.det_id,
    LinearMap.det_id]
  norm_num

/-- The time-first orientation does not depend on the time. -/
theorem timeFirst_reflect (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (q : Y × ℝ) :
    (timeFirstOrientation h oY).orientation (q.1, -q.2) =
      (timeFirstOrientation h oY).orientation q := by
  have hdim : Module.finrank ℝ (E3 × ℝ) = 4 := by simp [Module.finrank_prod]
  set x := (timeFirstOrientation h oY).orientation q with hx
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (E3 × ℝ) := by rw [Fintype.card_fin, hdim]
  let b := Orientation.someBasis x hcard
  have hb : b.orientation = x := Orientation.someBasis_orientation x hcard
  unfold timeFirstOrientation at hb hx ⊢
  rw [hx] at hb
  have hpos := (DifferentialForm.basis_orientation_eq_iff _ _ _ q b).mp hb
  refine ((DifferentialForm.basis_orientation_eq_iff _ _ _ (q.1, -q.2) b).mpr ?_).symm.trans hb
  have heq : timeFirstForm (metricVolumeForm h oY) (q.1, -q.2) b =
      timeFirstForm (metricVolumeForm h oY) q b :=
    (timeFirstForm_apply _ (q.1, -q.2) b).trans (timeFirstForm_apply _ q b).symm
  exact lt_of_lt_of_eq hpos heq.symm

end TimeFirst

section NeckOrientation

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {c : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞} {ε : ℝ}
  (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)

include hsrc in
/-- **The neck reflection reverses the orientation** when the neck carries the time-first
orientation to `o` on the whole neck. -/
theorem neckReflect_orientation (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (o : ManifoldOrientation (𝓡 4) M 4)
    (hor : ∀ z t (ht : t ∈ Ioo (-ε) ε), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt IR (𝓡 4) ∞ (hsrc ⟨mem_univ z, ht⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t)))
    {x : M} (hx : x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)))
    (L : E4 ≃ₗ[ℝ] E4) (hL : ∀ v, L v = mfderiv (𝓡 4) (𝓡 4) (neckReflect (c := c)) x v) :
    Orientation.map (Fin 4) L (o.orientation x) = -o.orientation (neckReflect (c := c) x) := by
  let oo : M → Orientation ℝ E4 (Fin 4) := fun y => o.orientation y
  set q := c.symm x with hqdef
  have hq : q.2 ∈ Ioo (-ε) ε := hx.2.2
  have hRq : -q.2 ∈ Ioo (-ε) ε := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  let Lq : (E3 × ℝ) ≃ₗ[ℝ] E4 :=
    ((c.isLocalDiffeomorphAt IR (𝓡 4) ∞
      (hsrc (show (q.1, q.2) ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)) from ⟨mem_univ _, hq⟩))).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv
  let LRq : (E3 × ℝ) ≃ₗ[ℝ] E4 :=
    ((c.isLocalDiffeomorphAt IR (𝓡 4) ∞
      (hsrc (show (q.1, -q.2) ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)) from ⟨mem_univ _, hRq⟩))).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv
  let LR : (E3 × ℝ) ≃ₗ[ℝ] (E3 × ℝ) := (LinearEquiv.refl ℝ E3).prodCongr (LinearEquiv.neg ℝ)
  let TF : Y × ℝ → Orientation ℝ (E3 × ℝ) (Fin 4) := fun p => (timeFirstOrientation h oY).orientation p
  have hcx : c (q.1, q.2) = x := c.toPartialEquiv.right_inv hx.1
  have h1 : Orientation.map (Fin 4) Lq (TF (q.1, q.2)) = oo x := by
    rw [← hcx]; exact hor q.1 q.2 hq
  have h2 : Orientation.map (Fin 4) LRq (TF (q.1, -q.2)) = oo (neckReflect (c := c) x) :=
    hor q.1 (-q.2) hRq
  -- the differential of the reflection
  let R : Y × ℝ → Y × ℝ := Prod.map (id : Y → Y) (fun s : ℝ => -s)
  have hdc : MDifferentiableAt IR (𝓡 4) c (R q) := c.mdifferentiableAt (by simp) (hsrc ⟨mem_univ _, hRq⟩)
  have hdR : MDifferentiableAt IR IR R q :=
    (contMDiff_id.prodMap (contDiff_neg.contMDiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ => -s))).mdifferentiableAt (by simp)
  have hdcs : MDifferentiableAt (𝓡 4) IR c.symm x := c.symm.mdifferentiableAt (by simp) hx.1
  have hcs : ∀ v : E4, mfderiv (𝓡 4) IR c.symm x v = Lq.symm v := by
    intro v
    have hdc' : MDifferentiableAt IR (𝓡 4) c q := c.mdifferentiableAt (by simp) (hsrc ⟨mem_univ _, hq⟩)
    have hev : (c ∘ c.symm) =ᶠ[𝓝 x] id := by
      filter_upwards [c.open_target.mem_nhds hx.1] with y hy
      exact c.toPartialEquiv.right_inv hy
    have h3 := mfderiv_apply_of_eventuallyEq hev v
    erw [mfderiv_comp x hdc' hdcs, mfderiv_id] at h3
    have h4 : Lq (mfderiv (𝓡 4) IR c.symm x v) = v := h3
    exact (Lq.symm_apply_apply _).symm.trans (congrArg Lq.symm h4)
  have hLe : ∀ v, L (Lq v) = LRq (LR v) := by
    intro v
    rw [hL]
    have hfun : neckReflect (c := c) = c ∘ R ∘ c.symm := rfl
    rw [hfun]
    erw [mfderiv_comp x hdc (hdR.comp x hdcs), mfderiv_comp x hdR hdcs]
    change mfderiv IR (𝓡 4) c (R q) (mfderiv IR IR R q (mfderiv (𝓡 4) IR c.symm x (Lq v))) = _
    rw [hcs, LinearEquiv.symm_apply_apply]
    erw [mfderiv_reflect]
    rfl
  change Orientation.map (Fin 4) L (oo x) = -oo (neckReflect (c := c) x)
  rw [← h1, ← h2, ← map_trans', map_congr' (f := LR.trans LRq) hLe, map_trans', map_prodNeg_eq_neg,
    Orientation.map_neg]
  congr 2
  exact (timeFirst_reflect h oY q).symm

end NeckOrientation

section Domain

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  [CompactSpace Y]

/-- The sign of each patch: `−` on the negative copy. -/
def patchSign : DPatch → Bool
  | .neg => false
  | _ => true

omit [T2Space Y] in
/-- **The orientation of the double**: the positive patch preserves orientation. -/
theorem Domain.exists_orientation (d : Domain M Y) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (hor : ∀ z t (ht : t ∈ Ioo (-d.ε) d.ε), Orientation.map (Fin 4)
      ((d.c.isLocalDiffeomorphAt IR (𝓡 4) ∞ (d.hsrc ⟨mem_univ z, ht⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (d.c (z, t))) :
    ∃ oD : ManifoldOrientation (𝓡 4) d.D 4, ∀ x, x ∈ (d.patchPD .pos).source →
      ∀ L : TangentSpace (𝓡 4) x ≃ₗ[ℝ] TangentSpace (𝓡 4) (d.patchPD .pos x),
        (∀ v, L v = mfderiv (𝓡 4) (𝓡 4) (d.patchPD .pos) x v) →
        Orientation.map (Fin 4) L (o.orientation x) = oD.orientation (d.patchPD .pos x) := by
  let oo : M → Orientation ℝ E4 (Fin 4) := fun y => o.orientation y
  have key := exists_orientation_of_atlas d.patchPD o patchSign
    (fun w => patch_cover d.hε d.hsrc d.hside d.hK d.hfr w)
  refine (key ?_).elim fun oD hoD => ⟨oD, fun x hx L hL => hoD .pos x hx L hL⟩
  intro i j x hx hxj L hL
  have hS : x ∈ ((NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr i).trans
      (NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr j).symm).source := ⟨hx, hxj⟩
  have hSo := ((NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr i).trans
      (NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr j).symm).open_source
  by_cases hr : IsReflPair i j
  · obtain ⟨hE, hsub⟩ := transition_refl d.hε d.hsrc d.hside d.hK d.hfr i j hr
    have hev : (fun y => (d.patchPD j).symm (d.patchPD i y)) =ᶠ[𝓝 x] neckReflect (c := d.c) := by
      filter_upwards [hSo.mem_nhds hS] with y hy
      exact hE hy
    have hx' : (d.patchPD j).symm (d.patchPD i x) = neckReflect (c := d.c) x := hE hS
    have hL' : ∀ v, L v = mfderiv (𝓡 4) (𝓡 4) (neckReflect (c := d.c)) x v := fun v =>
      (hL v).trans (mfderiv_apply_of_eventuallyEq hev v)
    have hrev := neckReflect_orientation d.hsrc h oY o hor (hsub hS) L hL'
    change Orientation.map (Fin 4) (L : E4 ≃ₗ[ℝ] E4) (bsign (patchSign i) (oo x)) =
      bsign (patchSign j) (oo ((d.patchPD j).symm (d.patchPD i x)))
    rw [hx']
    have hrev' : Orientation.map (Fin 4) (L : E4 ≃ₗ[ℝ] E4) (oo x) =
        -oo (neckReflect (c := d.c) x) := hrev
    cases i <;> cases j <;> simp only [IsReflPair] at hr
    · -- neg → seam
      have key : ∀ (A : E4 ≃ₗ[ℝ] E4) (a b : Orientation ℝ E4 (Fin 4)),
          Orientation.map (Fin 4) A a = -b → Orientation.map (Fin 4) A (-a) = b := by
        intro A a b hab
        rw [Orientation.map_neg, hab]
        exact neg_neg b
      exact key L (oo x) (oo (neckReflect (c := d.c) x)) hrev'
    · -- seam → neg
      show Orientation.map (Fin 4) (L : E4 ≃ₗ[ℝ] E4) (oo x) = -(oo (neckReflect (c := d.c) x))
      exact hrev'
  · have hE := transition_id d.hε d.hsrc d.hside d.hK d.hfr i j hr
    have hev : (fun y => (d.patchPD j).symm (d.patchPD i y)) =ᶠ[𝓝 x] id := by
      filter_upwards [hSo.mem_nhds hS] with y hy
      exact hE hy
    have hx' : (d.patchPD j).symm (d.patchPD i x) = x := hE hS
    have hL' : ∀ v, L v = v := fun v => by
      rw [hL, mfderiv_apply_of_eventuallyEq hev v, mfderiv_id]
      rfl
    have hmap : ∀ y : Orientation ℝ E4 (Fin 4), Orientation.map (Fin 4) (L : E4 ≃ₗ[ℝ] E4) y = y :=
      fun y => (map_congr' (f := LinearEquiv.refl ℝ E4) hL' y).trans (by rw [Orientation.map_refl]; rfl)
    change Orientation.map (Fin 4) (L : E4 ≃ₗ[ℝ] E4) (bsign (patchSign i) (oo x)) =
      bsign (patchSign j) (oo ((d.patchPD j).symm (d.patchPD i x)))
    rw [hx']
    refine (hmap _).trans ?_
    cases i <;> cases j
    all_goals first
      | rfl
      | (exfalso
         have h1 : 0 < dHeight d.hε d.hsrc d.hside (NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr .pos x) :=
           (NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr .pos).map_source hx
         have h2 : dHeight d.hε d.hsrc d.hside (NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr .pos x) < 0 :=
           hxj
         linarith)
      | (exfalso
         have h1 : dHeight d.hε d.hsrc d.hside (NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr .neg x) < 0 :=
           (NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr .neg).map_source hx
         have h2 : 0 < dHeight d.hε d.hsrc d.hside (NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr .neg x) :=
           hxj
         linarith)
      | exact absurd trivial hr

end Domain

end NeckDouble

end IndexTheory
