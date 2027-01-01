/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import CylinderRecords
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShrinkingCylinder
import DifferentialGeometry.Geometry.Metric.Sphere.Round.GreatCircle
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Comparison embeddings for the shrinking sphere times a fixed circle -/

noncomputable section
set_option autoImplicit false
open Function Set Filter Metric Manifold Real
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace RicciFlow.CylinderRecords

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₁" => 𝓡 1
local notation "I₂" => 𝓡 2
private abbrev Isrc := (𝓡 2).prod 𝓘(ℝ)
private abbrev Itgt := (𝓡 2).prod (𝓡 1)
private local instance : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨by simp⟩
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private def east : CircleOne := ⟨EuclideanSpace.single 0 1, by simp⟩
private def north : Plane := EuclideanSpace.single 1 1
private theorem north_unit : ‖north‖ = 1 := by simp [north]
private theorem orthogonal_axes : inner ℝ east.val north = 0 := by
  simp [east, north, EuclideanSpace.inner_single_left]

/-- The usual angle parametrization on the actual Euclidean unit circle. -/
def unitCircleCover : ℝ → CircleOne := greatCircle east north north_unit orthogonal_axes

private theorem cover_smooth : ContMDiff 𝓘(ℝ) I₁ ∞ unitCircleCover :=
  greatCircle_smooth east north north_unit orthogonal_axes

theorem unitCircleCover_coordinates (t : ℝ) :
    (unitCircleCover t).val 0 = Real.cos t ∧ (unitCircleCover t).val 1 = Real.sin t := by
  simp [unitCircleCover, greatCircle_val, east, north]
-- End of unitCircleCover_coordinates

private def complexCircleToPlane : Circle ≃ₜ CircleOne where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr (z : ℂ),
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z.val,
    mem_sphere_zero_iff_norm.mpr
      ((Complex.orthonormalBasisOneI.repr.symm.norm_map _).trans (norm_eq_of_mem_sphere z))⟩
  left_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply _)
  right_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply _)
  continuous_toFun :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem cover_eq_complex : unitCircleCover = complexCircleToPlane ∘ Circle.exp := by
  funext t
  apply Subtype.ext
  ext i
  change (unitCircleCover t).val i = Complex.orthonormalBasisOneI.repr (Circle.exp t : ℂ) i
  rw [Complex.orthonormalBasisOneI_repr_apply, Circle.coe_exp]
  fin_cases i
  · exact (unitCircleCover_coordinates t).1.trans (Complex.exp_ofReal_mul_I_re t).symm
  · exact (unitCircleCover_coordinates t).2.trans (Complex.exp_ofReal_mul_I_im t).symm

/-- The cosine-sine parametrization is a topological covering of the
geometric unit circle used by the flow. -/
theorem unitCircleCover_isCoveringMap : IsCoveringMap unitCircleCover := by
  rw [cover_eq_complex]
  exact Circle.isCoveringMap_exp.homeomorph_comp complexCircleToPlane
-- End of unitCircleCover_isCoveringMap

/-- With the actual round metric, the angle parametrization pulls back the
tangent pairing to ordinary multiplication on the line. -/
theorem unitCircleCover_pairing (t b c : ℝ) :
    (roundMetric (E := Plane) (n := 1)).inner (unitCircleCover t)
      (mfderiv 𝓘(ℝ) I₁ unitCircleCover t b) (mfderiv 𝓘(ℝ) I₁ unitCircleCover t c) = b * c := by
  let L : ℝ →L[ℝ] TangentSpace I₁ (unitCircleCover t) := mfderiv 𝓘(ℝ) I₁ unitCircleCover t
  have hspeed : (roundMetric (E := Plane) (n := 1)).inner (unitCircleCover t) (L 1) (L 1) = 1 :=
    greatCircle_speed east north north_unit orthogonal_axes t
  have hL (z : ℝ) : L z = z • L 1 := by
    calc L z = L (z • (1 : ℝ)) := by simp [smul_eq_mul]
         _ = z • L 1 := L.map_smul _ _
  change (roundMetric (E := Plane) (n := 1)).inner (unitCircleCover t) (L b) (L c) = _
  rw [hL b, hL c]
  simp only [map_smul, smul_apply, smul_eq_mul, hspeed, mul_one]
  exact mul_comm _ _
-- End of unitCircleCover_pairing

/-- At a circle of rescaled radius C a length coordinate y corresponds to
the angle y/C. The same map is used at all rescaled times. -/
def stripComparison (C : ℝ) : SphereTwo × ℝ → SphereTwo × CircleOne :=
  Prod.map id (fun y => unitCircleCover (y / C))

private theorem calibrated_smooth (C : ℝ) :
    ContMDiff 𝓘(ℝ) I₁ ∞ (fun y => unitCircleCover (y / C)) :=
  cover_smooth.comp (contDiff_id.div_const C).contMDiff

set_option backward.isDefEq.respectTransparency false in
private theorem calibrated_derivative (C y b : ℝ) :
    mfderiv 𝓘(ℝ) I₁ (fun z => unitCircleCover (z / C)) y b =
      mfderiv 𝓘(ℝ) I₁ unitCircleCover (y / C) (b / C) := by
  let f (z : ℝ) := z / C
  have hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f := (contDiff_id.div_const C).contMDiff
  have hchain := mfderiv_comp_apply (f := f) (g := unitCircleCover) y
    (cover_smooth.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) b
  have hf' : mfderiv 𝓘(ℝ) 𝓘(ℝ) f y b = b / C := by
    rw [mfderiv_eq_fderiv]
    have hder : HasDerivAt f (1 / C) y := (hasDerivAt_id y).div_const C
    rw [hder.hasFDerivAt.fderiv]
    simp [div_eq_mul_inv]
    rfl
  exact hchain.trans (congrArg (mfderiv 𝓘(ℝ) I₁ unitCircleCover (y / C)) hf')


private theorem strip_differential (C : ℝ) (x : SphereTwo) (y : ℝ)
    (v : TangentSpace I₂ x) (b : ℝ) :
    mfderiv Isrc Itgt (stripComparison C) (x,y) (v,b) =
      (v, mfderiv 𝓘(ℝ) I₁ unitCircleCover (y / C) (b / C)) := by
  change mfderiv Isrc Itgt (Prod.map (id : SphereTwo → SphereTwo)
    (fun z : ℝ => unitCircleCover (z / C))) (x,y) (v,b) = _
  rw [mfderiv_prodMap mdifferentiableAt_id ((calibrated_smooth C).mdifferentiableAt (by simp)),
    mfderiv_id]
  exact Prod.ext rfl (calibrated_derivative C y b)

/-- A strip of axial half-width B in the limiting cylinder. -/
def axialInterval (B : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo (-B) B, isOpen_Ioo⟩

/-- The restriction of the comparison map to the bounded open strip. -/
def comparisonOnStrip (C B : ℝ) : SphereTwo × axialInterval B → SphereTwo × CircleOne :=
  Prod.map id (fun y => unitCircleCover ((y : ℝ) / C))

set_option backward.isDefEq.respectTransparency false in
private theorem calibrated_localDiffeomorph {C : ℝ} (hC : 0 < C) :
    IsLocalDiffeomorph 𝓘(ℝ) I₁ ∞ (fun y : ℝ => unitCircleCover (y / C)) := by
  apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
    _ (calibrated_smooth C) _ (by simp)
  intro t
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  change ℝ at b
  change mfderiv 𝓘(ℝ) I₁ (fun y : ℝ => unitCircleCover (y / C)) t b = 0 at hb
  rw [calibrated_derivative] at hb
  have heq := unitCircleCover_pairing (t / C) (b / C) (b / C)
  rw [hb] at heq
  have hzero : b / C * (b / C) = 0 := heq.symm.trans (by simp)
  exact (div_eq_zero_iff.mp ((mul_self_eq_zero.mp hzero))).resolve_right hC.ne'

/-- The comparison map is a genuine smooth embedding of the whole strip
when it occupies at most one period; the strip is open at both ends. -/
theorem comparisonOnStrip_isSmoothEmbedding {C B : ℝ} (hC : 0 < C) (hB : B ≤ Real.pi * C) :
    IsSmoothEmbedding Isrc Itgt ∞ (comparisonOnStrip C B) := by
  apply (IsSmoothEmbedding.id (I := I₂) (M := SphereTwo) (n := ∞)).prodMap
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
    (DifferentialGeometry.isLocalDiffeomorph_restrict_open (I := 𝓘(ℝ)) (J := I₁)
      (f := fun y : ℝ => unitCircleCover (y / C)) (axialInterval B)
      (fun y => calibrated_localDiffeomorph hC y))
  intro u v heq
  have hbounds (w : axialInterval B) : (w : ℝ) / C ∈ Ioc (-Real.pi) Real.pi := by
    obtain ⟨hl, hr⟩ := w.property
    exact ⟨(lt_div_iff₀ hC).mpr (by linarith), (div_le_iff₀ hC).mpr (by linarith)⟩
  have ht : (u : ℝ) / C = (v : ℝ) / C := by
    apply Circle.exp_injOn_Ioc (by linarith : Real.pi - -Real.pi ≤ 2 * Real.pi)
      (hbounds u) (hbounds v)
    apply complexCircleToPlane.injective
    simpa only [cover_eq_complex, Function.comp_apply] using heq
  exact Subtype.ext ((div_left_inj' hC.ne').mp ht)
-- End of comparisonOnStrip_isSmoothEmbedding

/-- One sufficiently late record supplies an embedding on the entire requested
strip, and every subsequent record supplies one too. -/
theorem eventually_comparisonOnStrip_isSmoothEmbedding {Q : ℕ → ℝ}
    (hQ : Tendsto Q atTop atTop) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ j in atTop, IsSmoothEmbedding Isrc Itgt ∞
      (comparisonOnStrip (a * Real.sqrt (Q j)) B) := by
  have hC : Tendsto (fun j => a * Real.sqrt (Q j)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hQ).const_mul_atTop ha
  filter_upwards [hC.eventually_gt_atTop 0, hC.eventually_ge_atTop (B / Real.pi)] with j hj hB
  exact comparisonOnStrip_isSmoothEmbedding hj (by
    have hh := (div_le_iff₀ Real.pi_pos).mp hB
    linarith [mul_comm Real.pi (a * Real.sqrt (Q j))])
-- End of eventually_comparisonOnStrip_isSmoothEmbedding

private theorem closedProduct_regular_pairing {T a t : ℝ} (hT : 0 < T) (ha : 0 < a)
    (ht : t < T) (s : ℝ) (hs : s < 1) (x : SphereTwo) (z : CircleOne)
    (v w : TangentSpace I₂ x) (b c : TangentSpace I₁ z) :
    let Q := (T - t)⁻¹
    Q * ((closedProductFlow hT ha).base.metric (t + s / Q)).inner (x,z) (v,b) (w,c) =
      2 * (1 - s) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w +
        Q * a ^ 2 * (roundMetric (E := Plane) (n := 1)).inner z b c := by
  let Q := (T - t)⁻¹
  let u := t + s / Q
  have hQ : 0 < Q := inv_pos.mpr (sub_pos.mpr ht)
  have hbase : Q * (T - t) = 1 := inv_mul_cancel₀ (sub_pos.mpr ht).ne'
  have hscale : Q * (T - u) = 1 - s := by
    dsimp only [u]
    field_simp [hQ.ne']
    linarith
  have hu : u < T := by
    by_contra! hneg
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hQ.le (sub_nonpos.mpr hneg)
    linarith
  let Q' := (T - u)⁻¹
  have hQ' : Q' ≠ 0 := (inv_pos.mpr (sub_pos.mpr hu)).ne'
  have h := closedProduct_rescaled_pairing hT ha hu 0 (le_refl 0) x z v w b c
  dsimp only at h
  rw [closedProduct_scalar hT ha hu] at h
  simp only [zero_div, add_zero, sub_zero, mul_one] at h
  let V := ((closedProductFlow hT ha).base.metric u).inner (x,z) (v,b) (w,c)
  let S := (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w
  let L := (roundMetric (E := Plane) (n := 1)).inner z b c
  change Q' * V = 2 * S + Q' * a ^ 2 * L at h
  change Q * V = 2 * (1 - s) * S + Q * a ^ 2 * L
  have hratio : Q / Q' = 1 - s := by simp only [Q', div_inv_eq_mul]; exact hscale
  calc Q * V = (Q / Q') * (Q' * V) := by field_simp
       _ = 2 * (Q / Q') * S + Q * a ^ 2 * L := by rw [h]; field_simp
       _ = _ := by rw [hratio]

/-- The same geometric comparison map pulls the rescaled closed-product
metric back to the shrinking cylinder metric for all rescaled times s < 1. -/
theorem closedProduct_strip_pullback {T a t : ℝ} (hT : 0 < T) (ha : 0 < a) (ht : t < T) :
    let Q := (T - t)⁻¹
    let Φ := stripComparison (a * Real.sqrt Q)
    ∀ s : ℝ, s < 1 → ∀ (x : SphereTwo) (y : ℝ) (v w : TangentSpace I₂ x) (b c : ℝ),
      Q * ((closedProductFlow hT ha).base.metric (t + s / Q)).inner (Φ (x,y))
        (mfderiv Isrc Itgt Φ (x,y) (v,b)) (mfderiv Isrc Itgt Φ (x,y) (w,c)) =
      2 * (1 - s) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w +
        b * c := by
  dsimp only
  intro s hs x y v w b c
  let Q := (T - t)⁻¹
  let C := a * Real.sqrt Q
  let z := unitCircleCover (y / C)
  let L := mfderiv 𝓘(ℝ) I₁ unitCircleCover (y / C)
  rw [strip_differential, strip_differential]
  have h := closedProduct_regular_pairing hT ha ht s hs x z v w (L (b / C)) (L (c / C))
  refine h.trans ?_
  congr 1
  rw [show (roundMetric (E := Plane) (n := 1)).inner z (L (b / C)) (L (c / C)) =
    (b / C) * (c / C) from unitCircleCover_pairing _ _ _]
  have hQ : 0 < Q := inv_pos.mpr (sub_pos.mpr ht)
  have hroot := Real.sq_sqrt hQ.le
  change Q * a ^ 2 * (b / (a * Real.sqrt Q) * (c / (a * Real.sqrt Q))) = b * c
  field_simp [ha.ne', (Real.sqrt_pos.mpr hQ).ne']
  linear_combination -(b * c) * hroot
-- End of closedProduct_strip_pullback

/-- The marked comparison preserves the angular base point on every strip. -/
theorem stripComparison_at_mark (C : ℝ) (x : SphereTwo) :
    stripComparison C (x,0) = (x, unitCircleCover 0) := by
  simp [stripComparison]
-- End of stripComparison_at_mark

/-- Precisely these rescaled times belong to the original Ricci flow,
including the initial slice and excluding the singular endpoint. -/
theorem cylinder_original_time_iff {T t : ℝ} (ht : t < T) (s : ℝ) :
    let Q := (T - t)⁻¹
    t + s / Q ∈ Ico 0 T ↔ -(Q * t) ≤ s ∧ s < 1 := by
  let Q := (T - t)⁻¹
  have hQ : 0 < Q := inv_pos.mpr (sub_pos.mpr ht)
  have hscale : (T - t) * Q = 1 := mul_inv_cancel₀ (sub_pos.mpr ht).ne'
  change 0 ≤ t + s / Q ∧ t + s / Q < T ↔ -(Q * t) ≤ s ∧ s < 1
  constructor
  · rintro ⟨hl, hr⟩
    have h1 := (le_div_iff₀ hQ).mp (show -t ≤ s / Q by linarith)
    have h2 := (div_lt_iff₀ hQ).mp (show s / Q < T - t by linarith)
    rw [hscale] at h2
    exact ⟨by linarith [mul_comm t Q], h2⟩
  · rintro ⟨hl, hr⟩
    have h1 := (le_div_iff₀ hQ).mpr (show -t * Q ≤ s by linarith [mul_comm t Q])
    have h2 := (div_lt_iff₀ hQ).mpr (show s < (T - t) * Q by rw [hscale]; exact hr)
    exact ⟨by linarith, by linarith⟩
-- End of cylinder_original_time_iff

set_option backward.isDefEq.respectTransparency false in
private theorem restricted_differential (C B : ℝ) (x : SphereTwo) (y : axialInterval B)
    (v : TangentSpace I₂ x) (b : ℝ) :
    mfderiv Isrc Itgt (comparisonOnStrip C B) (x,y) (v,b) =
      mfderiv Isrc Itgt (stripComparison C) (x,(y : ℝ)) (v,b) := by
  let inc : SphereTwo × axialInterval B → SphereTwo × ℝ := Prod.map id Subtype.val
  have hi : ContMDiff Isrc Isrc ∞ inc := contMDiff_id.prodMap contMDiff_subtype_val
  have hmap : ContMDiff Isrc Itgt ∞ (stripComparison C) :=
    contMDiff_id.prodMap (calibrated_smooth C)
  have hsub : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : axialInterval B → ℝ) := contMDiff_subtype_val
  have hinc : mfderiv Isrc Isrc inc (x,y) (v,b) = (v,b) := by
    change mfderiv Isrc Isrc (Prod.map (id : SphereTwo → SphereTwo)
      (Subtype.val : axialInterval B → ℝ)) (x,y) (v,b) = _
    rw [mfderiv_prodMap mdifferentiableAt_id (hsub.mdifferentiableAt (by simp)),
      mfderiv_id]
    exact Prod.ext rfl (mfderiv_subtype_val_apply (axialInterval B) y b)
  have h := mfderiv_comp_apply (f := inc) (g := stripComparison C) (x,y)
    (hmap.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)) (v,b)
  rw [hinc] at h
  exact h

/-- The exact bilinear identity uses the differential of the restricted
comparison map itself, on every open strip and simultaneously in s < 1. -/
theorem comparisonOnStrip_pullback {T a t : ℝ} (hT : 0 < T) (ha : 0 < a) (ht : t < T) (B : ℝ) :
    let Q := (T - t)⁻¹
    let Φ := comparisonOnStrip (a * Real.sqrt Q) B
    ∀ s : ℝ, s < 1 → ∀ (x : SphereTwo) (y : axialInterval B)
      (v w : TangentSpace I₂ x) (b c : ℝ),
      Q * ((closedProductFlow hT ha).base.metric (t + s / Q)).inner (Φ (x,y))
        (mfderiv Isrc Itgt Φ (x,y) (v,b)) (mfderiv Isrc Itgt Φ (x,y) (w,c)) =
      2 * (1 - s) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w +
        b * c := by
  dsimp only
  intro s hs x y v w b c
  rw [restricted_differential, restricted_differential]
  exact closedProduct_strip_pullback hT ha ht s hs x (y : ℝ) v w b c
-- End of comparisonOnStrip_pullback

/-- At genuine scalar-record marks tending to extinction, one pointed comparison
embedding eventually works on the whole chosen strip and time window. -/
theorem eventually_closedProduct_record_window {T a : ℝ} (hT : 0 < T) (ha : 0 < a)
    (times : ℕ → ℝ) (ht : ∀ j, times j ∈ Ico 0 T) (hlim : Tendsto times atTop (𝓝 T))
    (mark : SphereTwo) {B : ℝ} (hB : 0 < B) (left right : ℝ) (hr : right < 1) :
    let Q := fun j => (closedProductFlow hT ha).scalar (times j) (mark, unitCircleCover 0)
    ∀ᶠ j in atTop,
      let Φ := comparisonOnStrip (a * Real.sqrt (Q j)) B
      IsSmoothEmbedding Isrc Itgt ∞ Φ ∧
      Φ (mark, ⟨0, neg_lt_zero.mpr hB, hB⟩) = (mark, unitCircleCover 0) ∧
      ∀ s ∈ Icc left right, times j + s / Q j ∈ Ico 0 T ∧
        ∀ (x : SphereTwo) (y : axialInterval B) (v w : TangentSpace I₂ x) (b c : ℝ),
          Q j * ((closedProductFlow hT ha).base.metric (times j + s / Q j)).inner (Φ (x,y))
            (mfderiv Isrc Itgt Φ (x,y) (v,b)) (mfderiv Isrc Itgt Φ (x,y) (w,c)) =
          (PDE.RicciFlow.shrinkingCylinderMetric s).inner (x, (y : ℝ)) (v,b) (w,c) := by
  let Q (j : ℕ) := (T - times j)⁻¹
  have hscale : (fun j => (closedProductFlow hT ha).scalar (times j) (mark, unitCircleCover 0)) =
      Q := funext fun j => closedProduct_scalar hT ha (ht j).2 _
  rw [hscale]
  dsimp only
  have hdist : Tendsto (fun j => T - times j) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_const_nhds (x := T)).sub hlim,
      .of_forall fun j => sub_pos.mpr (ht j).2⟩
  have hQ : Tendsto Q atTop atTop := tendsto_inv_nhdsGT_zero.comp hdist
  filter_upwards [eventually_comparisonOnStrip_isSmoothEmbedding hQ ha B,
    hQ.eventually_ge_atTop ((1 - left) / T)] with j hemb hlarge
  refine ⟨hemb, stripComparison_at_mark _ mark, fun s hs => ⟨?_, ?_⟩⟩
  · apply (cylinder_original_time_iff (ht j).2 s).mpr
    have h1 : (T - times j) * Q j = 1 := mul_inv_cancel₀ (sub_pos.mpr (ht j).2).ne'
    have h2 : 1 - left ≤ Q j * T := (div_le_iff₀ hT).mp hlarge
    change -(Q j * times j) ≤ s ∧ s < 1
    exact ⟨by nlinarith [hs.1], hs.2.trans_lt hr⟩
  · intro x y v w b c
    refine (comparisonOnStrip_pullback hT ha (ht j).2 B s (hs.2.trans_lt hr) x y v w b c).trans ?_
    exact (PDE.RicciFlow.shrinkingCylinderMetric_inner (hs.2.trans_lt hr)
      (x, (y : ℝ)) (v,b) (w,c)).symm
-- End of eventually_closedProduct_record_window

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature

/-- The actual comparison cylinder is complete and has scalar 1/(1-s).
Its unit axial direction detects trace-free Ricci at the terminal mark. -/
theorem shrinkingCylinder_record_witness (mark : SphereTwo) :
    (∀ s : ℝ, s < 1 →
      RiemannianMetricComplete (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) s) ∧
      ∀ p : SphereTwo × ℝ, metricScalarAt (shrinkingCylinderMetric s) p = (1 - s)⁻¹) ∧
    let h := shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) 0
    let p : SphereTwo × ℝ := (mark, 0)
    let Z : TangentSpace Isrc p := (0, 1)
    h.inner p Z Z = 1 ∧ metricScalarAt h p = 1 ∧ ricciTensor h p Z Z = 0 ∧
      ricciTensor h p Z Z - metricScalarAt h p / 3 * h.inner p Z Z = -(1 / 3 : ℝ) := by
  refine ⟨fun s hs => ⟨shrinkingCylinderMetric_complete s, shrinkingCylinderMetric_scalar hs⟩,
    ?_⟩
  let p : SphereTwo × ℝ := (mark, 0)
  let Z : TangentSpace Isrc p := (0, 1)
  let h := shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) 0
  have hz : (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner mark 0 0 = 0 :=
    (roundMetric.inner mark (0 : TangentSpace I₂ mark)).map_zero
  have hh : h.inner p Z Z = 1 := (shrinkingCylinderMetric_inner zero_lt_one p Z Z).trans (by
    change 2 * (1 - 0) * (roundMetric.inner mark 0 0) + 1 * 1 = 1
    rw [hz]
    norm_num)
  have hR : metricScalarAt h p = 1 := shrinkingCylinderMetric_scalar_zero p
  have hRic : ricciTensor h p Z Z = 0 := (ricciTensor_shrinkingCylinderMetric 0 p Z Z).trans hz
  refine ⟨hh, hR, hRic, ?_⟩
  change ricciTensor h p Z Z - metricScalarAt h p / 3 * h.inner p Z Z = _
  rw [hh, hR, hRic]
  ring
-- End of shrinkingCylinder_record_witness

open DifferentialGeometry.Tensor0SBundle

/-- The norm of the actual trace-free Ricci tensor on the comparison cylinder,
at every regular time and every point. At the record time its square is 1/6. -/
theorem shrinkingCylinder_record_defect {s : ℝ} (hs : s < 1) (p : SphereTwo × ℝ) :
    let g := shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) s
    let R := metricScalarAt g p
    normSq0S g p 2 (metricRicciAt g p - (R / 3) • Operator.metricTensor0S g p) = R ^ 2 / 6 := by
  let D := RealTimeInterval.closedOpen (s - 1) 1 (by linarith)
  let S : SolutionOn (I := (𝓡 2).prod 𝓘(ℝ)) (M := SphereTwo × ℝ) D :=
    { base.metric := shrinkingCylinderMetric }
  have hS : IsSolutionOn S := shrinkingCylinderMetric_isSolutionOn_interval (by linarith) le_rfl
  let τ : D.RegularTime := ⟨s, by exact ⟨by linarith, hs⟩⟩
  have hheat := scalarEvolution_of_isSolution S hS (flowG S) (fun _ => rfl) (fun _ => rfl) τ p
  have hR (u : ℝ) (hu : u < 1) (q : SphereTwo × ℝ) : S.scalar u q = (1 - u)⁻¹ :=
    shrinkingCylinderMetric_scalar hu q
  have hlap : laplacianAt (flowG S) s (S.scalar s) p = 0 := by
    rw [show S.scalar s = fun _ => (1 - s)⁻¹ from funext (hR _ hs)]
    exact Operator.laplacian_const _ _ _ _
  change HasDerivWithinAt (fun u => S.scalar u p)
    (laplacianAt (flowG S) s (S.scalar s) p + 2 * normSq0S (S.family.metric s) p 2 (S.ricci s p))
    (Ico (s - 1) 1) s at hheat
  rw [hlap, zero_add] at hheat
  have hexact : HasDerivAt (fun u : ℝ => (1 - u)⁻¹) ((1 - s)⁻¹ ^ 2) s := by
    apply (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).inv
      (sub_pos.mpr hs).ne').congr_deriv
    simp [div_eq_mul_inv]
  have hactual : HasDerivAt (fun u => S.scalar u p) ((1 - s)⁻¹ ^ 2) s :=
    hexact.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Iio.mem_nhds hs] with u hu
      exact hR u hu p)
  have hn := hheat.hasDerivAt (Ico_mem_nhds (by linarith : s - 1 < s) hs) |>.unique hactual
  change 2 * normSq0S (shrinkingCylinderMetric s) p 2 (metricRicciAt _ p) = (1 - s)⁻¹ ^ 2 at hn
  dsimp only
  rw [normSq0S_sub_smul_metricTensor0S, ← metricScalarAt_def, shrinkingCylinderMetric_scalar hs]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  rw [hdim]
  push_cast
  linarith
-- End of shrinkingCylinder_record_defect
end RicciFlow.CylinderRecords
