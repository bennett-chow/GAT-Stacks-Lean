/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section09

/-!
# The slow comparison metric `g_*` (Section 9, Lemma `lem:slow-reference`)

This file builds the explicit non-vacuous smooth Riemannian metric family `slowReferenceMetric`
matching `slowReferenceCoeff a (1 - t)` on the manuscript's domain `t ∈ [0, 1)`
(`paper/generic-type-i.tex`, lines 5185--5197, Lemma `lem:slow-reference`), proves the basic
coefficient bounds (`1 ≤ V`, `V ≤ 1 + C a log(1/λ)`, smoothness), and records negative regressions
showing why the manuscript's `t ∈ [0, 1)` domain (`no_slowReferenceMetric_family`) and dual
bound `|dx|² = V⁻¹ ≤ 1` (`not_slowReferenceMetric_radial_le`) are essential.

The full proof `GenericTypeI.lem_slow_reference : GenericTypeI.LemSlowReferenceStatement` is in
`GenericTypeI/SlowBranch/SlowReferenceClose.lean`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set Topology
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Topology
open DifferentialGeometry.SpaceOfMetrics

/-- The comparison coefficient in coordinates: `g_* = V dx² + U g_S`
(manuscript lines 5180--5183). -/
lemma slowReferenceCoeff_apply (a lam : ℝ) (p : Cyl)
    (v w : TangentSpace CylModel p) :
    slowReferenceCoeff a lam p v w =
      slowReferenceV a lam p.2 * (v.2 * w.2) +
        slowReferenceU a lam p.2 * sphereGS p.1 v.1 w.1 := rfl

/-- The radial component of `g_*` is `V`. -/
lemma slowReferenceCoeff_radial (a lam : ℝ) (p : Cyl) :
    slowReferenceCoeff a lam p
      (show TangentSpace CylModel p from (0, 1))
      (show TangentSpace CylModel p from (0, 1)) = slowReferenceV a lam p.2 := by
  rw [show slowReferenceCoeff a lam p
      (show TangentSpace CylModel p from (0, 1))
      (show TangentSpace CylModel p from (0, 1)) =
      slowReferenceV a lam p.2 * ((1 : ℝ) * 1) +
        slowReferenceU a lam p.2 * sphereGS p.1
          (0 : EuclideanSpace ℝ (Fin 2)) 0 from rfl]
  simp

lemma slowReferenceU_zero_zero (a : ℝ) : slowReferenceU a 0 0 = 0 := by
  simp [slowReferenceU]

lemma slowReferenceV_zero_zero (a : ℝ) : slowReferenceV a 0 0 = 1 := by
  simp [slowReferenceV]

lemma slowReferenceV_one (a x : ℝ) : slowReferenceV a 1 x = 1 := by
  simp [slowReferenceV]

/-- `U > 0` on the manuscript's domain. -/
lemma slowReferenceU_pos {a lam x : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam : 0 < lam) : 0 < slowReferenceU a lam x := by
  rw [slowReferenceU]
  have hc : 0 < 1 - 2 * a := by linarith
  positivity

/-- On `0 < λ < 1` the coefficient `V` is strictly larger than `1`.  This is the corrected
form of the manuscript's `|dx|² ≤ 1`: the radial component is `V`, while `|dx|² = V⁻¹`. -/
lemma slowReferenceV_gt_one {a lam x : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) : 1 < slowReferenceV a lam x := by
  set c : ℝ := 1 - 2 * a with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  set b : ℝ := a * x ^ 2 / c with hbdef
  have hb0 : 0 ≤ b := by rw [hbdef]; positivity
  have hA : 0 < lam + b := by linarith
  have hB : 0 < 1 + b := by linarith
  set y : ℝ := (1 + b) / (lam + b) with hydef
  have hypos : 0 < y := by rw [hydef]; positivity
  have hygt1 : 1 < y := by
    rw [hydef, one_lt_div hA]
    linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hypos
  have hbA_lt : b / (lam + b) < 1 := by
    rw [div_lt_one hA]
    linarith
  have hyinv_lt : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hygt1
  have hone_sub_pos : 0 < 1 - y⁻¹ := by linarith
  have hstrict : (b / (lam + b)) * (1 - y⁻¹) < 1 - y⁻¹ := by
    calc (b / (lam + b)) * (1 - y⁻¹) < 1 * (1 - y⁻¹) :=
          mul_lt_mul_of_pos_right hbA_lt hone_sub_pos
      _ = 1 - y⁻¹ := one_mul _
  have hcalc : (b / (lam + b)) * (1 - y⁻¹) =
      b * (1 - lam) / ((1 + b) * (lam + b)) := by
    rw [hydef]
    field_simp [ne_of_gt hA, ne_of_gt hB]
    ring
  have hmain : b * (1 - lam) / ((1 + b) * (lam + b)) < Real.log y := by
    rw [← hcalc]
    exact hstrict.trans_le hlog
  have hfrac : b / (1 + b) - b / (lam + b) =
      -(b * (1 - lam) / ((1 + b) * (lam + b))) := by
    field_simp [ne_of_gt hA, ne_of_gt hB]
    ring
  have hg : 0 < Real.log y + b / (1 + b) - b / (lam + b) := by
    rw [show Real.log y + b / (1 + b) - b / (lam + b) =
        Real.log y + (b / (1 + b) - b / (lam + b)) by ring, hfrac]
    linarith
  have hcoef : 0 < 4 * a / c := by positivity
  have hV : slowReferenceV a lam x =
      1 + (4 * a / c) * (Real.log y + b / (1 + b) - b / (lam + b)) := rfl
  rw [hV]
  nlinarith [mul_pos hcoef hg]

/-- `1 ≤ V` on `0 < λ ≤ 1`. -/
lemma one_le_slowReferenceV {a lam x : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) : 1 ≤ slowReferenceV a lam x := by
  rcases lt_or_eq_of_le hlam1 with hlt | heq
  · exact (slowReferenceV_gt_one ha ha' hlam0 hlt).le
  · subst heq
    rw [slowReferenceV_one]

/-- The upper bound `V ≤ 1 + 5 a log(1/λ)` of the manuscript
(lines 5202--5204, with an explicit absolute constant). -/
lemma slowReferenceV_le {a lam x : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    slowReferenceV a lam x ≤ 1 + 5 * a * Real.log (1 / lam) := by
  set c : ℝ := 1 - 2 * a with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hc45 : (4 : ℝ) / 5 ≤ c := by rw [hcdef]; linarith
  set b : ℝ := a * x ^ 2 / c with hbdef
  have hb0 : 0 ≤ b := by rw [hbdef]; positivity
  have hA : 0 < lam + b := by linarith
  have hB : 0 < 1 + b := by linarith
  set y : ℝ := (1 + b) / (lam + b) with hydef
  have hypos : 0 < y := by rw [hydef]; positivity
  have hy_le : y ≤ 1 / lam := by
    rw [hydef, div_le_iff₀ hA]
    have hmul : (1 / lam) * (lam + b) = 1 + b / lam := by
      field_simp [ne_of_gt hlam0]
    rw [hmul]
    have hb_le : b ≤ b / lam := by
      rw [le_div_iff₀ hlam0]
      nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hlam1)]
    linarith
  have hlog_le : Real.log y ≤ Real.log (1 / lam) := by
    refine Real.log_le_log hypos hy_le
  have hfrac_le : b / (1 + b) ≤ b / (lam + b) := by
    rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
    · rw [← hb_eq]
      simp
    · rw [div_le_div_iff_of_pos_left hb_pos hB hA]
      linarith
  have hg_le : Real.log y + b / (1 + b) - b / (lam + b) ≤
      Real.log (1 / lam) := by linarith
  have hlog_nonneg : 0 ≤ Real.log (1 / lam) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hlam0]
    linarith
  have hcoef_le : 4 * a / c ≤ 5 * a := by
    have h4c : 4 / c ≤ 5 := by
      rw [div_le_iff₀ hc]
      nlinarith
    calc 4 * a / c = a * (4 / c) := by ring
      _ ≤ a * 5 := mul_le_mul_of_nonneg_left h4c ha.le
      _ = 5 * a := by ring
  have hcoef_nonneg : 0 ≤ 4 * a / c := by positivity
  have hV : slowReferenceV a lam x =
      1 + (4 * a / c) * (Real.log y + b / (1 + b) - b / (lam + b)) := rfl
  rw [hV]
  have h1 : (4 * a / c) * (Real.log y + b / (1 + b) - b / (lam + b)) ≤
      (4 * a / c) * Real.log (1 / lam) :=
    mul_le_mul_of_nonneg_left hg_le hcoef_nonneg
  have h2 : (4 * a / c) * Real.log (1 / lam) ≤
      5 * a * Real.log (1 / lam) :=
    mul_le_mul_of_nonneg_right hcoef_le hlog_nonneg
  linarith

/-- A base point of the round sphere. -/
def sphereBase : SpatialNeckSphere :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

lemma sphereBase_nonempty : Nonempty SpatialNeckSphere := ⟨sphereBase⟩

lemma single_sphere_ne_zero :
    (show TangentSpace (𝓡 2) sphereBase from
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
  intro h
  have hinner : inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 1 := by
    simp
  have h' : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 := h
  rw [h'] at hinner
  simp at hinner

/-- At `λ = 0` and `x = 0` the coefficient is degenerate on every spherical vector. -/
lemma slowReferenceCoeff_degenerate (a : ℝ) :
    slowReferenceCoeff a 0 (sphereBase, 0)
      (show TangentSpace CylModel (sphereBase, 0) from
        ((EuclideanSpace.single 0 (1 : ℝ), 0) : EuclideanSpace ℝ (Fin 2) × ℝ))
      (show TangentSpace CylModel (sphereBase, 0) from
        ((EuclideanSpace.single 0 (1 : ℝ), 0) : EuclideanSpace ℝ (Fin 2) × ℝ)) = 0 := by
  rw [slowReferenceCoeff_apply]
  simp [slowReferenceU_zero_zero, slowReferenceV_zero_zero]

/-- There is no smooth Riemannian metric family whose inner products are the comparison
coefficients for *all* real times.  The obstruction is the degeneration at `λ = 0`. -/
theorem no_slowReferenceMetric_family (a : ℝ) :
    ¬ ∃ gstar : ℝ → SmoothRiemannianMetric CylModel Cyl,
      ∀ (t : ℝ) (p : Cyl) (v w : TangentSpace CylModel p),
        (gstar t).inner p v w = slowReferenceCoeff a (1 - t) p v w := by
  rintro ⟨gstar, h⟩
  let s : SpatialNeckSphere := sphereBase
  let v : TangentSpace (𝓡 2) s :=
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
  have hv : v ≠ 0 := by
    dsimp [v, s]
    exact single_sphere_ne_zero
  let w : TangentSpace CylModel (s, (0 : ℝ)) := (v, (0 : ℝ))
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    have hfst := congrArg (fun z : TangentSpace CylModel (s, (0 : ℝ)) => z.1) hw0
    dsimp [w] at hfst
    exact hfst
  have hzero : (gstar 1).inner (s, (0 : ℝ)) w w = 0 := by
    have h1 := h 1 (s, (0 : ℝ)) w w
    rw [show (1 : ℝ) - 1 = 0 by norm_num] at h1
    rw [h1]
    rw [slowReferenceCoeff_apply]
    simp [w, slowReferenceU_zero_zero, slowReferenceV_zero_zero]
  have hpos := (gstar 1).pos (s, (0 : ℝ)) w hw
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

/-- The coefficient's radial component `V = g_*(∂_x, ∂_x)` strictly exceeds `1` on `0 < λ < 1`
(matching `|dx|² = V⁻¹ ≤ 1`, i.e. `1 ≤ V`). -/
lemma radialComponent_gt_one {a lam : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (p : Cyl) :
    1 < slowReferenceCoeff a lam p
      (show TangentSpace CylModel p from (0, 1))
      (show TangentSpace CylModel p from (0, 1)) := by
  rw [slowReferenceCoeff_radial]
  exact slowReferenceV_gt_one ha ha' hlam0 hlam1

/-- The radial lower bound `1 ≤ g_*(∂_x, ∂_x)` on `t ∈ [0, 1)`. -/
theorem lem_slow_reference_fixed_radial :
    ∀ (a : ℝ), 0 < a → a ≤ 1 / 10 →
      ∀ gstar : ℝ → SmoothRiemannianMetric CylModel Cyl,
        (∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ (p : Cyl) (v w : TangentSpace CylModel p),
          (gstar t).inner p v w = slowReferenceCoeff a (1 - t) p v w) →
        ∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ p : Cyl,
          1 ≤ (gstar t).inner p (0, 1) (0, 1) := by
  intro a ha ha' gstar h t ht p
  rw [h t ht p (show TangentSpace CylModel p from (0, 1))
    (show TangentSpace CylModel p from (0, 1))]
  rw [slowReferenceCoeff_radial]
  exact one_le_slowReferenceV ha ha' (sub_pos.mpr ht.2) (by linarith [ht.1])

/-! ## Smoothness of the comparison coefficients

The non-vacuity witness `slowReferenceMetric` is a smooth Riemannian metric built from the
coefficients `slowReferenceV` and `slowReferenceU`; smoothness in the axial coordinate is the
main analytic input. -/

lemma contDiff_slowReferenceU (a lam : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => slowReferenceU a lam x) := by
  unfold slowReferenceU
  fun_prop

lemma contDiff_slowReferenceV {a lam : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam : 0 < lam) :
    ContDiff ℝ ∞ (fun x : ℝ => slowReferenceV a lam x) := by
  have hc : 0 < 1 - 2 * a := by linarith
  have hb : ∀ x : ℝ, 0 ≤ a * x ^ 2 / (1 - 2 * a) := by
    intro x
    positivity
  have hfun : (fun x : ℝ => slowReferenceV a lam x) = fun x : ℝ =>
      1 + (4 * a / (1 - 2 * a)) *
        (Real.log ((1 + a * x ^ 2 / (1 - 2 * a)) / (lam + a * x ^ 2 / (1 - 2 * a)))
          + (a * x ^ 2 / (1 - 2 * a)) / (1 + a * x ^ 2 / (1 - 2 * a))
          - (a * x ^ 2 / (1 - 2 * a)) / (lam + a * x ^ 2 / (1 - 2 * a))) := by
    funext x
    simp only [slowReferenceV]
  rw [hfun]
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => 1 + a * x ^ 2 / (1 - 2 * a)) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => lam + a * x ^ 2 / (1 - 2 * a)) := by fun_prop
  have h3 : ContDiff ℝ ∞ (fun x : ℝ => a * x ^ 2 / (1 - 2 * a)) := by fun_prop
  have h1ne : ∀ x : ℝ, (1 + a * x ^ 2 / (1 - 2 * a)) ≠ 0 :=
    fun x => ne_of_gt (by linarith [hb x])
  have h2ne : ∀ x : ℝ, (lam + a * x ^ 2 / (1 - 2 * a)) ≠ 0 :=
    fun x => ne_of_gt (by linarith [hb x])
  have hlog : ContDiff ℝ ∞ (fun x : ℝ =>
      Real.log ((1 + a * x ^ 2 / (1 - 2 * a)) / (lam + a * x ^ 2 / (1 - 2 * a)))) :=
    ContDiff.log (h1.div h2 h2ne)
      (fun x => ne_of_gt (div_pos (by linarith [hb x]) (by linarith [hb x])))
  have hdiv1 : ContDiff ℝ ∞ (fun x : ℝ =>
      (a * x ^ 2 / (1 - 2 * a)) / (1 + a * x ^ 2 / (1 - 2 * a))) :=
    h3.div h1 h1ne
  have hdiv2 : ContDiff ℝ ∞ (fun x : ℝ =>
      (a * x ^ 2 / (1 - 2 * a)) / (lam + a * x ^ 2 / (1 - 2 * a))) :=
    h3.div h2 h2ne
  have hmain : ContDiff ℝ ∞ (fun x : ℝ =>
      Real.log ((1 + a * x ^ 2 / (1 - 2 * a)) / (lam + a * x ^ 2 / (1 - 2 * a)))
        + (a * x ^ 2 / (1 - 2 * a)) / (1 + a * x ^ 2 / (1 - 2 * a))
        - (a * x ^ 2 / (1 - 2 * a)) / (lam + a * x ^ 2 / (1 - 2 * a))) :=
    (hlog.add hdiv1).sub hdiv2
  have hmul : ContDiff ℝ ∞ (fun x : ℝ => (4 * a / (1 - 2 * a)) *
      (Real.log ((1 + a * x ^ 2 / (1 - 2 * a)) / (lam + a * x ^ 2 / (1 - 2 * a)))
        + (a * x ^ 2 / (1 - 2 * a)) / (1 + a * x ^ 2 / (1 - 2 * a))
        - (a * x ^ 2 / (1 - 2 * a)) / (lam + a * x ^ 2 / (1 - 2 * a)))) :=
    contDiff_const.mul hmain
  simpa only [Pi.add_apply, Pi.mul_apply] using contDiff_const.add hmul

lemma contMDiff_slowReferenceV_snd {a lam : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam : 0 < lam) :
    ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ (fun p : Cyl => slowReferenceV a lam p.2) :=
  (contDiff_slowReferenceV ha ha' hlam).contMDiff.comp contMDiff_snd

lemma contMDiff_slowReferenceU_snd (a lam : ℝ) :
    ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ (fun p : Cyl => slowReferenceU a lam p.2) :=
  (contDiff_slowReferenceU a lam).contMDiff.comp contMDiff_snd

/-! ## Smooth sections of the cylinder's tangent bundle

The proofs follow DG's `unitCylinder_*` lemmas
(`DifferentialGeometry/Geometry/Metric/Product/UnitCylinderMetric.lean`), which are private. -/

lemma contMDiff_vertical_section
    (Y : ContMDiffSection CylModel CylinderModelSpace ∞
      (TangentSpace CylModel : Cyl → Type _)) :
    ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ (fun p : Cyl => (Y p).2) := by
  have hf : ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ (Prod.snd : Cyl → ℝ) := contMDiff_snd
  have ht' : ContMDiff CylModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : Cyl => TotalSpace.mk' ℝ
        (E := TangentSpace 𝓘(ℝ, ℝ)) p.2
        (mfderiv CylModel 𝓘(ℝ, ℝ) Prod.snd p (Y p))) :=
    (hf.contMDiff_tangentMap (le_refl _)).comp Y.contMDiff
  have heq : (fun p : Cyl => TotalSpace.mk' ℝ
      (E := TangentSpace 𝓘(ℝ, ℝ)) p.2
      (mfderiv CylModel 𝓘(ℝ, ℝ) Prod.snd p (Y p))) =
      (fun p : Cyl => TotalSpace.mk' ℝ
        (E := TangentSpace 𝓘(ℝ, ℝ)) p.2 (Y p).2) := by
    funext p
    rw [mfderiv_snd]
    rfl
  have ht : ContMDiff CylModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : Cyl => TotalSpace.mk' ℝ
        (E := TangentSpace 𝓘(ℝ, ℝ)) p.2 (Y p).2) := by
    rw [heq] at ht'
    exact ht'
  intro p
  have hp := ht p
  rw [contMDiffAt_totalSpace] at hp
  simpa only [trivializationAt_model_space_apply] using hp.2

lemma contMDiff_horizontal_section
    (Y : ContMDiffSection CylModel CylinderModelSpace ∞
      (TangentSpace CylModel : Cyl → Type _)) :
    ContMDiff CylModel ((𝓡 2).prod 𝓘(ℝ, SphereModelSpace)) ∞
      (fun p : Cyl => TotalSpace.mk' SphereModelSpace
        (E := TangentSpace (𝓡 2)) p.1 (Y p).1) := by
  have hf : ContMDiff CylModel (𝓡 2) ∞
      (Prod.fst : Cyl → SpatialNeckSphere) := contMDiff_fst
  have ht : ContMDiff CylModel ((𝓡 2).prod 𝓘(ℝ, SphereModelSpace)) ∞
      (fun p : Cyl => TotalSpace.mk' SphereModelSpace
        (E := TangentSpace (𝓡 2)) p.1
        (mfderiv CylModel (𝓡 2) Prod.fst p (Y p))) :=
    (hf.contMDiff_tangentMap (le_refl _)).comp Y.contMDiff
  have heq : (fun p : Cyl => TotalSpace.mk' SphereModelSpace
      (E := TangentSpace (𝓡 2)) p.1
      (mfderiv CylModel (𝓡 2) Prod.fst p (Y p))) =
      (fun p : Cyl => TotalSpace.mk' SphereModelSpace
        (E := TangentSpace (𝓡 2)) p.1 (Y p).1) := by
    funext p
    rw [mfderiv_fst]
    rfl
  rw [heq] at ht
  exact ht

lemma contMDiff_roundMetric_eval
    (Y W : ContMDiffSection CylModel CylinderModelSpace ∞
      (TangentSpace CylModel : Cyl → Type _)) :
    ContMDiff CylModel 𝓘(ℝ, ℝ) ∞
      (fun p : Cyl =>
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p.1
          (Y p).1 (W p).1) := by
  have hv := contMDiff_horizontal_section Y
  have hw := contMDiff_horizontal_section W
  have hg : ContMDiff CylModel
      ((𝓡 2).prod 𝓘(ℝ, SphereModelSpace →L[ℝ] SphereModelSpace →L[ℝ] ℝ)) ∞
      (fun p : Cyl => TotalSpace.mk'
        (SphereModelSpace →L[ℝ] SphereModelSpace →L[ℝ] ℝ)
        (E := fun y : SpatialNeckSphere =>
          TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ)
        p.1 ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p.1)) :=
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).contMDiff.comp contMDiff_fst
  have htotal : ContMDiff CylModel ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : Cyl => TotalSpace.mk' ℝ
        (E := Bundle.Trivial SpatialNeckSphere ℝ) p.1
        ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p.1
          (Y p).1 (W p).1)) :=
    ContMDiff.clm_bundle_apply₂
      (E₁ := fun y : SpatialNeckSphere => TangentSpace (𝓡 2) y)
      (E₂ := fun y : SpatialNeckSphere => TangentSpace (𝓡 2) y)
      (E₃ := fun _ : SpatialNeckSphere => ℝ)
      (b := fun p : Cyl => p.1)
      (ψ := fun p : Cyl =>
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p.1)
      (v := fun p : Cyl => (Y p).1)
      (w := fun p : Cyl => (W p).1) hg hv hw
  intro p
  have hp := htotal p
  rw [contMDiffAt_totalSpace] at hp
  exact hp.2

/-! ## The comparison coefficient as a smooth metric -/

lemma sphereGS_apply (p : SpatialNeckSphere) (v w : TangentSpace (𝓡 2) p) :
    sphereGS p v w =
      2 * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p v w := by
  simp [sphereGS]

lemma sphereGS_symm (p : SpatialNeckSphere) (v w : TangentSpace (𝓡 2) p) :
    sphereGS p v w = sphereGS p w v := by
  rw [sphereGS_apply, sphereGS_apply,
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).symm p v w]

lemma sphereGS_pos (p : SpatialNeckSphere) (v : TangentSpace (𝓡 2) p) (hv : v ≠ 0) :
    0 < sphereGS p v v := by
  rw [sphereGS_apply]
  nlinarith [(roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).pos p v hv]

lemma sphereGS_zero (p : SpatialNeckSphere) :
    sphereGS p (0 : TangentSpace (𝓡 2) p) (0 : TangentSpace (𝓡 2) p) = 0 := by
  rw [sphereGS_apply]
  simp

lemma sphereGS_nonneg (p : SpatialNeckSphere) (v : TangentSpace (𝓡 2) p) :
    0 ≤ sphereGS p v v := by
  rcases eq_or_ne v 0 with hv | hv
  · subst hv
    rw [sphereGS_zero]
  · exact (sphereGS_pos p v hv).le

lemma slowReferenceCoeff_pos {a lam : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (p : Cyl) (v : TangentSpace CylModel p)
    (hv : v ≠ 0) : 0 < slowReferenceCoeff a lam p v v := by
  have hV : 0 < slowReferenceV a lam p.2 :=
    lt_of_lt_of_le zero_lt_one (one_le_slowReferenceV ha ha' hlam hlam1)
  have hU : 0 < slowReferenceU a lam p.2 := slowReferenceU_pos ha ha' hlam
  rw [slowReferenceCoeff_apply]
  have hvert : 0 ≤ slowReferenceV a lam p.2 * (v.2 * v.2) :=
    mul_nonneg hV.le (mul_self_nonneg v.2)
  rcases eq_or_ne v.1 0 with h1 | h1
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
    have hsp0 : sphereGS p.1 v.1 v.1 = 0 := by
      rw [h1]
      exact sphereGS_zero p.1
    rw [hsp0, mul_zero, add_zero]
    exact mul_pos hV (mul_self_pos.mpr h2)
  · have hsp : 0 < sphereGS p.1 v.1 v.1 := sphereGS_pos p.1 v.1 h1
    exact add_pos_of_nonneg_of_pos hvert (mul_pos hU hsp)

lemma contMDiff_slowReferenceCoeff_eval {a lam : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam : 0 < lam)
    (Y W : ContMDiffSection CylModel CylinderModelSpace ∞
      (TangentSpace CylModel : Cyl → Type _)) :
    ContMDiff CylModel 𝓘(ℝ, ℝ) ∞
      (fun p : Cyl => slowReferenceCoeff a lam p (Y p) (W p)) := by
  have hV := contMDiff_slowReferenceV_snd (a := a) (lam := lam) ha ha' hlam
  have hU := contMDiff_slowReferenceU_snd a lam
  have hY := contMDiff_vertical_section Y
  have hW := contMDiff_vertical_section W
  have hround := contMDiff_roundMetric_eval Y W
  have hsphere : ContMDiff CylModel 𝓘(ℝ, ℝ) ∞
      (fun p : Cyl => sphereGS p.1 (Y p).1 (W p).1) := by
    have h2 : (fun p : Cyl => sphereGS p.1 (Y p).1 (W p).1) =
        fun p : Cyl =>
          2 * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p.1
            (Y p).1 (W p).1 := by
      funext p
      exact sphereGS_apply p.1 (Y p).1 (W p).1
    rw [h2]
    exact contMDiff_const.mul hround
  have hEq : (fun p : Cyl => slowReferenceCoeff a lam p (Y p) (W p)) =
      fun p : Cyl => slowReferenceV a lam p.2 * ((Y p).2 * (W p).2) +
        slowReferenceU a lam p.2 * sphereGS p.1 (Y p).1 (W p).1 := by
    funext p
    rw [slowReferenceCoeff_apply]
  rw [hEq]
  exact (hV.mul (hY.mul hW)).add (hU.mul hsphere)

/-- The warped-product metric `V dx² + U g_S` with `V = slowReferenceV a lam`,
`U = slowReferenceU a lam`, for `0 < lam ≤ 1`.  This is the explicit comparison metric of
`lem:slow-reference` (manuscript lines 5175--5184), as a genuine smooth Riemannian metric. -/
noncomputable def slowReferenceMetricOn (a lam : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) : SmoothRiemannianMetric CylModel Cyl where
  inner := slowReferenceCoeff a lam
  symm p v w := by
    rw [slowReferenceCoeff_apply, slowReferenceCoeff_apply, mul_comm v.2 w.2,
      sphereGS_symm p.1 v.1 w.1]
  pos p v hv := slowReferenceCoeff_pos ha ha' hlam hlam1 p v hv
  isVonNBounded p := posDef_isVonNBounded (E := CylinderModelSpace)
    (slowReferenceCoeff a lam p)
    (fun v hv => slowReferenceCoeff_pos ha ha' hlam hlam1 p v hv)
  contMDiff := by
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun p : Cyl => TangentSpace CylModel p →L[ℝ] ℝ)
      (φ := fun p : Cyl => slowReferenceCoeff a lam p)
    intro Y
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun _ : Cyl => ℝ)
      (φ := fun p => slowReferenceCoeff a lam p (Y p))
    intro W p
    rw [contMDiffAt_section]
    refine ((contMDiff_slowReferenceCoeff_eval ha ha' hlam Y W) p).congr_of_eventuallyEq ?_
    filter_upwards with q
    rfl

/-- The non-vacuity witness: an explicit smooth Riemannian metric family on the round
cylinder whose inner product on `t ∈ [0,1)` is exactly the comparison coefficient
`slowReferenceCoeff a (1 - t)` of `lem:slow-reference`.  Outside the manuscript's time
domain the value is the unit cylinder metric (which is irrelevant for the statement).

This shows that the hypothesis of `LemSlowReferenceStatementFixed` is satisfiable: the fixed
statement is not vacuous. -/
noncomputable def slowReferenceMetric (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 10) :
    ℝ → SmoothRiemannianMetric CylModel Cyl :=
  fun t =>
    if ht : t ∈ Set.Ico 0 1 then
      slowReferenceMetricOn a (1 - t) ha ha' (by linarith [ht.2]) (by linarith [ht.1])
    else unitCylinderMetric

@[simp]
theorem slowReferenceMetric_inner {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) (p : Cyl) (v w : TangentSpace CylModel p) :
    (slowReferenceMetric a ha ha' t).inner p v w =
      slowReferenceCoeff a (1 - t) p v w := by
  simp only [slowReferenceMetric, ht]
  rfl

/-- The hypothesis of `LemSlowReferenceStatementFixed` has a witness: the fixed statement is
non-vacuous (in contrast with the literal `LemSlowReferenceStatement`). -/
theorem exists_slowReferenceMetric_family {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10) :
    ∃ gstar : ℝ → SmoothRiemannianMetric CylModel Cyl,
      ∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ (p : Cyl) (v w : TangentSpace CylModel p),
        (gstar t).inner p v w = slowReferenceCoeff a (1 - t) p v w :=
  ⟨slowReferenceMetric a ha ha',
    fun _t ht p v w => slowReferenceMetric_inner ha ha' ht p v w⟩

/-- The radial component of the witness exceeds `1` strictly for `0 < t < 1`, so the literal
clause `inner (0,1) (0,1) ≤ 1` of `LemSlowReferenceStatement` is false in the non-vacuous
reading; this is why `LemSlowReferenceStatementFixed` states `1 ≤ inner (0,1) (0,1)`. -/
theorem slowReferenceMetric_radial_gt_one {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (p : Cyl) :
    1 < (slowReferenceMetric a ha ha' t).inner p
      (show TangentSpace CylModel p from (0, 1))
      (show TangentSpace CylModel p from (0, 1)) := by
  rw [slowReferenceMetric_inner ha ha' (Set.Ioo_subset_Ico_self ht) p]
  exact radialComponent_gt_one ha ha' (by linarith [ht.2]) (by linarith [ht.1]) p

/-- The literal radial clause fails for the non-vacuous witness family. -/
theorem not_slowReferenceMetric_radial_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10) :
    ¬ ∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ p : Cyl,
        (slowReferenceMetric a ha ha' t).inner p
          ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
          ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ≤ 1 := by
  intro h
  have h1 := h (1 / 2) (show (1 / 2 : ℝ) ∈ Set.Ico 0 1 by norm_num)
    (sphereBase, (0 : ℝ))
  have h2 := slowReferenceMetric_radial_gt_one (a := a) ha ha'
    (t := 1 / 2) (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num) (sphereBase, (0 : ℝ))
  linarith

/-! ## Audit: the chart jet norms contain the zeroth order jet

`rmJetNorm` and `ricciFlowErrorJetNorm` are sums of `ckNormOnChart m`, and
`ckNormOnChart m f K` sums the suprema of the iterated derivatives of orders `0, ..., m`
(`Defs/SlowBranch.lean:183`).  The manuscript's weight `U ^ (1 + m / 2)` is the weight of the
*pure* `m`-th jet `|∇^m Rm_*|`; applying it to the whole `C^m` norm also applies it to the
curvature itself.  We record this explicitly. -/

lemma ckNormOnChart_def (k : ℕ) (f : CylinderModelSpace → ℝ) (K : Set CylinderModelSpace) :
    ckNormOnChart k f K =
      ∑ j ∈ Finset.range (k + 1),
        ⨆ u : K, ENNReal.ofReal ‖iteratedFDeriv ℝ j f u‖ := rfl

/-- The supremum of a function over a chart ball is bounded by its `C^k` chart norm. -/
lemma sup_le_ckNormOnChart (k : ℕ) (f : CylinderModelSpace → ℝ) (K : Set CylinderModelSpace) :
    (⨆ u : K, ENNReal.ofReal ‖f u‖) ≤ ckNormOnChart k f K := by
  rw [ckNormOnChart_def]
  have h0 : (⨆ u : K, ENNReal.ofReal ‖iteratedFDeriv ℝ 0 f u‖) =
      ⨆ u : K, ENNReal.ofReal ‖f u‖ := by
    simp only [norm_iteratedFDeriv_zero]
  rw [← h0]
  refine Finset.single_le_sum (f := fun j : ℕ =>
    ⨆ u : K, ENNReal.ofReal ‖iteratedFDeriv ℝ j f u‖) (fun j _ => zero_le) ?_
  exact Finset.mem_range.mpr (Nat.zero_lt_succ k)

/-- The zeroth chart jet term of the curvature: the sum over the chart components of the
supremum of the component itself (the curvature, not a derivative). -/
noncomputable def rmJetTerm (g : SmoothRiemannianMetric CylModel Cyl) (p : Cyl) (n : ℕ) : ℝ≥0∞ :=
  ∑ i : Fin (Module.finrank ℝ CylinderModelSpace),
  ∑ j : Fin (Module.finrank ℝ CylinderModelSpace),
  ∑ l : Fin (Module.finrank ℝ CylinderModelSpace),
  ∑ k : Fin (Module.finrank ℝ CylinderModelSpace),
    ⨆ u : Metric.ball (extChartAt CylModel p p) 1,
      ENNReal.ofReal ‖iteratedFDeriv ℝ n (rmChartComponent g p i j l k) u‖

/-- For every `m`, `rmJetNorm g p m` dominates the zeroth jet term, i.e. the chart components of
the curvature itself.  Hence the weight `U ^ (1 + m / 2)` of the statement is applied to `|Rm|`
as well, although it is the weight designed for the pure `m`-th covariant jet. -/
theorem rmJetTerm_zero_le_rmJetNorm (g : SmoothRiemannianMetric CylModel Cyl) (p : Cyl)
    (m : ℕ) : rmJetTerm g p 0 ≤ rmJetNorm g p m := by
  simp only [rmJetTerm, rmJetNorm]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun k _ => ?_))))
  have h : (⨆ u : Metric.ball (extChartAt CylModel p p) 1,
      ENNReal.ofReal ‖iteratedFDeriv ℝ 0 (rmChartComponent g p i j l k) u‖) =
      ⨆ u : Metric.ball (extChartAt CylModel p p) 1,
        ENNReal.ofReal ‖rmChartComponent g p i j l k u‖ := by
    simp only [norm_iteratedFDeriv_zero]
  rw [h]
  exact sup_le_ckNormOnChart m _ _

/-- The supremum of the zeroth jet of the Ricci-flow error is bounded by its `C^m` chart norm. -/
theorem ricciFlowErrorJetTerm_zero_le_jetNorm
    (gstar : ℝ → SmoothRiemannianMetric CylModel Cyl) (t : ℝ) (p : Cyl) (m : ℕ) :
    (∑ i : Fin (Module.finrank ℝ CylinderModelSpace),
      ∑ j : Fin (Module.finrank ℝ CylinderModelSpace),
        ⨆ u : Metric.ball (extChartAt CylModel p p) 1,
          ENNReal.ofReal ‖ricciFlowErrorComponent gstar t p i j u‖) ≤
      ricciFlowErrorJetNorm gstar t p m := by
  simp only [ricciFlowErrorJetNorm]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  exact sup_le_ckNormOnChart m _ _

/-! ## Audit: the two-sided `deriv` at the left endpoint `t = 0`

`ricciFlowErrorComponent` (`Defs/SlowBranch.lean:837`) differentiates the inner product in `t`
with the two-sided `deriv`, while the hypothesis of `LemSlowReferenceStatementFixed` controls
`gstar` only on `Set.Ico 0 1`.  At `t = 0` this could a priori make the value depend on the
extension of `gstar` to negative times.  It does not: a two-sided derivative at `0`, if it
exists, equals the right derivative; if it does not exist, `deriv` is the junk value `0`.  We
record the general lemma. -/

/-- If `f` agrees with `F` on `[0, ε)` and `F` has derivative `D` at `0`, then `deriv f 0` is
either `0` (the junk value at a point of non-differentiability) or `D`.  In either case the
two-sided derivative at the boundary of the time interval is determined by the right-hand
behaviour, so using `deriv` on `Set.Ico 0 1` is not a well-posedness defect. -/
theorem deriv_zero_eq_zero_or_of_hasDerivAt {f F : ℝ → ℝ} {D ε : ℝ} (hε : 0 < ε)
    (h : ∀ s ∈ Set.Ico 0 ε, f s = F s) (hF : HasDerivAt F D 0) :
    deriv f 0 = 0 ∨ deriv f 0 = D := by
  by_cases hd : DifferentiableAt ℝ f 0
  · right
    have hIcc : Set.Icc (0 : ℝ) (ε / 2) ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := by
      have h1 : Set.Iic (ε / 2) ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds (by linarith)
      have h1' : Set.Iic (ε / 2) ∈ 𝓝[Set.Ici (0 : ℝ)] 0 :=
        mem_nhdsWithin_of_mem_nhds h1
      have h2 : (Set.Ici (0 : ℝ)) ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := self_mem_nhdsWithin
      have h4 : Set.Icc (0 : ℝ) (ε / 2) = Set.Iic (ε / 2) ∩ Set.Ici (0 : ℝ) := by
        ext x
        simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
        constructor
        · intro hx
          exact ⟨hx.2, hx.1⟩
        · intro hx
          exact ⟨hx.2, hx.1⟩
      rw [h4]
      exact Filter.inter_mem h1' h2
    have heq : f =ᶠ[𝓝[Set.Ici (0 : ℝ)] 0] F := by
      filter_upwards [hIcc] with s hs
      exact h s ⟨hs.1, by linarith [hs.2]⟩
    have hf0 : f 0 = F 0 := h 0 ⟨le_rfl, hε⟩
    have h1 : HasDerivWithinAt f D (Set.Ici (0 : ℝ)) 0 :=
      hF.hasDerivWithinAt.congr_of_eventuallyEq heq hf0
    have h2 : HasDerivWithinAt f (deriv f 0) (Set.Ici (0 : ℝ)) 0 :=
      hd.hasDerivAt.hasDerivWithinAt
    have hx : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
    have e1 : derivWithin f (Set.Ici (0 : ℝ)) 0 = D := h1.derivWithin hx
    have e2 : derivWithin f (Set.Ici (0 : ℝ)) 0 = deriv f 0 := h2.derivWithin hx
    rw [e1] at e2
    exact e2.symm
  · left
    exact deriv_zero_of_not_differentiableAt hd

/-- The corresponding one-sided statement for the derivative of the inner product along the
comparison family: at `t = 0` the `deriv` appearing in `ricciFlowErrorComponent` is `0` or the
right derivative of the explicit coefficient. -/
theorem deriv_slowReferenceCoeff_zero {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10) (p : Cyl)
    (v w : TangentSpace CylModel p) {D : ℝ}
    (hD : HasDerivAt (fun s : ℝ => slowReferenceCoeff a (1 - s) p v w) D 0) :
    deriv (fun s : ℝ => (slowReferenceMetric a ha ha' s).inner p v w) 0 = 0 ∨
      deriv (fun s : ℝ => (slowReferenceMetric a ha ha' s).inner p v w) 0 = D := by
  refine deriv_zero_eq_zero_or_of_hasDerivAt (ε := 1) one_pos ?_ hD
  intro s hs
  exact slowReferenceMetric_inner ha ha' hs p v w

/-- Sanity check pinning down the witness at the endpoint `t = 0`: the radial component is
exactly `1`, as it must be for `V = 1` at `λ = 1`. -/
theorem slowReferenceMetric_zero_radial {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10) (p : Cyl) :
    (slowReferenceMetric a ha ha' 0).inner p
      (show TangentSpace CylModel p from (0, 1))
      (show TangentSpace CylModel p from (0, 1)) = 1 := by
  rw [slowReferenceMetric_inner ha ha' (show (0 : ℝ) ∈ Set.Ico 0 1 by
    exact ⟨le_rfl, zero_lt_one⟩)]
  rw [show (1 : ℝ) - 0 = 1 by norm_num, slowReferenceCoeff_radial, slowReferenceV_one]

/-- Sanity check pinning down the spherical part of the witness at `t = 0`: the coefficient is
`U(1,x) g_S = (c_a + a x²) g_S` on the sphere factor, with `c_a = 1 - 2 a`. -/
theorem slowReferenceMetric_zero_sphere {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (p : Cyl) (v : TangentSpace (𝓡 2) p.1) :
    (slowReferenceMetric a ha ha' 0).inner p
      (show TangentSpace CylModel p from (v, 0))
      (show TangentSpace CylModel p from (v, 0)) =
      slowReferenceU a 1 p.2 * sphereGS p.1 v v := by
  rw [slowReferenceMetric_inner ha ha' (show (0 : ℝ) ∈ Set.Ico 0 1 by
    exact ⟨le_rfl, zero_lt_one⟩)]
  rw [show (1 : ℝ) - 0 = 1 by norm_num, slowReferenceCoeff_apply]
  simp

end GenericTypeI
