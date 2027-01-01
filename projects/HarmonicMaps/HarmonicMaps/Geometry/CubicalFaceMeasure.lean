/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.CubicalFaces
import HarmonicMaps.MeasureTheory.AffineIsometry
import Mathlib.MeasureTheory.Constructions.Pi

import HarmonicMaps.Analysis.Normed.CoordinateBounded
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# Actual signed face parameterizations and tangential costs

The physical normal coordinate retains its sign and center; transverse
orthogonal changes and translations preserve the actual face measure.

Source: Chapter3, the application after l:minimizing:actual_tangential_grid,
complete working revision V210.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EuclideanSpace

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))
local notation "F" => EuclideanSpace ℝ (Fin d)

private def coordinateFirstChart (i : Fin (d + 1)) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((finSuccEquiv' i).trans (finSuccEquiv' (0 : Fin (d + 1))).symm)

private theorem coordinateFirstChart_zero (i : Fin (d + 1)) (x : E) :
    coordinateFirstChart i x 0 = x i := by
  change x ((finSuccEquiv' i).symm ((finSuccEquiv' (0 : Fin (d + 1))) 0)) = x i
  rw [finSuccEquiv'_at, finSuccEquiv'_symm_none]

private theorem coordinateFirstChart_succ (i : Fin (d + 1)) (x : E) (j : Fin d) :
    coordinateFirstChart i x j.succ = x (i.succAbove j) := by
  change x ((finSuccEquiv' i).symm ((finSuccEquiv' (0 : Fin (d + 1))) j.succ)) = _
  rw [← Fin.succAbove_zero_apply, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]

private theorem coordinateFirstChart_symm_insert
    (i : Fin (d + 1)) (t : ℝ) (y : F) :
    (coordinateFirstChart i).symm ((finSuccEquivProd d).symm (t, y)) =
      WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (d + 1) => ℝ) i).symm (t, y.ofLp)) := by
  apply (coordinateFirstChart i).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [coordinateFirstChart_zero]
    exact (Fin.insertNth_apply_same (α := fun _ : Fin (d + 1) => ℝ) i t y.ofLp).symm
  · rw [coordinateFirstChart_succ]
    exact (Fin.insertNth_apply_succAbove (α := fun _ : Fin (d + 1) => ℝ) i t y.ofLp k).symm

private def normalSignChart (neg : Bool) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun k =>
    if k = 0 then (if neg then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ)
    else .refl ℝ ℝ)

private theorem normalSignChart_zero (neg : Bool) (x : E) :
    normalSignChart neg x 0 = if neg then -x 0 else x 0 := by
  change (if (0 : Fin (d + 1)) = 0 then
    (if neg then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ) (x 0) = _
  rw [ite_eq_left rfl]
  cases neg <;> rfl

private theorem normalSignChart_insert (neg : Bool) (t : ℝ) (y : F) :
    normalSignChart neg ((finSuccEquivProd d).symm (t, y)) =
      (finSuccEquivProd d).symm ((if neg then -t else t), y) := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact normalSignChart_zero neg _
  · change (if k.succ = 0 then
      (if neg then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
      else LinearIsometryEquiv.refl ℝ ℝ) (y k) = y k
    rw [ite_eq_right (Fin.succ_ne_zero k)]
    rfl

private theorem normalSignChart_involutive (neg : Bool) (x : E) :
    normalSignChart neg (normalSignChart neg x) = x := by
  obtain ⟨t, y, rfl⟩ := (finSuccEquivProd d).symm.surjective x
  rw [normalSignChart_insert, normalSignChart_insert]
  cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, neg_neg]

private theorem signed_face_affine_parameterization
    (A : E ≃ₗᵢ[ℝ] E) (i : Fin (d + 1)) (neg : Bool)
    (hA : ∀ x : E, A x 0 = if neg then -x i else x i)
    (c : E) (h : ℝ) :
    ∃ e : F ≃ᵃⁱ[ℝ] F, ∀ y : F,
      c + A.symm ((finSuccEquivProd d).symm (h, y)) =
        WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (d + 1) => ℝ) i).symm
            (c i + (if neg then -h else h), (e y).ofLp)) := by
  let Q := (coordinateFirstChart i).trans (normalSignChart neg)
  have hQ (x : E) : Q x 0 = if neg then -x i else x i := by
    change normalSignChart neg (coordinateFirstChart i x) 0 = _
    rw [normalSignChart_zero, coordinateFirstChart_zero]
  let B := A.symm.trans Q
  have hB (x : E) : B x 0 = x 0 := by
    change Q (A.symm x) 0 = x 0
    rw [hQ, ← hA, LinearIsometryEquiv.apply_symm_apply]
  let T := tailIsometryOfPreservesFirst B hB
  let b : F := (finSuccEquivProd d (Q c)).2
  let e := T.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ F b)
  have hblock (t : ℝ) (y : F) : Q (A.symm ((finSuccEquivProd d).symm (t, y))) =
      (finSuccEquivProd d).symm (t, T y) :=
    apply_insert_tailIsometryOfPreservesFirst B hB t y
  have hpoint (y : F) : c + A.symm ((finSuccEquivProd d).symm (h, y)) =
      Q.symm ((finSuccEquivProd d).symm (Q c 0 + h, e y)) := by
    apply Q.injective
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, hblock]
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  have hQinv (t : ℝ) (y : F) : Q.symm ((finSuccEquivProd d).symm (t, y)) =
      WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (d + 1) => ℝ) i).symm ((if neg then -t else t), y.ofLp)) := by
    calc
      _ = (coordinateFirstChart i).symm
          (normalSignChart neg ((finSuccEquivProd d).symm (t, y))) := by
        apply Q.injective
        rw [LinearIsometryEquiv.apply_symm_apply]
        change _ = normalSignChart neg (coordinateFirstChart i
          ((coordinateFirstChart i).symm
            (normalSignChart neg ((finSuccEquivProd d).symm (t, y)))))
        rw [LinearIsometryEquiv.apply_symm_apply, normalSignChart_involutive]
      _ = _ := by rw [normalSignChart_insert, coordinateFirstChart_symm_insert]
  have hlevel : (if neg then -(Q c 0 + h) else Q c 0 + h) =
      c i + (if neg then -h else h) := by
    rw [hQ]
    cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    ring
  refine ⟨e, fun y => ?_⟩
  rw [hpoint, hQinv, hlevel]

/-- Integration over a fixed signed face uses the actual unsigned coordinate
level c_i plus or minus h. Orthogonal transverse reordering and translation
preserve its full hyperplane measure, for every nonnegative integrand. -/
theorem lintegral_fixedSignedFaceChart
    {n : ℕ} (i : Fin (n + 2)) (neg : Bool)
    (c : EuclideanSpace ℝ (Fin (n + 2))) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin (n + 2)) → ℝ≥0∞) :
    (∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)),
      f (c + (fixedSignedFaceChart i neg).symm
        ((finSuccEquivProd (n + 1)).symm (h, y)))) =
      ∫⁻ y : Fin (n + 1) → ℝ, f (WithLp.toLp 2
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i).symm
          (c i + (if neg then -h else h), y))) := by
  obtain ⟨e, he⟩ := signed_face_affine_parameterization (fixedSignedFaceChart i neg)
    i neg (fixedSignedFaceChart_apply_zero i neg) c h
  let g : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun y => f (WithLp.toLp 2
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i).symm
      (c i + (if neg then -h else h), y)))
  calc
    _ = ∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)), g (e y).ofLp :=
      lintegral_congr fun y => congrArg f (he y)
    _ = ∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)), g y.ofLp :=
      e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) => g y.ofLp)
    _ = _ := (PiLp.volume_preserving_ofLp (Fin (n + 1))).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.measurableEmbedding g

/-- The squared norm of the genuine face gradient is the sum of the
original squared components other than the selected normal component.
Both signs give the same energy, with no multiplicity factor. -/
theorem fixedSignedFaceChart_tangential_norm_sq
    {n : ℕ} (i : Fin (n + 2)) (neg : Bool)
    (G : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖WithLp.toLp 2 (fun k : Fin (n + 1) =>
      ((fixedSignedFaceChart i neg).symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint G)
        k.succ)‖ ^ 2 = ∑ j ∈ Finset.univ.erase i, (G j) ^ 2 := by
  classical
  let A := fixedSignedFaceChart i neg
  have hadj := A.symm.adjoint_eq_symm
  change A.symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint =
    A.toContinuousLinearEquiv.toContinuousLinearMap at hadj
  rw [hadj]
  have hs := EuclideanSpace.real_norm_sq_eq (A G)
  rw [Fin.sum_univ_succ, A.norm_map, fixedSignedFaceChart_apply_zero] at hs
  have hu := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (n + 2))))
    (fun j => (G j) ^ 2) (Finset.mem_univ i)
  rw [← EuclideanSpace.real_norm_sq_eq] at hu
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ k : Fin (n + 1), (A G k.succ) ^ 2) = _
  cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, neg_sq] at hs <;> linarith

end EuclideanSpace
end


noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace EuclideanSpace

private theorem preimage_transverseCube_coordinate_insert {n : ℕ}
    (i : Fin (n + 2)) (c : EuclideanSpace ℝ (Fin (n + 2))) (h t : ℝ) :
    (fun y : Fin (n + 1) → ℝ => WithLp.toLp 2
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i).symm (t, y))) ⁻¹'
        {x | ∀ j, j ≠ i → |x j - c j| < h} =
      {y | ∀ k, |y k - c (i.succAbove k)| < h} := by
  ext y
  constructor
  · intro hy k
    have hk := hy (i.succAbove k) (Fin.succAbove_ne i k)
    change |(Fin.insertNth (α := fun _ : Fin (n + 2) => ℝ) i t y) (i.succAbove k) -
      c (i.succAbove k)| < h at hk
    simpa only [Fin.insertNth_apply_succAbove] using hk
  · intro hy j hji
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    change |(Fin.insertNth (α := fun _ : Fin (n + 2) => ℝ) i t y) (i.succAbove k) -
      c (i.succAbove k)| < h
    simpa only [Fin.insertNth_apply_succAbove] using hy k

/-- Integrating on the actual open signed face equals the original density
on its physical transverse patch, with the correct unsigned normal level. -/
theorem setLIntegral_fixedSignedFaceChart {n : ℕ}
    (i : Fin (n + 2)) (neg : Bool) (c : EuclideanSpace ℝ (Fin (n + 2)))
    {h : ℝ} (hh : 0 < h) (f : EuclideanSpace ℝ (Fin (n + 2)) → ℝ≥0∞) :
    (∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)) in {y | ∀ k, |y k| < h},
      f (c + (fixedSignedFaceChart i neg).symm
        ((finSuccEquivProd (n + 1)).symm (h, y)))) =
      ∫⁻ y : Fin (n + 1) → ℝ in {y | ∀ k, |y k - c (i.succAbove k)| < h},
        f (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 2) => ℝ) i).symm (c i + (if neg then -h else h), y))) := by
  let D : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
    {x | ∀ j, j ≠ i → |x j - c j| < h}
  have hB : MeasurableSet {y : Fin (n + 1) → ℝ | ∀ k, |y k - c (i.succAbove k)| < h} := by
    have heq : {y : Fin (n + 1) → ℝ | ∀ k, |y k - c (i.succAbove k)| < h} =
        ⋂ k : Fin (n + 1), {y | |y k - c (i.succAbove k)| < h} := by
      ext y
      simp only [mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact MeasurableSet.iInter fun k =>
      (isOpen_lt ((continuous_apply k).sub continuous_const).abs continuous_const).measurableSet
  have he := lintegral_fixedSignedFaceChart i neg c h (D.indicator f)
  simp_rw [← Set.indicator_comp_right] at he
  simp only [← Set.preimage_comp, Function.comp_def] at he
  rw [show (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      c + (fixedSignedFaceChart i neg).symm ((finSuccEquivProd (n + 1)).symm (h, y))) ⁻¹' D =
        {y | ∀ k, |y k| < h} from preimage_transverseCube_fixedSignedFaceChart i neg c hh,
    show (fun y : Fin (n + 1) → ℝ => WithLp.toLp 2
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i).symm
        (c i + (if neg then -h else h), y))) ⁻¹' D =
      {y | ∀ k, |y k - c (i.succAbove k)| < h} from
        preimage_transverseCube_coordinate_insert i c h _,
    lintegral_indicator (isOpen_coordinateCube h (n + 1)).measurableSet,
    lintegral_indicator hB] at he
  exact he

end EuclideanSpace
end


noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace EuclideanSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (n + 2))
local notation "F" => EuclideanSpace ℝ (Fin (n + 1))

private theorem grid_face_cost_eq_patch
    (o : Fin (n + 2) → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (i : Fin (n + 2)) (neg : Bool) (z : Fin (n + 2) → ℤ) (f : E → ℝ≥0∞) :
    let c : E := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
    (∫⁻ y : F in {y | ∀ k, |y k| < ℓ / 2},
      f (c + (fixedSignedFaceChart i neg).symm
        ((finSuccEquivProd (n + 1)).symm (ℓ / 2, y)))) =
    ∫⁻ y : Fin (n + 1) → ℝ in Set.pi univ (fun k =>
      Ioo (o (i.succAbove k) + ℓ * (z (i.succAbove k) : ℝ))
        (o (i.succAbove k) + ℓ * ((z (i.succAbove k) : ℝ) + 1))),
      f (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (n + 2) => ℝ) i).symm
          (o i + ℓ * ((if neg then z i else z i + 1 : ℤ) : ℝ), y))) := by
  dsimp only
  rw [setLIntegral_fixedSignedFaceChart i neg _ (half_pos hℓ)]
  have hlevel : o i + ℓ * ((z i : ℝ) + 1 / 2) + (if neg then -(ℓ / 2) else ℓ / 2) =
      o i + ℓ * ((if neg then z i else z i + 1 : ℤ) : ℝ) := by
    cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.cast_add, Int.cast_one]
    all_goals ring
  have hset : {y : Fin (n + 1) → ℝ |
      ∀ k, |y k - (o (i.succAbove k) + ℓ * ((z (i.succAbove k) : ℝ) + 1 / 2))| < ℓ / 2} =
      Set.pi univ (fun k => Ioo (o (i.succAbove k) + ℓ * (z (i.succAbove k) : ℝ))
        (o (i.succAbove k) + ℓ * ((z (i.succAbove k) : ℝ) + 1))) := by
    ext y
    simp only [mem_ofPred_eq, mem_univ_pi, mem_Ioo, abs_lt]
    apply forall_congr'
    intro k
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [hlevel, hset]

private theorem sum_grid_face_one_sign_le
    (o : Fin (n + 2) → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (Z : Finset (Fin (n + 2) → ℤ)) (i : Fin (n + 2)) (neg : Bool)
    (f : E → ℝ≥0∞) :
    (∑ z ∈ Z,
      let c : E := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
      ∫⁻ y : F in {y | ∀ k, |y k| < ℓ / 2},
        f (c + (fixedSignedFaceChart i neg).symm
          ((finSuccEquivProd (n + 1)).symm (ℓ / 2, y)))) ≤
      ∑' k : ℤ, ∫⁻ y : Fin (n + 1) → ℝ, f (WithLp.toLp 2
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i).symm
          (o i + ℓ * (k : ℝ), y))) := by
  classical
  let level (z : Fin (n + 2) → ℤ) : ℤ := if neg then z i else z i + 1
  let B (z : Fin (n + 2) → ℤ) : Set (Fin (n + 1) → ℝ) :=
    Set.pi univ (fun k => Ioo (o (i.succAbove k) + ℓ * (z (i.succAbove k) : ℝ))
      (o (i.succAbove k) + ℓ * ((z (i.succAbove k) : ℝ) + 1)))
  let g (k : ℤ) (y : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
    f (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 2) => ℝ) i).symm (o i + ℓ * (k : ℝ), y)))
  have hB (z : Fin (n + 2) → ℤ) : MeasurableSet (B z) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hdis (k : ℤ) : Set.PairwiseDisjoint (↑(Z.filter fun z => level z = k)) B := by
    intro z hz w hw hzw
    have hz' := (Finset.mem_filter.mp hz).2
    have hw' := (Finset.mem_filter.mp hw).2
    have hnormal : z i = w i := by
      have heq : (if neg then z i else z i + 1 : ℤ) =
          (if neg then w i else w i + 1 : ℤ) := hz'.trans hw'.symm
      cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] at heq
      all_goals omega
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hzw
    have hji : j ≠ i := by
      rintro rfl
      exact hj hnormal
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hji
    apply Set.Disjoint.set_pi (mem_univ a)
    have hd := Set.pairwise_disjoint_Ioo_add_zsmul (o (i.succAbove a)) ℓ hj
    simpa only [zsmul_eq_mul, Int.cast_add, Int.cast_one, mul_comm] using hd
  have hfiber (k : ℤ) :
      (∑ z ∈ Z.filter (fun z => level z = k), ∫⁻ y in B z, g (level z) y) ≤
        ∫⁻ y, g k y := by
    calc
      _ = ∑ z ∈ Z.filter (fun z => level z = k), ∫⁻ y in B z, g k y := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [(Finset.mem_filter.mp hz).2]
      _ = ∫⁻ y in ⋃ z ∈ Z.filter (fun z => level z = k), B z, g k y :=
        (lintegral_biUnion_finset (hdis k) (fun z _ => hB z) (g k)).symm
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  calc
    _ = ∑ z ∈ Z, ∫⁻ y in B z, g (level z) y := by
      apply Finset.sum_congr rfl
      intro z _
      exact grid_face_cost_eq_patch o hℓ i neg z f
    _ = ∑ k ∈ Z.image level, ∑ z ∈ Z.filter (fun z => level z = k),
        ∫⁻ y in B z, g (level z) y :=
      (Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem level hz) _).symm
    _ ≤ ∑ k ∈ Z.image level, ∫⁻ y, g k y := Finset.sum_le_sum fun k _ => hfiber k
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- The actual open faces of finitely many lattice cells cost at most twice
one sum over unoriented hyperplanes. The density for each normal direction
is shared by its two orientations; no integrability or measurability of the
density is assumed, and no whole-plane cost is charged per transverse cell. -/
theorem sum_setLIntegral_coordinate_grid_faces_le
    (o : Fin (n + 2) → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (Z : Finset (Fin (n + 2) → ℤ)) (f : Fin (n + 2) → E → ℝ≥0∞) :
    (∑ z ∈ Z, ∑ i : Fin (n + 2), ∑ neg : Bool,
      let c : E := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
      ∫⁻ y : F in {y | ∀ k, |y k| < ℓ / 2},
        f i (c + (fixedSignedFaceChart i neg).symm
          ((finSuccEquivProd (n + 1)).symm (ℓ / 2, y)))) ≤
      2 * ∑ i : Fin (n + 2), ∑' k : ℤ, ∫⁻ y : Fin (n + 1) → ℝ,
        f i (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 2) => ℝ) i).symm (o i + ℓ * (k : ℝ), y))) := by
  classical
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Z) (t := Finset.univ)]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ _ : Bool, ∑' k : ℤ, ∫⁻ y : Fin (n + 1) → ℝ,
        f i (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 2) => ℝ) i).symm (o i + ℓ * (k : ℝ), y))) :=
      Finset.sum_le_sum fun neg _ => sum_grid_face_one_sign_le o hℓ Z i neg (f i)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

end EuclideanSpace
end
