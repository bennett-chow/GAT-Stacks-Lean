/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CubicalSeam
import HarmonicMaps.Geometry.CubicalTripleTiePlanes
import HarmonicMaps.Analysis.Sobolev.FacePyramid
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.InnerProductSpace.Adjoint
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Locality
import HarmonicMaps.Analysis.Sobolev.Locality
import HarmonicMaps.Analysis.Sobolev.CodimensionTwoRemoval

import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import HarmonicMaps.MeasureTheory.CoordinateLp

/-!
# The literal cubical radial Sobolev extension

Actual fixed-face data yield the finite L2 field and exact energy sums.
Genuine common original edge traces supply the local seam identities.
Weak-gradient uniqueness and finite codimension-two removal then assemble
one global witness with the same literal map and exact field.

Source: Chow--Jiang--Naber, Chapter3, V142/V143 working revisions,
`p:minimizing:cubical_radial_extension` and `c:minimizing:cubical_radial_vector`.
Original compatible boundary skeletons and quantitative comparison remain open.
-/

noncomputable section

open Set MeasureTheory EuclideanSpace
open scoped ENNReal RealInnerProductSpace

namespace DeGiorgi

variable {n : ℕ}

private theorem fixedFaceCube_measurable (h : ℝ) (m : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i| < h} :=
  (isOpen_coordinateCube h m).measurableSet

/-- The actual fixed-face restriction of one total boundary representative. -/
def cubeFaceValue (h : ℝ) (Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    (f : Fin (n + 2) × Bool) (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Φ ((fixedSignedFaceChart f.1 f.2).symm ((finSuccEquivProd (n + 1)).symm (h, y)))

/-- The literal radial map has an actual H1 witness on each strict signed
pyramid, constructed from that face's given H1 witness. -/
def MemW1pWitness.cubeRadialOnSignedFace {h : ℝ} (hh : 0 < h) (hn : 1 ≤ n)
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ} (f : Fin (n + 2) × Bool)
    (hf : MemW1pWitness 2 (cubeFaceValue h Φ f)
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h}) :
    MemW1pWitness 2 (fun x => Φ (cubeRadialProjection h x)) (signedFacePyramid h f) := by
  let hs := fixedFaceCube_measurable h (n + 1)
  let hp := hf.facePyramid hs hh (by omega) (fun y hy j => (hy j).le)
  let hr := hp.compLinearIsometryEquiv (by norm_num) (fixedSignedFaceChart f.1 f.2)
  have hdom := preimage_facePyramid_fixedSignedFaceChart hh f
  have hvalues :
      (fun x => cubeFaceValue h Φ f (faceProjection h (fixedSignedFaceChart f.1 f.2 x)))
        =ᵐ[volume.restrict (signedFacePyramid h f)] fun x => Φ (cubeRadialProjection h x) := by
    filter_upwards [ae_restrict_mem (isOpen_signedFacePyramid h f).measurableSet] with x hx
    exact fixedSignedFace_radial_agreement hh f Φ hx
  refine
    { memLp := (memLp_congr_ae hvalues).mp ?_
      weakGrad := fun x =>
        (fixedSignedFaceChart f.1 f.2).toContinuousLinearEquiv.toContinuousLinearMap.adjoint
          (faceGradientPullback h hf.weakGrad (fixedSignedFaceChart f.1 f.2 x))
      weakGrad_component_memLp := ?_
      isWeakGrad := ?_ }
  · simpa only [hdom] using hr.memLp
  · intro j
    have hj := hr.weakGrad_component_memLp j
    change MemLp (fun x =>
      ((fixedSignedFaceChart f.1 f.2).toContinuousLinearEquiv.toContinuousLinearMap.adjoint
        (faceGradientPullback h hf.weakGrad (fixedSignedFaceChart f.1 f.2 x))) j) 2
      (volume.restrict ((fixedSignedFaceChart f.1 f.2) ⁻¹'
        ((finSuccEquivProd (n + 1)) ⁻¹' MeasureTheory.facePyramid h
          {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h}))) at hj
    simpa only [hdom] using hj
  · have hw : HasWeakGrad (fun x =>
        (fixedSignedFaceChart f.1 f.2).toContinuousLinearEquiv.toContinuousLinearMap.adjoint
          (faceGradientPullback h hf.weakGrad (fixedSignedFaceChart f.1 f.2 x)))
        (fun x => cubeFaceValue h Φ f (faceProjection h (fixedSignedFaceChart f.1 f.2 x)))
        ((fixedSignedFaceChart f.1 f.2) ⁻¹' ((finSuccEquivProd (n + 1)) ⁻¹'
          MeasureTheory.facePyramid h
            {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h})) := hr.isWeakGrad
    rw [hdom] at hw
    intro j
    exact (hw j).congr_ae hvalues Filter.EventuallyEq.rfl

/-- The chosen local gradient retains the same face field and actual chart. -/
theorem MemW1pWitness.cubeRadialOnSignedFace_weakGrad {h : ℝ} (hh : 0 < h) (hn : 1 ≤ n)
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ} (f : Fin (n + 2) × Bool)
    (hf : MemW1pWitness 2 (cubeFaceValue h Φ f)
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h})
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    (hf.cubeRadialOnSignedFace hh hn f).weakGrad x =
      (fixedSignedFaceChart f.1 f.2).toContinuousLinearEquiv.toContinuousLinearMap.adjoint
        (faceGradientPullback h hf.weakGrad (fixedSignedFaceChart f.1 f.2 x)) := rfl

/-- The candidate global field is the finite sum of the actual strict-face
fields, zero on the tie set. No global weak-gradient claim is part of this definition. -/
def cubeRadialField {h : ℝ} {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    (hf : ∀ f : Fin (n + 2) × Bool, MemW1pWitness 2 (cubeFaceValue h Φ f)
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h}) :
    EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)) :=
  fun x => ∑ f : Fin (n + 2) × Bool, (signedFacePyramid h f).indicator
    (fun z => (fixedSignedFaceChart f.1 f.2).toContinuousLinearEquiv.toContinuousLinearMap.adjoint
      (faceGradientPullback h (hf f).weakGrad (fixedSignedFaceChart f.1 f.2 z))) x

private theorem signedFace_indicator_sum_on {F : Type*} [AddCommMonoid F]
    (h : ℝ) (g : (Fin (n + 2) × Bool) → EuclideanSpace ℝ (Fin (n + 2)) → F)
    {f : Fin (n + 2) × Bool} {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ signedFacePyramid h f) :
    (∑ j : Fin (n + 2) × Bool, (signedFacePyramid h j).indicator (g j) x) = g f x := by
  classical
  rw [Finset.sum_eq_single f]
  · exact Set.indicator_of_mem hx _
  · intro j _ hj
    apply Set.indicator_of_notMem
    intro hxj
    exact Set.disjoint_left.mp (pairwise_disjoint_signedFacePyramid h hj) hxj hx
  · intro hf
    exact (hf (Finset.mem_univ f)).elim

/-- On a strict face the finite field is exactly that face's constructed
stored gradient, not merely an almost-everywhere chosen representative. -/
theorem cubeRadialField_eq_weakGrad {h : ℝ} (hh : 0 < h) (hn : 1 ≤ n)
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    (hf : ∀ f : Fin (n + 2) × Bool, MemW1pWitness 2 (cubeFaceValue h Φ f)
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h})
    {f : Fin (n + 2) × Bool} {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ signedFacePyramid h f) :
    cubeRadialField hf x = ((hf f).cubeRadialOnSignedFace hh hn f).weakGrad x :=
  signedFace_indicator_sum_on h _ hx

/-- Actual fixed-face H1 data imply L2 of the literal radial values on the
whole cube, and global L2 of the finite indicator field. Values on null ties
remain the original values of Φ. -/
theorem memLp_cubeRadialValue_and_field {h : ℝ} (hh : 0 < h) (hn : 1 ≤ n)
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    (hf : ∀ f : Fin (n + 2) × Bool, MemW1pWitness 2 (cubeFaceValue h Φ f)
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h}) :
    MemLp (fun x => Φ (cubeRadialProjection h x)) 2
      (volume.restrict {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, |x j| < h}) ∧
    MemLp (cubeRadialField hf) 2 volume := by
  let W := fun x => Φ (cubeRadialProjection h x)
  let W0 := fun x => ∑ f : Fin (n + 2) × Bool, (signedFacePyramid h f).indicator W x
  have hW0 : MemLp W0 2 volume := by
    apply memLp_finsetSum
    intro f _
    exact (memLp_indicator_iff_restrict (isOpen_signedFacePyramid h f).measurableSet).mpr
      ((hf f).cubeRadialOnSignedFace hh hn f).memLp
  have hWeq : W0 =ᵐ[volume.restrict
      {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, |x j| < h}] W := by
    filter_upwards [ae_restrict_mem (fixedFaceCube_measurable h (n + 2)),
      ae_restrict_of_ae (iUnion_signedFacePyramid_ae_eq_openCube (n := n) h)] with x hx he
    have hxU : x ∈ ⋃ f : Fin (n + 2) × Bool, signedFacePyramid h f := (Eq.to_iff he).mpr hx
    obtain ⟨f, hxf⟩ := mem_iUnion.mp hxU
    exact signedFace_indicator_sum_on h (fun _ => W) hxf
  refine ⟨(hW0.restrict _).ae_eq hWeq, ?_⟩
  apply memLp_finsetSum
  intro f _
  exact (memLp_indicator_iff_restrict (isOpen_signedFacePyramid h f).measurableSet).mpr
    ((hf f).cubeRadialOnSignedFace hh hn f).weakGrad_memLp

private theorem integral_cubeRadialValue_on_signedFace {h : ℝ} (hh : 0 < h)
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ} (f : Fin (n + 2) × Bool)
    (hf : MemW1pWitness 2 (cubeFaceValue h Φ f)
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h}) :
    (∫ x in signedFacePyramid h f, ‖Φ (cubeRadialProjection h x)‖ ^ 2) =
      (h / ((n + 2 : ℕ) : ℝ)) *
        ∫ y in {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h},
          ‖cubeFaceValue h Φ f y‖ ^ 2 := by
  let A := fixedSignedFaceChart f.1 f.2
  let S := (finSuccEquivProd (n + 1)) ⁻¹'
    facePyramid h {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h}
  have he := A.measurePreserving.restrict_preimage_emb
    A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding S
  have hchange := he.integral_comp A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    (fun z => ‖cubeFaceValue h Φ f (faceProjection h z)‖ ^ 2)
  have hdom : A ⁻¹' S = signedFacePyramid h f :=
    preimage_facePyramid_fixedSignedFaceChart hh f
  rw [hdom] at hchange
  calc
    _ = ∫ x in signedFacePyramid h f, ‖cubeFaceValue h Φ f (faceProjection h (A x))‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (isOpen_signedFacePyramid h f).measurableSet] with x hx
      exact congrArg (fun z : ℝ => ‖z‖ ^ 2)
        (fixedSignedFace_radial_agreement hh f Φ hx).symm
    _ = ∫ z in S, ‖cubeFaceValue h Φ f (faceProjection h z)‖ ^ 2 := hchange
    _ = _ := hf.integral_sq_faceProjection (fixedFaceCube_measurable h (n + 1)) hh

private theorem integral_cubeRadialField_on_signedFace {h : ℝ} (hh : 0 < h) (hn : 1 ≤ n)
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    (hf : ∀ f : Fin (n + 2) × Bool, MemW1pWitness 2 (cubeFaceValue h Φ f)
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h})
    (f : Fin (n + 2) × Bool) :
    (∫ x in signedFacePyramid h f, ‖cubeRadialField hf x‖ ^ 2) =
      (h / (n : ℝ)) *
        ∫ y in {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h},
          (‖(hf f).weakGrad y‖ ^ 2 + h⁻¹ ^ 2 * ⟪(hf f).weakGrad y, y⟫ ^ 2) ∧
    (∫ x in signedFacePyramid h f, ‖cubeRadialField hf x‖ ^ 2) ≤
      (((n : ℝ) + 2) * h / (n : ℝ)) *
        ∫ y in {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h},
          ‖(hf f).weakGrad y‖ ^ 2 := by
  let A := fixedSignedFaceChart f.1 f.2
  let S := (finSuccEquivProd (n + 1)) ⁻¹'
    facePyramid h {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h}
  have he := A.measurePreserving.restrict_preimage_emb
    A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding S
  have hchange := he.integral_comp A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    (fun z => ‖faceGradientPullback h (hf f).weakGrad z‖ ^ 2)
  have hdom : A ⁻¹' S = signedFacePyramid h f :=
    preimage_facePyramid_fixedSignedFaceChart hh f
  rw [hdom] at hchange
  have hnorm : ∫ x in signedFacePyramid h f, ‖cubeRadialField hf x‖ ^ 2 =
      ∫ z in S, ‖faceGradientPullback h (hf f).weakGrad z‖ ^ 2 := by
    calc
      _ = ∫ x in signedFacePyramid h f, ‖faceGradientPullback h (hf f).weakGrad (A x)‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (isOpen_signedFacePyramid h f).measurableSet] with x hx
        rw [cubeRadialField_eq_weakGrad hh hn hf hx,
          MemW1pWitness.cubeRadialOnSignedFace_weakGrad]
        change ‖(A : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 2))).adjoint
          (faceGradientPullback h (hf f).weakGrad (A x))‖ ^ 2 = _
        rw [LinearIsometryEquiv.adjoint_eq_symm]
        exact congrArg (fun t : ℝ => t ^ 2) (A.symm.norm_map _)
      _ = _ := hchange
  rw [hnorm]
  have henergy := (hf f).integral_sq_weakGrad_facePyramid
    (fixedFaceCube_measurable h (n + 1)) hh (by omega) (fun y hy j => (hy j).le)
  simpa only [MemW1pWitness.facePyramid_weakGrad, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, add_assoc, one_add_one_eq_two] using henergy

/-- Exact finite-face value and energy sums for the literal cube radial map
and its constructed L2 field. Seam trace compatibility is deliberately absent;
these identities precede the global weak-gradient construction. -/
theorem integral_cubeRadialValue_and_field {h : ℝ} (hh : 0 < h) (hn : 1 ≤ n)
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    (hf : ∀ f : Fin (n + 2) × Bool, MemW1pWitness 2 (cubeFaceValue h Φ f)
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h}) :
    (∫ x in {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, |x j| < h},
      ‖Φ (cubeRadialProjection h x)‖ ^ 2) =
      (h / ((n + 2 : ℕ) : ℝ)) * ∑ f : Fin (n + 2) × Bool,
        ∫ y in {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h},
          ‖cubeFaceValue h Φ f y‖ ^ 2 ∧
    (∫ x in {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, |x j| < h},
      ‖cubeRadialField hf x‖ ^ 2) =
      (h / (n : ℝ)) * ∑ f : Fin (n + 2) × Bool,
        ∫ y in {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h},
          (‖(hf f).weakGrad y‖ ^ 2 + h⁻¹ ^ 2 * ⟪(hf f).weakGrad y, y⟫ ^ 2) ∧
    (∫ x in {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, |x j| < h},
      ‖cubeRadialField hf x‖ ^ 2) ≤
      (((n : ℝ) + 2) * h / (n : ℝ)) * ∑ f : Fin (n + 2) × Bool,
        ∫ y in {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h},
          ‖(hf f).weakGrad y‖ ^ 2 := by
  have hvalues :
      (∫ x in {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, |x j| < h},
        ‖Φ (cubeRadialProjection h x)‖ ^ 2) =
        ∑ f : Fin (n + 2) × Bool, ∫ x in signedFacePyramid h f,
          ‖Φ (cubeRadialProjection h x)‖ ^ 2 := by
    rw [← setIntegral_congr_set (iUnion_signedFacePyramid_ae_eq_openCube (n := n) h)]
    exact integral_iUnion_fintype (fun f => (isOpen_signedFacePyramid h f).measurableSet)
      (pairwise_disjoint_signedFacePyramid h)
      (fun f => ((hf f).cubeRadialOnSignedFace hh hn f).memLp.norm.integrable_sq)
  have hfields :
      (∫ x in {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, |x j| < h},
        ‖cubeRadialField hf x‖ ^ 2) =
        ∑ f : Fin (n + 2) × Bool, ∫ x in signedFacePyramid h f,
          ‖cubeRadialField hf x‖ ^ 2 := by
    rw [← setIntegral_congr_set (iUnion_signedFacePyramid_ae_eq_openCube (n := n) h)]
    exact integral_iUnion_fintype (fun f => (isOpen_signedFacePyramid h f).measurableSet)
      (pairwise_disjoint_signedFacePyramid h)
      (fun f => ((memLp_cubeRadialValue_and_field hh hn hf).2.restrict _).norm.integrable_sq)
  refine ⟨?_, ?_, ?_⟩
  · rw [hvalues, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun f _ => integral_cubeRadialValue_on_signedFace hh f (hf f))
  · rw [hfields, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun f _ => (integral_cubeRadialField_on_signedFace hh hn hf f).1)
  · rw [hfields, Finset.mul_sum]
    exact Finset.sum_le_sum (fun f _ => (integral_cubeRadialField_on_signedFace hh hn hf f).2)

end DeGiorgi
end

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal

namespace DeGiorgi

/-- Every genuine local witness of the literal radial map inside the cube
has the already constructed finite-face field as its gradient almost everywhere.
This compares actual witnesses on strict-face intersections before using the
nullity of the remaining tie set. -/
theorem MemW1pWitness.weakGrad_ae_eq_cubeRadialField {n : ℕ} {h : ℝ}
    (hh : 0 < h) (hn : 1 ≤ n)
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    (hf : ∀ f : Fin (n + 2) × Bool, MemW1pWitness 2 (cubeFaceValue h Φ f)
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h})
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))} (hΩ : IsOpen Ω)
    (hΩQ : Ω ⊆ {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, |x j| < h})
    (hw : MemW1pWitness 2 (fun x => Φ (cubeRadialProjection h x)) Ω) :
    hw.weakGrad =ᵐ[volume.restrict Ω] cubeRadialField hf := by
  have hlocal (f : Fin (n + 2) × Bool) :
      ∀ᵐ x : EuclideanSpace ℝ (Fin (n + 2)) ∂volume,
        x ∈ Ω ∩ signedFacePyramid h f →
          hw.weakGrad x = ((hf f).cubeRadialOnSignedFace hh hn f).weakGrad x := by
    have hU := hΩ.inter (isOpen_signedFacePyramid h f)
    let hwU := MemW1pWitness.restrict hU inter_subset_left hw
    let hfU := MemW1pWitness.restrict hU inter_subset_right
      ((hf f).cubeRadialOnSignedFace hh hn f)
    have he := MemW1pWitness.weakGrad_ae_eq_of_ae_eq (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hU (Subset.refl _) hwU hfU (Filter.EventuallyEq.rfl)
    change hw.weakGrad =ᵐ[volume.restrict (Ω ∩ signedFacePyramid h f)]
      ((hf f).cubeRadialOnSignedFace hh hn f).weakGrad at he
    exact (ae_restrict_iff' hU.measurableSet).mp he
  have hall := ae_all_iff.mpr hlocal
  filter_upwards [ae_restrict_mem hΩ.measurableSet, ae_restrict_of_ae hall,
    ae_restrict_of_ae (iUnion_signedFacePyramid_ae_eq_openCube (n := n) h)]
    with x hx hfields hcover
  have hxU : x ∈ ⋃ f : Fin (n + 2) × Bool, signedFacePyramid h f :=
    (Eq.to_iff hcover).mpr (hΩQ hx)
  obtain ⟨f, hxf⟩ := mem_iUnion.mp hxU
  exact (hfields f ⟨hx, hxf⟩).trans (cubeRadialField_eq_weakGrad hh hn hf hxf).symm

end DeGiorgi
end

noncomputable section

open Set Filter MeasureTheory EuclideanSpace Metric
open scoped ENNReal RealInnerProductSpace Topology

namespace DeGiorgi

variable {d : ℕ} {h : ℝ}
variable {Φ : EuclideanSpace ℝ (Fin (d + 3)) → ℝ}

/-- The whole-cube radial Sobolev witness from one fixed finite face inventory
and its genuine common original edge-normal traces. The stored field is the
explicit finite sum of the actual face fields, including its zero tie values. -/
def MemW1pWitness.cubeRadial
    (hh : 0 < h)
    (hf : ∀ f : Fin (d + 3) × Bool,
      MemW1pWitness 2 (cubeFaceValue (n := d + 1) h Φ f)
        {y : EuclideanSpace ℝ (Fin (d + 2)) | ∀ j, |y j| < h})
    (htraces : ∀ (i j : Fin (d + 3)), i ≠ j → ∀ (negI negJ : Bool)
      (s : ℝ), 0 < s → s < h → ∃ τ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      MemLp τ 2 (volume.restrict {w : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |w k| < s}) ∧
      Tendsto (fun v : ℝ => eLpNorm
        (fun w => Φ ((signedPairChart i j negI negJ).symm
          ((finSuccEquivProd (d + 2)).symm
            (h, (finSuccEquivProd (d + 1)).symm (h - v, w)))) - τ w) 2
        (volume.restrict {w : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |w k| < s}))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun v : ℝ => eLpNorm
        (fun w => Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap (d + 1)
          ((finSuccEquivProd (d + 2)).symm
            (h, (finSuccEquivProd (d + 1)).symm (h - v, w))))) - τ w) 2
        (volume.restrict {w : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |w k| < s}))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    MemW1pWitness 2 (fun x => Φ (cubeRadialProjection h x))
      {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h} := by
  classical
  let Q := {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h}
  let P := fun q : SignedCoordinateTriple d => cubicalTripleTiePlane q
  let Ω := Q \ ⋃ q, (P q : Set (EuclideanSpace ℝ (Fin (d + 3))))
  let W := fun x => Φ (cubeRadialProjection h x)
  let G := cubeRadialField hf
  have hn : 1 ≤ d + 1 := by omega
  have hQ : IsOpen Q := isOpen_coordinateCube h (d + 3)
  have hclosed : IsClosed (⋃ q, (P q : Set (EuclideanSpace ℝ (Fin (d + 3))))) :=
    isClosed_iUnion_of_finite (fun q => (P q).closed_of_finiteDimensional)
  have hΩ : IsOpen Ω := hQ.sdiff hclosed
  have hL2 := memLp_cubeRadialValue_and_field hh hn hf
  have hloc : ∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧ HasWeakGrad G W (ball x r) := by
    intro x hx
    obtain ⟨hx0, _hsigns, hcases⟩ :=
      one_or_two_maximal_coordinates_off_cubicalTripleTiePlanes x hx.2
    have hxh : ‖x.ofLp‖ < h := (pi_norm_lt_iff hh).mpr (fun j => by
      simpa only [Real.norm_eq_abs] using hx.1 j)
    have hex : ∃ U : Set (EuclideanSpace ℝ (Fin (d + 3))), IsOpen U ∧ x ∈ U ∧
        Nonempty (MemW1pWitness 2 W U) := by
      rcases hcases with ⟨i, hi, hrest⟩ | ⟨i, j, hij, hi, hj, hrest⟩
      · let negI := decide (x i < 0)
        let f : Fin (d + 3) × Bool := (i, negI)
        have hsign : (if negI then -x i else x i) = |x i| := by
          by_cases hxi : x i < 0
          · simp only [negI, hxi, decide_true, ite_true, abs_of_neg hxi]
          · simp only [negI, hxi, decide_false, Bool.false_eq_true, ite_false,
              abs_of_nonneg (le_of_not_gt hxi)]
        have hnorm : 0 < ‖x.ofLp‖ := norm_pos_iff.mpr fun hz =>
          hx0 ((WithLp.ofLp_injective 2) hz)
        have hxf : x ∈ signedFacePyramid h f := by
          change 0 < (if negI then -x i else x i) ∧
            (if negI then -x i else x i) < h ∧
            ∀ j, j ≠ i → |x j| < (if negI then -x i else x i)
          rw [hsign, hi]
          exact ⟨hnorm, hxh, hrest⟩
        exact ⟨signedFacePyramid h f, isOpen_signedFacePyramid h f, hxf,
          ⟨(hf f).cubeRadialOnSignedFace hh hn f⟩⟩
      · exact exists_memW1p_radial_nhds_of_double_max (n := d + 1) hn Φ
          (fun i negI => hf (i, negI)) htraces hx0 hxh hij hi hj hrest
    obtain ⟨U, hU, hxU, ⟨hw⟩⟩ := hex
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hΩ.inter hU) x ⟨hx, hxU⟩
    let hwB := MemW1pWitness.restrict isOpen_ball (fun z hz => (hball hz).2) hw
    have hBQ : ball x r ⊆ Q := fun z hz => (hball hz).1.1
    have hG := hwB.weakGrad_ae_eq_cubeRadialField hh hn hf isOpen_ball hBQ
    refine ⟨r, hr, fun z hz => (hball hz).1, ?_⟩
    intro j
    exact (hwB.isWeakGrad j).congr_ae Filter.EventuallyEq.rfl
      (hG.mono (fun z hz => congrArg (fun v => v j) hz))
  let hw : MemW1pWitness 2 W Ω := MemW1pWitness.of_local_weakGrad
    (hL2.1.mono_measure (Measure.restrict_mono_set volume sdiff_subset))
    (hL2.2.restrict Ω) hloc
  exact hw.removeFiniteAffinePlanes (d := d + 1) P
    cubicalTripleTiePlane_nonempty cubicalTripleTiePlane_dimension hQ.measurableSet

/-- Global assembly and actual finite-plane removal retain the prescribed
finite indicator gradient exactly, not merely up to a chosen representative. -/
theorem MemW1pWitness.cubeRadial_weakGrad
    (hh : 0 < h)
    (hf : ∀ f : Fin (d + 3) × Bool,
      MemW1pWitness 2 (cubeFaceValue (n := d + 1) h Φ f)
        {y : EuclideanSpace ℝ (Fin (d + 2)) | ∀ j, |y j| < h})
    (htraces : ∀ (i j : Fin (d + 3)), i ≠ j → ∀ (negI negJ : Bool)
      (s : ℝ), 0 < s → s < h → ∃ τ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      MemLp τ 2 (volume.restrict {w : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |w k| < s}) ∧
      Tendsto (fun v : ℝ => eLpNorm
        (fun w => Φ ((signedPairChart i j negI negJ).symm
          ((finSuccEquivProd (d + 2)).symm
            (h, (finSuccEquivProd (d + 1)).symm (h - v, w)))) - τ w) 2
        (volume.restrict {w : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |w k| < s}))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun v : ℝ => eLpNorm
        (fun w => Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap (d + 1)
          ((finSuccEquivProd (d + 2)).symm
            (h, (finSuccEquivProd (d + 1)).symm (h - v, w))))) - τ w) 2
        (volume.restrict {w : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |w k| < s}))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (MemW1pWitness.cubeRadial hh hf htraces).weakGrad = cubeRadialField hf := rfl

end DeGiorgi
end

/-! Vector filling from one common vector trace, with actual Hilbert--Schmidt energy. -/

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace DeGiorgi

variable {d q : ℕ} {h : ℝ}
variable {Φ : EuclideanSpace ℝ (Fin (d + 3)) → EuclideanSpace ℝ (Fin q)}
variable (hh : 0 < h)
variable (hf : ∀ a : Fin q, ∀ f : Fin (d + 3) × Bool,
  MemW1pWitness 2 (cubeFaceValue (n := d + 1) h (fun x => Φ x a) f)
    {y : EuclideanSpace ℝ (Fin (d + 2)) | ∀ j, |y j| < h})
variable (htraces : ∀ (i j : Fin (d + 3)), i ≠ j → ∀ (negI negJ : Bool)
  (s : ℝ), 0 < s → s < h → ∃ τ : EuclideanSpace ℝ (Fin (d + 1)) →
    EuclideanSpace ℝ (Fin q),
  MemLp τ 2 (volume.restrict {w : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |w k| < s}) ∧
  Tendsto (fun v : ℝ => eLpNorm
    (fun w => Φ ((signedPairChart i j negI negJ).symm
      ((finSuccEquivProd (d + 2)).symm
        (h, (finSuccEquivProd (d + 1)).symm (h - v, w)))) - τ w) 2
    (volume.restrict {w : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |w k| < s}))
    (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
  Tendsto (fun v : ℝ => eLpNorm
    (fun w => Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap (d + 1)
      ((finSuccEquivProd (d + 2)).symm
        (h, (finSuccEquivProd (d + 1)).symm (h - v, w))))) - τ w) 2
    (volume.restrict {w : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |w k| < s}))
    (𝓝[>] (0 : ℝ)) (𝓝 0))

/-- Coordinate witnesses for the one literal vector radial map. Each scalar
construction receives the coordinates of the SAME vector edge trace. -/
def MemW1pWitness.cubeRadialVector : ∀ a : Fin q,
    MemW1pWitness 2 (fun x => Φ (cubeRadialProjection h x) a)
      {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h} := by
  intro a
  apply MemW1pWitness.cubeRadial hh (hf a)
  intro i j hij negI negJ s hs hsh
  obtain ⟨τ, hτ, hfirst, hsecond⟩ := htraces i j hij negI negJ s hs hsh
  refine ⟨fun w => τ w a, hτ.eval_piLp a, ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfirst
      (fun _ => zero_le)
    intro v
    have he := eLpNorm_eval_euclidean_le
      (fun w : EuclideanSpace ℝ (Fin (d + 1)) =>
        Φ ((signedPairChart i j negI negJ).symm
          ((finSuccEquivProd (d + 2)).symm
            (h, (finSuccEquivProd (d + 1)).symm (h - v, w)))) - τ w) 2
      (volume.restrict {w : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |w k| < s}) a
    simpa only [WithLp.ofLp_sub, Pi.sub_apply] using he
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsecond
      (fun _ => zero_le)
    intro v
    have he := eLpNorm_eval_euclidean_le
      (fun w : EuclideanSpace ℝ (Fin (d + 1)) =>
        Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap (d + 1)
          ((finSuccEquivProd (d + 2)).symm
            (h, (finSuccEquivProd (d + 1)).symm (h - v, w))))) - τ w) 2
      (volume.restrict {w : EuclideanSpace ℝ (Fin (d + 1)) | ∀ k, |w k| < s}) a
    simpa only [WithLp.ofLp_sub, Pi.sub_apply] using he

/-- The stored coordinate gradients are the actual finite signed-pyramid fields. -/
theorem MemW1pWitness.cubeRadialVector_weakGrad (a : Fin q) :
    (MemW1pWitness.cubeRadialVector hh hf htraces a).weakGrad = cubeRadialField (hf a) := rfl

include hh hf htraces in
/-- The literal vector filling is L2, rather than merely coordinatewise measurable. -/
theorem memLp_cubeRadialVector :
    MemLp (fun x => Φ (cubeRadialProjection h x)) 2
      (volume.restrict {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h}) :=
  MemLp.of_eval_piLp (fun a => (MemW1pWitness.cubeRadialVector hh hf htraces a).memLp)

/-- Exact value and actual Hilbert--Schmidt energy sums. The last factor is
`j λ / (2 (j - 2))` for cube dimension `j=d+3` and side length `λ=2h`. -/
theorem integral_cubeRadialVector_value_and_energy :
    (∫ x in {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h},
      ‖Φ (cubeRadialProjection h x)‖ ^ 2) =
      (h / ((d + 3 : ℕ) : ℝ)) * ∑ a : Fin q, ∑ f : Fin (d + 3) × Bool,
        ∫ y in {y : EuclideanSpace ℝ (Fin (d + 2)) | ∀ j, |y j| < h},
          ‖cubeFaceValue h (fun x => Φ x a) f y‖ ^ 2 ∧
    (∫ x in {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h},
      weakEnergyDensity (MemW1pWitness.cubeRadialVector hh hf htraces) x) =
      (h / ((d + 1 : ℕ) : ℝ)) * ∑ a : Fin q, ∑ f : Fin (d + 3) × Bool,
        ∫ y in {y : EuclideanSpace ℝ (Fin (d + 2)) | ∀ j, |y j| < h},
          (‖(hf a f).weakGrad y‖ ^ 2 + h⁻¹ ^ 2 * ⟪(hf a f).weakGrad y, y⟫ ^ 2) ∧
    (∫ x in {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h},
      weakEnergyDensity (MemW1pWitness.cubeRadialVector hh hf htraces) x) ≤
      ((((d + 1 : ℕ) : ℝ) + 2) * h / ((d + 1 : ℕ) : ℝ)) *
        ∑ a : Fin q, ∑ f : Fin (d + 3) × Bool,
          ∫ y in {y : EuclideanSpace ℝ (Fin (d + 2)) | ∀ j, |y j| < h},
            ‖(hf a f).weakGrad y‖ ^ 2 := by
  let hw := MemW1pWitness.cubeRadialVector hh hf htraces
  have hscalar := fun a : Fin q =>
    integral_cubeRadialValue_and_field hh (by omega : 1 ≤ d + 1) (hf a)
  have hv : (∫ x in {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h},
      ‖Φ (cubeRadialProjection h x)‖ ^ 2) =
      ∑ a : Fin q, ∫ x in {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h},
        ‖Φ (cubeRadialProjection h x) a‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    exact integral_finsetSum Finset.univ (fun a _ => (hw a).memLp.norm.integrable_sq)
  have he : (∫ x in {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h},
      weakEnergyDensity hw x) =
      ∑ a : Fin q, ∫ x in {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h},
        ‖cubeRadialField (hf a) x‖ ^ 2 := by
    simp_rw [weakEnergyDensity_eq_sum_norm_weakGrad]
    rw [integral_finsetSum Finset.univ (fun a _ => (hw a).weakGrad_memLp.norm.integrable_sq)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => (hscalar a).1)
  · change (∫ x in {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h},
        weakEnergyDensity hw x) = _
    rw [he, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => (hscalar a).2.1)
  · change (∫ x in {x : EuclideanSpace ℝ (Fin (d + 3)) | ∀ j, |x j| < h},
        weakEnergyDensity hw x) ≤ _
    rw [he, Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => (hscalar a).2.2)

end DeGiorgi
end
