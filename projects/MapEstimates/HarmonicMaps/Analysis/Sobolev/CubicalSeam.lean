/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Normed.CoordinateBounded
import HarmonicMaps.MeasureTheory.CubicalSeamTrace
import HarmonicMaps.Geometry.CubicalSeam
import HarmonicMaps.Analysis.Sobolev.FacePyramid
import HarmonicMaps.Analysis.Sobolev.FlatInterfacePasting
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
import Mathlib.Analysis.Normed.Affine.Isometry

import HarmonicMaps.Geometry.CubicalFaces
import HarmonicMaps.Analysis.Sobolev.LinearIsometryPullback

/-!
# Actual local Sobolev pasting of adjacent positive face pyramids

Two actual face H1 witnesses and their original common inward edge trace
produce one local piecewise H1 map with the exact adjoint-transported gradient
and additive energy. Physical dimension is at least three.

Source: Chow--Jiang--Naber, Chapter3, V141/V142 working revisions
`l:minimizing:adjacent_pyramid_pasting`. Original boundary trace construction
remains a separate obligation.
Signed face pairs and their actual local neighborhoods are supplied below.
-/

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal Topology

namespace DeGiorgi

private theorem isOpen_seamPatch {n : ℕ} {a b c : ℝ} (ha : 0 < a)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S) :
    IsOpen (cubicalSeamPatch a b c S) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx0 : x.1 ≠ 0 := (ha.trans hx.1.1).ne'
  have hc : ContinuousAt
      (fun y : ℝ × EuclideanSpace ℝ (Fin n) => (c / y.1) • y.2) x :=
    (continuousAt_const.div continuous_fst.continuousAt hx0).smul
      continuous_snd.continuousAt
  exact inter_mem ((isOpen_Ioo.preimage continuous_fst).mem_nhds hx.1)
    (hc.preimage_mem_nhds (hS.mem_nhds hx.2))

private theorem isBounded_seamPatch {n : ℕ} {a b c : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (cubicalSeamPatch a b c S) := by
  let H : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) :=
    fun p => (p.1, (p.1 / c) • p.2)
  have hH : Continuous H := continuous_fst.prodMk
    ((continuous_fst.div_const c).smul continuous_snd)
  have hK : IsCompact (H '' (Icc a b ×ˢ closure S)) :=
    (isCompact_Icc.prod hS.isCompact_closure).image hH
  apply hK.isBounded.subset
  intro x hx
  have hx0 : x.1 ≠ 0 := (ha.trans hx.1.1).ne'
  refine ⟨(x.1, (c / x.1) • x.2), ⟨⟨hx.1.1.le, hx.1.2.le⟩,
    subset_closure hx.2⟩, ?_⟩
  apply Prod.ext
  · rfl
  · change (x.1 / c) • ((c / x.1) • x.2) = x.2
    rw [smul_smul]
    have heq : x.1 / c * (c / x.1) = 1 := by field_simp [hc, hx0]
    rw [heq, one_smul]

/-- The actual two degree-zero extensions paste locally across the regular
seam, from their original common face-edge trace. The same piecewise map and
the actual adjoint-transported weak gradients are retained, together with
the additive energy identity. The physical dimension is n+2≥3. -/
theorem exists_positiveFaces_pasted_memW1p {n : ℕ} (hn : 1 ≤ n)
    {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a < b)
    (hbc : b < Real.sqrt 2 * h)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    (hstar : StarConvex ℝ 0 S)
    (hScube : S ⊆ {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| < h})
    {φPos φNeg : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hφPos : MemW1pWitness 2 φPos
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |x i| < h})
    (hφNeg : MemW1pWitness 2 φNeg
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |x i| < h})
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : MemLp τ 2 (volume.restrict S))
    (htracePos : Tendsto (fun v : ℝ => eLpNorm
      (fun w => φPos ((finSuccEquivProd n).symm (h - v, w)) - τ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htraceNeg : Tendsto (fun v : ℝ => eLpNorm
      (fun w => φNeg ((finSuccEquivProd n).symm (h - v, w)) - τ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    let B := (finSuccEquivProd n) ⁻¹' cubicalSeamPatch a b (Real.sqrt 2 * h) S
    let e := positiveSeamCoordinates n
    let swap := positiveFaceSwap n
    let u := fun x => if (e x).1 < 0 then φNeg (faceProjection h (swap x))
      else φPos (faceProjection h x)
    let GPos := faceGradientPullback h hφPos.weakGrad
    let GNeg := fun x => swap.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
      (faceGradientPullback h hφNeg.weakGrad (swap x))
    ∃ r : ℝ, 0 < r ∧ r < Real.sqrt 2 * h - b ∧
      ∃ hw : MemW1pWitness 2 u (e ⁻¹' (Ioo (-r) r ×ˢ B)),
        (∀ x, hw.weakGrad x = if (e x).1 < 0 then GNeg x else GPos x) ∧
        (∫ x in e ⁻¹' (Ioo (-r) r ×ˢ B), ‖hw.weakGrad x‖ ^ 2) =
          (∫ x in e ⁻¹' (Ioo (-r) 0 ×ˢ B), ‖GNeg x‖ ^ 2) +
          ∫ x in e ⁻¹' (Ioo 0 r ×ˢ B), ‖GPos x‖ ^ 2 := by
  have hbounded := EuclideanSpace.isBounded_of_forall_abs_le
    (fun z hz i => (hScube hz i).le)
  let C := {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |x i| < h}
  let Bp := cubicalSeamPatch a b (Real.sqrt 2 * h) S
  let B := (finSuccEquivProd n) ⁻¹' Bp
  let e := positiveSeamCoordinates n
  let swap := positiveFaceSwap n
  let u := fun x => if (e x).1 < 0 then φNeg (faceProjection h (swap x))
    else φPos (faceProjection h x)
  let T := fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
    τ ((Real.sqrt 2 * h / (finSuccEquivProd n x).1) • (finSuccEquivProd n x).2)
  have hc : 0 < Real.sqrt 2 * h := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hh
  have hC : IsOpen C := isOpen_coordinateCube h (n + 1)
  have hBp : IsOpen Bp := isOpen_seamPatch ha hS
  have hB : IsOpen B := hBp.preimage (finSuccEquivProd n).continuous
  have hBbounded : Bornology.IsBounded B := by
    have hBpbounded : Bornology.IsBounded Bp :=
      isBounded_seamPatch (b := b) ha hc.ne' hbounded
    have hcompact := hBpbounded.isCompact_closure.image
      (finSuccEquivProd n).symm.continuous
    apply hcompact.isBounded.subset
    intro x hx
    exact ⟨finSuccEquivProd n x, subset_closure hx,
      (finSuccEquivProd n).symm_apply_apply x⟩
  let : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr hBbounded.measure_lt_top.ne
  have heT : MeasurePreserving (finSuccEquivProd n) (volume.restrict B)
      (((volume : Measure ℝ).prod volume).restrict Bp) :=
    (measurePreserving_finSuccEquivProd n).restrict_preimage hBp.measurableSet
  obtain ⟨r, hr, hrmargin, hTp, hdata, hlimPos, hlimNeg⟩ :=
    exists_pos_radius_positiveFaces_common_normal_trace hh ha hab hbc hS.measurableSet
      hstar hScube hφPos.memLp hφNeg.memLp hτ htracePos htraceNeg
  have hpoint (q : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
      positiveSeamPoint q (finSuccEquivProd n x) = e.symm (q, x) := by
    simp only [positiveSeamPoint, ContinuousLinearEquiv.symm_apply_apply, e]
  have hslicePos (q : ℝ) (hq : 0 < q) (x : EuclideanSpace ℝ (Fin (n + 1))) :
      u (e.symm (q, x)) = φPos (faceProjection h (positiveSeamPoint q (finSuccEquivProd n x))) := by
    rw [hpoint]
    change (if (e (e.symm (q, x))).1 < 0 then _ else _) = _
    rw [e.apply_symm_apply]
    exact ite_eq_right (not_lt.mpr hq.le)
  have hsliceNeg (q : ℝ) (hq : 0 < q) (x : EuclideanSpace ℝ (Fin (n + 1))) :
      u (e.symm (-q, x)) =
        φNeg (faceProjection h (swap (positiveSeamPoint (-q) (finSuccEquivProd n x)))) := by
    rw [hpoint]
    change (if (e (e.symm (-q, x))).1 < 0 then _ else _) = _
    rw [e.apply_symm_apply]
    exact ite_eq_left (by linarith : -q < 0)
  have hPosSubset : e ⁻¹' (Ioo 0 r ×ˢ B) ⊆
      (finSuccEquivProd (n + 1)) ⁻¹' facePyramid h C := by
    intro x hx
    have hp := (hdata (e x).1 hx.1).2.2 (finSuccEquivProd n (e x).2) hx.2
    have heq : positiveSeamPoint (e x).1 (finSuccEquivProd n (e x).2) = x := by
      rw [hpoint, e.symm_apply_apply]
    change finSuccEquivProd (n + 1) x ∈ facePyramid h C
    simpa only [heq, C] using hp.1
  have hNegSubset : e ⁻¹' (Ioo (-r) 0 ×ˢ B) ⊆
      swap ⁻¹' ((finSuccEquivProd (n + 1)) ⁻¹' facePyramid h C) := by
    intro x hx
    have hq : -(e x).1 ∈ Ioo 0 r := ⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩
    have hp := (hdata (-(e x).1) hq).2.2 (finSuccEquivProd n (e x).2) hx.2
    have heq : positiveSeamPoint (-(-(e x).1)) (finSuccEquivProd n (e x).2) = x := by
      rw [neg_neg, hpoint, e.symm_apply_apply]
    change finSuccEquivProd (n + 1) (swap x) ∈ facePyramid h C
    simpa only [heq, C, swap] using hp.2
  let hpyrPos := hφPos.facePyramid hC.measurableSet hh (by omega : 2 ≤ n + 1)
    (fun y hy i => (hy i).le)
  let hpyrNeg := (hφNeg.facePyramid hC.measurableSet hh (by omega : 2 ≤ n + 1)
    (fun y hy i => (hy i).le)).compLinearIsometryEquiv (by norm_num) swap
  have hOp : IsOpen (e ⁻¹' (Ioo 0 r ×ˢ B)) := (isOpen_Ioo.prod hB).preimage e.continuous
  have hOm : IsOpen (e ⁻¹' (Ioo (-r) 0 ×ˢ B)) := (isOpen_Ioo.prod hB).preimage e.continuous
  let hp : MemW1pWitness 2 u (e ⁻¹' (Ioo 0 r ×ˢ B)) :=
    (MemW1pWitness.restrict hOp hPosSubset hpyrPos).congr
    (ae_restrict_of_forall_mem hOp.measurableSet (fun x hx => by
      change φPos (faceProjection h x) = if (e x).1 < 0 then _ else _
      exact (ite_eq_right (not_lt.mpr hx.1.1.le)).symm))
  let hm : MemW1pWitness 2 u (e ⁻¹' (Ioo (-r) 0 ×ˢ B)) :=
    (MemW1pWitness.restrict hOm hNegSubset hpyrNeg).congr
    (ae_restrict_of_forall_mem hOm.measurableSet (fun x hx => by
      change φNeg (faceProjection h (swap x)) = if (e x).1 < 0 then _ else _
      exact (ite_eq_left hx.1.2).symm))
  have hT : MemLp T 2 (volume.restrict B) := hTp.comp_measurePreserving heT
  have hsPos : ∀ q ∈ Ioo 0 r, MemLp (fun x => u (e.symm (q, x))) 2 (volume.restrict B) := by
    intro q hq
    have hp := (hdata q hq).1.comp_measurePreserving heT
    simpa only [Function.comp_def, hslicePos q hq.1] using hp
  have hsNeg : ∀ q ∈ Ioo 0 r, MemLp (fun x => u (e.symm (-q, x))) 2 (volume.restrict B) := by
    intro q hq
    have hm := (hdata q hq).2.1.comp_measurePreserving heT
    simpa only [Function.comp_def, hsliceNeg q hq.1] using hm
  have hlPos : Tendsto (fun q : ℝ => eLpNorm
      (fun x => u (e.symm (q, x)) - T x) 2 (volume.restrict B))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply hlimPos.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with q hq hqr
    change 0 < q at hq
    have hi := eLpNorm_comp_measurePreserving (p := 2)
      (((hdata q ⟨hq, hqr⟩).1.sub hTp).aestronglyMeasurable) heT
    simpa only [Function.comp_def, Pi.sub_def, T, hslicePos q hq] using hi.symm
  have hlNeg : Tendsto (fun q : ℝ => eLpNorm
      (fun x => u (e.symm (-q, x)) - T x) 2 (volume.restrict B))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply hlimNeg.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with q hq hqr
    change 0 < q at hq
    have hi := eLpNorm_comp_measurePreserving (p := 2)
      (((hdata q ⟨hq, hqr⟩).2.1.sub hTp).aestronglyMeasurable) heT
    simpa only [Function.comp_def, Pi.sub_def, T, hsliceNeg q hq, swap] using hi.symm
  let hw := MemW1pWitness.pasteCylinder hB e (measurePreserving_positiveSeamCoordinates n)
    hr hr hm hp hT hsNeg hsPos hlNeg hlPos
  refine ⟨r, hr, hrmargin, hw, ?_, ?_⟩
  · intro x
    rfl
  · exact MemW1pWitness.integral_sq_norm_weakGrad_pasteCylinder hB e
      (measurePreserving_positiveSeamCoordinates n) hr hr hm hp hT hsNeg hsPos hlNeg hlPos

end DeGiorgi
end

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal

namespace DeGiorgi

private def MemW1pWitness.compCubeIsometry {d : ℕ} {p : ℝ≥0∞} {h : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemW1pWitness p f {y : EuclideanSpace ℝ (Fin d) | ∀ k, |y k| < h})
    (hp : 1 ≤ p)
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hT : ∀ y, (∀ k, |T y k| < h) ↔ ∀ k, |y k| < h) :
    MemW1pWitness p (fun y => f (T y))
      {y : EuclideanSpace ℝ (Fin d) | ∀ k, |y k| < h} := by
  have hpre : T ⁻¹' {y : EuclideanSpace ℝ (Fin d) | ∀ k, |y k| < h} =
      {y : EuclideanSpace ℝ (Fin d) | ∀ k, |y k| < h} := by
    ext y
    exact hT y
  let hc := hf.compLinearIsometryEquiv hp T
  exact
    { memLp := by simpa only [hpre] using hc.memLp
      weakGrad := hc.weakGrad
      weakGrad_component_memLp := fun k => by
        simpa only [hpre] using hc.weakGrad_component_memLp k
      isWeakGrad := by simpa only [hpre] using hc.isWeakGrad }

/-- Derive the first pair-frame Sobolev datum from its one fixed face witness. -/
def MemW1pWitness.fixedFaceToPairFirst {n : ℕ} {p : ℝ≥0∞} {h : ℝ}
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    {i j : Fin (n + 2)} {negI : Bool}
    (hf : MemW1pWitness p
      (fun y => Φ ((fixedSignedFaceChart i negI).symm
        ((finSuccEquivProd (n + 1)).symm (h, y))))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h})
    (hp : 1 ≤ p) (hh : 0 < h) (hij : i ≠ j) (negJ : Bool) :
    MemW1pWitness p
      (fun y => Φ ((signedPairChart i j negI negJ).symm
        ((finSuccEquivProd (n + 1)).symm (h, y))))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h} := by
  let T := signedPairFirstFaceTail hij negI negJ
  let hc := hf.compCubeIsometry hp T
    (signedPairFirstFaceTail_mem_openCube_iff hij negI negJ hh)
  exact hc.congr (Eventually.of_forall (fun y =>
    (congrArg Φ (signedPairFirstFaceTail_insert hij negI negJ h y)).symm))

/-- The first stored gradient is exactly the adjoint of the actual tail map. -/
theorem MemW1pWitness.fixedFaceToPairFirst_weakGrad {n : ℕ} {p : ℝ≥0∞} {h : ℝ}
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    {i j : Fin (n + 2)} {negI : Bool}
    (hf : MemW1pWitness p
      (fun y => Φ ((fixedSignedFaceChart i negI).symm
        ((finSuccEquivProd (n + 1)).symm (h, y))))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h})
    (hp : 1 ≤ p) (hh : 0 < h) (hij : i ≠ j) (negJ : Bool)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (hf.fixedFaceToPairFirst hp hh hij negJ).weakGrad y =
      (signedPairFirstFaceTail hij negI negJ).toContinuousLinearEquiv.toContinuousLinearMap.adjoint
        (hf.weakGrad (signedPairFirstFaceTail hij negI negJ y)) := rfl

/-- Derive the second pair-frame Sobolev datum from its one fixed face witness. -/
def MemW1pWitness.fixedFaceToPairSecond {n : ℕ} {p : ℝ≥0∞} {h : ℝ}
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    (i : Fin (n + 2)) {j : Fin (n + 2)} (negI : Bool) {negJ : Bool}
    (hf : MemW1pWitness p
      (fun y => Φ ((fixedSignedFaceChart j negJ).symm
        ((finSuccEquivProd (n + 1)).symm (h, y))))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h})
    (hp : 1 ≤ p) (hh : 0 < h) :
    MemW1pWitness p
      (fun y => Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap n
        ((finSuccEquivProd (n + 1)).symm (h, y)))))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h} := by
  let T := signedPairSecondFaceTail i j negI negJ
  let hc := hf.compCubeIsometry hp T
    (signedPairSecondFaceTail_mem_openCube_iff i j negI negJ hh)
  exact hc.congr (Eventually.of_forall (fun y =>
    (congrArg Φ (signedPairSecondFaceTail_insert i j negI negJ h y)).symm))

/-- The second stored gradient is exactly the adjoint of the actual tail map. -/
theorem MemW1pWitness.fixedFaceToPairSecond_weakGrad {n : ℕ} {p : ℝ≥0∞} {h : ℝ}
    {Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    (i : Fin (n + 2)) {j : Fin (n + 2)} (negI : Bool) {negJ : Bool}
    (hf : MemW1pWitness p
      (fun y => Φ ((fixedSignedFaceChart j negJ).symm
        ((finSuccEquivProd (n + 1)).symm (h, y))))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h})
    (hp : 1 ≤ p) (hh : 0 < h) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (MemW1pWitness.fixedFaceToPairSecond i negI hf hp hh).weakGrad y =
      (signedPairSecondFaceTail i j negI negJ).toContinuousLinearEquiv.toContinuousLinearMap.adjoint
        (hf.weakGrad (signedPairSecondFaceTail i j negI negJ y)) := rfl

end DeGiorgi
end

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal Topology

namespace DeGiorgi

/-- A single boundary representative gives one actual H¹ radial map near any
signed seam. For distinct i,j the chart's first two coordinates are precisely
the requested signed coordinates. The two original face-edge traces, rather
than a normal trace of the extension, are the analytic inputs. -/
theorem exists_signedFaces_radial_pasted_memW1p {n : ℕ} (hn : 1 ≤ n)
    (i j : Fin (n + 2)) (negI negJ : Bool)
    {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a < b)
    (hbc : b < Real.sqrt 2 * h)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    (hstar : StarConvex ℝ 0 S)
    (hScube : S ⊆ {z : EuclideanSpace ℝ (Fin n) | ∀ k, |z k| < h})
    (Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    (hφPos : MemW1pWitness 2
      (fun y => Φ ((signedPairChart i j negI negJ).symm
        ((finSuccEquivProd (n + 1)).symm (h, y))))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h})
    (hφNeg : MemW1pWitness 2
      (fun y => Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap n
        ((finSuccEquivProd (n + 1)).symm (h, y)))))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h})
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : MemLp τ 2 (volume.restrict S))
    (htracePos : Tendsto (fun v : ℝ => eLpNorm
      (fun w => Φ ((signedPairChart i j negI negJ).symm
        ((finSuccEquivProd (n + 1)).symm
          (h, (finSuccEquivProd n).symm (h - v, w)))) - τ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htraceNeg : Tendsto (fun v : ℝ => eLpNorm
      (fun w => Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap n
        ((finSuccEquivProd (n + 1)).symm
          (h, (finSuccEquivProd n).symm (h - v, w))))) - τ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    let A := signedPairChart i j negI negJ
    let B := (finSuccEquivProd n) ⁻¹' cubicalSeamPatch a b (Real.sqrt 2 * h) S
    let e := positiveSeamCoordinates n
    let GPos := faceGradientPullback h hφPos.weakGrad
    let GNeg := fun x => (positiveFaceSwap n).toContinuousLinearEquiv.toContinuousLinearMap.adjoint
      (faceGradientPullback h hφNeg.weakGrad (positiveFaceSwap n x))
    ∃ r : ℝ, 0 < r ∧ r < Real.sqrt 2 * h - b ∧
      ∃ hw : MemW1pWitness 2 (fun x => Φ (cubeRadialProjection h x))
        (A ⁻¹' (e ⁻¹' (Ioo (-r) r ×ˢ B))),
        ∀ x, hw.weakGrad x = A.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
          (if (e (A x)).1 < 0 then GNeg (A x) else GPos (A x)) := by
  let A := signedPairChart i j negI negJ
  let B := (finSuccEquivProd n) ⁻¹' cubicalSeamPatch a b (Real.sqrt 2 * h) S
  let e := positiveSeamCoordinates n
  let φPos := fun y => Φ (A.symm ((finSuccEquivProd (n + 1)).symm (h, y)))
  let φNeg := fun y => Φ (A.symm (positiveFaceSwap n
    ((finSuccEquivProd (n + 1)).symm (h, y))))
  let u := fun x => if (e x).1 < 0 then φNeg (faceProjection h (positiveFaceSwap n x))
    else φPos (faceProjection h x)
  obtain ⟨r, hr, hrmargin, hw0, hgrad, _henergy⟩ :=
    exists_positiveFaces_pasted_memW1p hn hh ha hab hbc hS hstar hScube
      hφPos hφNeg hτ htracePos htraceNeg
  let Ω := A ⁻¹' (e ⁻¹' (Ioo (-r) r ×ˢ B))
  have hB : IsOpen B := (isOpen_seamPatch ha hS).preimage (finSuccEquivProd n).continuous
  have hΩ : IsOpen Ω := ((isOpen_Ioo.prod hB).preimage e.continuous).preimage A.continuous
  have hprod : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ∂volume, p.1 ≠ 0 := by
    exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))).ae
      ((volume : Measure ℝ).ae_ne 0)
  have he : MeasurePreserving (fun x => e (A x)) :=
    (measurePreserving_positiveSeamCoordinates n).comp A.measurePreserving
  have hnonzero : ∀ᵐ x : EuclideanSpace ℝ (Fin (n + 2)) ∂volume,
      (e (A x)).1 ≠ 0 := he.quasiMeasurePreserving.ae hprod
  have hpoint (q : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
      positiveSeamPoint q (finSuccEquivProd n z) = e.symm (q, z) := by
    simp only [positiveSeamPoint, ContinuousLinearEquiv.symm_apply_apply, e]
  have heq : (fun x => u (A x)) =ᵐ[volume.restrict Ω]
      (fun x => Φ (cubeRadialProjection h x)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, ae_restrict_of_ae hnonzero]
      with x hx hxne
    change ((e (A x)).1 ∈ Ioo (-r) r) ∧ (e (A x)).2 ∈ B at hx
    have hp : (finSuccEquivProd n (e (A x)).2).1 ∈ Ioo a b ∧
        (Real.sqrt 2 * h / (finSuccEquivProd n (e (A x)).2).1) •
          (finSuccEquivProd n (e (A x)).2).2 ∈ S := hx.2
    by_cases hneg : (e (A x)).1 < 0
    · have hq : 0 < -(e (A x)).1 := neg_pos.mpr hneg
      have hqm : -(e (A x)).1 < Real.sqrt 2 * h - b := by
        linarith [hx.1.1]
      have hmem := positiveSeamPoint_mem_second_facePyramid hh ha hq hqm hstar hScube hp
      have hxp : positiveSeamPoint (-(-(e (A x)).1))
          (finSuccEquivProd n (e (A x)).2) = A x := by
        rw [neg_neg, hpoint, e.symm_apply_apply]
      rw [hxp] at hmem
      change (if (e (A x)).1 < 0 then φNeg (faceProjection h (positiveFaceSwap n (A x)))
        else φPos (faceProjection h (A x))) = _
      rw [ite_eq_left hneg]
      exact signed_secondFace_radial_agreement i j negI negJ hh Φ hmem
    · have hq : 0 < (e (A x)).1 := by
        have hle := le_of_not_gt hneg
        exact lt_of_le_of_ne hle (Ne.symm hxne)
      have hqm : (e (A x)).1 < Real.sqrt 2 * h - b := hx.1.2.trans hrmargin
      have hmem := positiveSeamPoint_mem_first_facePyramid hh ha hq hqm hstar hScube hp
      have hxp : positiveSeamPoint (e (A x)).1
          (finSuccEquivProd n (e (A x)).2) = A x := by
        rw [hpoint, e.symm_apply_apply]
      rw [hxp] at hmem
      change (if (e (A x)).1 < 0 then φNeg (faceProjection h (positiveFaceSwap n (A x)))
        else φPos (faceProjection h (A x))) = _
      rw [ite_eq_right hneg]
      exact signed_firstFace_radial_agreement i j negI negJ hh Φ hmem
  let hw := (hw0.compLinearIsometryEquiv (by norm_num) A).congr heq
  refine ⟨r, hr, hrmargin, hw, ?_⟩
  intro x
  change A.toContinuousLinearEquiv.toContinuousLinearMap.adjoint (hw0.weakGrad (A x)) = _
  rw [hgrad]

end DeGiorgi
end

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal Topology

namespace DeGiorgi

/-- One actual signed paste from fixed face witnesses, with the same map and
exact transformed gradient. Boundedness of the trimmed patch is derived. -/
theorem exists_fixedFaces_radial_pasted_memW1p {n : ℕ} (hn : 1 ≤ n)
    {i j : Fin (n + 2)} (hij : i ≠ j) (negI negJ : Bool)
    {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a < b)
    (hbc : b < Real.sqrt 2 * h)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    (hstar : StarConvex ℝ 0 S)
    (hScube : S ⊆ {z : EuclideanSpace ℝ (Fin n) | ∀ k, |z k| < h})
    (Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    (hφPos : MemW1pWitness 2
      (fun y => Φ ((fixedSignedFaceChart i negI).symm
        ((finSuccEquivProd (n + 1)).symm (h, y))))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h})
    (hφNeg : MemW1pWitness 2
      (fun y => Φ ((fixedSignedFaceChart j negJ).symm
        ((finSuccEquivProd (n + 1)).symm (h, y))))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h})
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : MemLp τ 2 (volume.restrict S))
    (htracePos : Tendsto (fun v : ℝ => eLpNorm
      (fun w => Φ ((signedPairChart i j negI negJ).symm
        ((finSuccEquivProd (n + 1)).symm
          (h, (finSuccEquivProd n).symm (h - v, w)))) - τ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htraceNeg : Tendsto (fun v : ℝ => eLpNorm
      (fun w => Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap n
        ((finSuccEquivProd (n + 1)).symm
          (h, (finSuccEquivProd n).symm (h - v, w))))) - τ w) 2
      (volume.restrict S)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    let hp := hφPos.fixedFaceToPairFirst (by norm_num) hh hij negJ
    let hm := MemW1pWitness.fixedFaceToPairSecond i negI hφNeg (by norm_num) hh
    let A := signedPairChart i j negI negJ
    let B := (finSuccEquivProd n) ⁻¹' cubicalSeamPatch a b (Real.sqrt 2 * h) S
    let e := positiveSeamCoordinates n
    let GPos := faceGradientPullback h hp.weakGrad
    let GNeg := fun x => (positiveFaceSwap n).toContinuousLinearEquiv.toContinuousLinearMap.adjoint
      (faceGradientPullback h hm.weakGrad (positiveFaceSwap n x))
    ∃ r : ℝ, 0 < r ∧ r < Real.sqrt 2 * h - b ∧
      ∃ hw : MemW1pWitness 2 (fun x => Φ (cubeRadialProjection h x))
        (A ⁻¹' (e ⁻¹' (Ioo (-r) r ×ˢ B))),
        ∀ x, hw.weakGrad x = A.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
          (if (e (A x)).1 < 0 then GNeg (A x) else GPos (A x)) := by
  exact exists_signedFaces_radial_pasted_memW1p hn i j negI negJ
    hh ha hab hbc hS hstar hScube Φ
    (hφPos.fixedFaceToPairFirst (by norm_num) hh hij negJ)
    (MemW1pWitness.fixedFaceToPairSecond i negI hφNeg (by norm_num) hh)
    hτ htracePos htraceNeg

/-- Fixed face H¹ data and genuine common edge traces give an actual H¹
neighborhood of every regular double maximum of the same radial map. -/
theorem exists_memW1p_radial_nhds_of_double_max {n : ℕ} (hn : 1 ≤ n)
    {h : ℝ} (Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    (hfaces : ∀ (i : Fin (n + 2)) (negI : Bool), MemW1pWitness 2
      (fun y => Φ ((fixedSignedFaceChart i negI).symm
        ((finSuccEquivProd (n + 1)).symm (h, y))))
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |y k| < h})
    (htraces : ∀ (i j : Fin (n + 2)), i ≠ j → ∀ (negI negJ : Bool)
      (s : ℝ), 0 < s → s < h → ∃ τ : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp τ 2 (volume.restrict {w : EuclideanSpace ℝ (Fin n) | ∀ k, |w k| < s}) ∧
      Tendsto (fun v : ℝ => eLpNorm
        (fun w => Φ ((signedPairChart i j negI negJ).symm
          ((finSuccEquivProd (n + 1)).symm
            (h, (finSuccEquivProd n).symm (h - v, w)))) - τ w) 2
        (volume.restrict {w : EuclideanSpace ℝ (Fin n) | ∀ k, |w k| < s}))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun v : ℝ => eLpNorm
        (fun w => Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap n
          ((finSuccEquivProd (n + 1)).symm
            (h, (finSuccEquivProd n).symm (h - v, w))))) - τ w) 2
        (volume.restrict {w : EuclideanSpace ℝ (Fin n) | ∀ k, |w k| < s}))
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : x ≠ 0) (hxh : ‖x.ofLp‖ < h)
    {i j : Fin (n + 2)} (hij : i ≠ j)
    (hi : |x i| = ‖x.ofLp‖) (hj : |x j| = ‖x.ofLp‖)
    (hrest : ∀ k, k ≠ i → k ≠ j → |x k| < ‖x.ofLp‖) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin (n + 2))), IsOpen Ω ∧ x ∈ Ω ∧
      Nonempty (MemW1pWitness 2 (fun z => Φ (cubeRadialProjection h z)) Ω) := by
  have hh : 0 < h := lt_of_le_of_lt (norm_nonneg x.ofLp) hxh
  obtain ⟨negI, negJ, a, b, s, ha, hab, hbc, hs, hsh, hpatch⟩ :=
    exists_signed_trimmed_cubicalSeamPatch hx hxh hij hi hj hrest
  let S := {w : EuclideanSpace ℝ (Fin n) | ∀ k, |w k| < s}
  have hS : IsOpen S := isOpen_coordinateCube s n
  have hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin n)) S := by
    intro y hy a b ha hb hab k
    simp only [smul_zero, zero_add]
    change |b * y k| < s
    rw [abs_mul, abs_of_nonneg hb]
    have hb1 : b ≤ 1 := by linarith
    exact (mul_le_of_le_one_left (abs_nonneg (y k)) hb1).trans_lt (hy k)
  have hScube : S ⊆ {w : EuclideanSpace ℝ (Fin n) | ∀ k, |w k| < h} :=
    fun w hw k => (hw k).trans hsh
  obtain ⟨τ, hτ, htp, htm⟩ := htraces i j hij negI negJ s hs hsh
  obtain ⟨r, hr, _hrm, hw, _hgrad⟩ :=
    exists_fixedFaces_radial_pasted_memW1p hn hij negI negJ
      hh ha hab hbc hS hstar hScube Φ (hfaces i negI) (hfaces j negJ) hτ htp htm
  let A := signedPairChart i j negI negJ
  let B := (finSuccEquivProd n) ⁻¹' cubicalSeamPatch a b (Real.sqrt 2 * h) S
  let Ω := A ⁻¹' ((positiveSeamCoordinates n) ⁻¹' (Ioo (-r) r ×ˢ B))
  have hB : IsOpen B := (isOpen_seamPatch ha hS).preimage (finSuccEquivProd n).continuous
  have hΩ : IsOpen Ω := ((isOpen_Ioo.prod hB).preimage
    (positiveSeamCoordinates n).continuous).preimage A.continuous
  exact ⟨Ω, hΩ, hpatch r hr, ⟨hw⟩⟩

end DeGiorgi
end
