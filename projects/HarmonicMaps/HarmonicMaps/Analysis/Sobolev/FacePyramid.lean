/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.FacePyramidEnergy
import HarmonicMaps.Analysis.Sobolev.WeightedCylinder
import HarmonicMaps.Analysis.Sobolev.CylindricalExtension
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The actual scalar Sobolev extension on a face pyramid

Construct the literal degree-zero extension from actual face H1 data. Its
stored weak gradient is the actual projection-adjoint field, with exact
Euclidean value and energy identities. The finite-energy range is dimension
at least three. Whole-cube seam gluing and removability are separate.

Source: Chow--Jiang--Naber, Chapter3, proposed V139,
`p:minimizing:face_pyramid_extension`; Hirsch arXiv:1402.2651v1, AppendixC,
LemmaC.2 supplies the radial construction reference. Only one face pyramid
is proved here, not the reference's entire compatible cube filling.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace DeGiorgi

private theorem integral_face_chart {d : ℕ} {h : ℝ} (hh : 0 < h)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in facePyramid h Ω, F x) =
      ∫ p, (h * p.1 ^ d) * F (facePyramidMap h p)
        ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω) := by
  have hμ : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
      (Ioo (0 : ℝ) 1 ×ˢ Ω) =
        (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa only [← Measure.volume_eq_prod, finrank_euclideanSpace_fin, smul_eq_mul, hμ] using
    integral_facePyramid_eq
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) hh hΩ F

private theorem fderiv_comp_face_chart {d : ℕ} (h : ℝ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (p v : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (φ ∘ facePyramidMap h) p v =
      fderiv ℝ φ (facePyramidMap h p) (h * v.1, p.1 • v.2 + v.1 • p.2) := by
  rw [fderiv_comp p (hφ.differentiable (by simp) _)
    (differentiable_facePyramidMap h p), ContinuousLinearMap.comp_apply,
    fderiv_facePyramidMap_apply]

private theorem fderiv_comp_face_chart_spatial {d : ℕ} (h : ℝ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (φ ∘ facePyramidMap h) p (0, EuclideanSpace.single i 1) =
      p.1 * fderiv ℝ φ (facePyramidMap h p) (0, EuclideanSpace.single i 1) := by
  rw [fderiv_comp_face_chart h hφ]
  simp only [mul_zero, zero_smul, add_zero]
  have heq : ((0 : ℝ), p.1 • EuclideanSpace.single i (1 : ℝ)) =
      p.1 • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
    ext <;> simp
  rw [heq, map_smul]
  rfl

private theorem linear_face_vector {d : ℕ}
    (L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    L (0, y) = ∑ i : Fin d, y i * L (0, EuclideanSpace.single i 1) := by
  classical
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    L.comp ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))
  change A y = ∑ i : Fin d, y i * A (EuclideanSpace.single i 1)
  nth_rw 1 [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, smul_eq_mul]

private theorem fderiv_comp_face_chart_axial {d : ℕ} (h : ℝ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (φ ∘ facePyramidMap h) p (1, 0) =
      h * fderiv ℝ φ (facePyramidMap h p) (1, 0) +
        ∑ i : Fin d, p.2 i *
          fderiv ℝ φ (facePyramidMap h p) (0, EuclideanSpace.single i 1) := by
  rw [fderiv_comp_face_chart h hφ]
  simp only [mul_one, smul_zero, one_smul, zero_add]
  have heq : (h, p.2) = h • (1, (0 : EuclideanSpace ℝ (Fin d))) + (0, p.2) := by
    ext <;> simp
  rw [heq, map_add, map_smul, linear_face_vector]
  rfl

private theorem face_chart_normal_weight {d : ℕ} (hd : 1 ≤ d) (h : ℝ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (h * p.1 ^ d) * fderiv ℝ φ (facePyramidMap h p) (1, 0) =
      p.1 ^ d * fderiv ℝ (φ ∘ facePyramidMap h) p (1, 0) -
        p.1 ^ (d - 1) * ∑ i : Fin d, p.2 i *
          fderiv ℝ (φ ∘ facePyramidMap h) p (0, EuclideanSpace.single i 1) := by
  have hpow : p.1 ^ d = p.1 ^ (d - 1) * p.1 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [fderiv_comp_face_chart_axial h hφ]
  simp_rw [fderiv_comp_face_chart_spatial h hφ]
  have hsum : (∑ i : Fin d, p.2 i *
      (p.1 * fderiv ℝ φ (facePyramidMap h p) (0, EuclideanSpace.single i 1))) =
      p.1 * ∑ i : Fin d, p.2 i *
        fderiv ℝ φ (facePyramidMap h p) (0, EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum, hpow]
  ring

private theorem face_inner_eq_sum {d : ℕ}
    (g y : EuclideanSpace ℝ (Fin d)) :
    ⟪g, y⟫ = ∑ i : Fin d, y i * g i := by
  simpa only [EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner,
    mul_comm] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner g y).symm

/-- The spatial weak derivatives of the literal degree-zero extension.
The same face witness supplies the actual coefficient on the right. -/
theorem MemW1pWitness.integral_facePyramid_spatial {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemW1pWitness 2 f Ω)
    {h : ℝ} (hh : 0 < h) (i : Fin d)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ facePyramid h Ω) :
    (∫ x in facePyramid h Ω,
      f ((h / x.1) • x.2) * fderiv ℝ φ x (0, EuclideanSpace.single i 1)) =
      -∫ x in facePyramid h Ω,
        ((h / x.1) * hf.weakGrad ((h / x.1) • x.2) i) * φ x := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt ((Nat.zero_le i.val).trans_lt i.isLt)
  let ψ := φ ∘ facePyramidMap h
  obtain ⟨hψ, hψc, hψs⟩ := compact_test_comp_facePyramidMap hh φ hφ hφc hφs
  have hweak := hf.integral_cylinder_power_spatial (d - 1) i ψ hψ hψc hψs
  let μ := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω)
  have hmem : ∀ᵐ p ∂μ, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ω := by
    change ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω),
      p ∈ Ioo (0 : ℝ) 1 ×ˢ Ω
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod hΩ)
  have hpow (t : ℝ) : t ^ d = t ^ (d - 1) * t := by
    rw [← pow_succ]
    congr 1
    omega
  have hleft : (∫ x in facePyramid h Ω,
      f ((h / x.1) • x.2) * fderiv ℝ φ x (0, EuclideanSpace.single i 1)) =
      h * ∫ p, f p.2 * (p.1 ^ (d - 1) *
        fderiv ℝ ψ p (0, EuclideanSpace.single i 1)) ∂μ := by
    rw [integral_face_chart hh hΩ, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hmem] with p hp
    have hy := congrArg Prod.snd (facePyramidInv_map hh.ne' p hp.1.1.ne')
    change (h * p.1 ^ d) * (f ((facePyramidInv h (facePyramidMap h p)).2) *
      fderiv ℝ φ (facePyramidMap h p) (0, EuclideanSpace.single i 1)) = _
    rw [hy]
    change _ = h * (f p.2 * (p.1 ^ (d - 1) *
      fderiv ℝ (φ ∘ facePyramidMap h) p (0, EuclideanSpace.single i 1)))
    rw [fderiv_comp_face_chart_spatial h hφ, hpow]
    ring
  have hright : (∫ x in facePyramid h Ω,
      ((h / x.1) * hf.weakGrad ((h / x.1) • x.2) i) * φ x) =
      h * ∫ p, hf.weakGrad p.2 i * (p.1 ^ (d - 1) * ψ p) ∂μ := by
    rw [integral_face_chart hh hΩ, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hmem] with p hp
    have hy := congrArg Prod.snd (facePyramidInv_map hh.ne' p hp.1.1.ne')
    change (h * p.1 ^ d) * (((h / (h * p.1)) *
      hf.weakGrad ((facePyramidInv h (facePyramidMap h p)).2) i) *
        φ (facePyramidMap h p)) = _
    rw [hy, hpow]
    change _ = h * (hf.weakGrad p.2 i * (p.1 ^ (d - 1) * φ (facePyramidMap h p)))
    field_simp [hh.ne', hp.1.1.ne']
  rw [hleft, hright, hweak, mul_neg]

/-- The normal weak derivative retains the radial correction term.
The proof uses the weighted cylinder cancellation, not a smoothness assertion
about the original face function. -/
theorem MemW1pWitness.integral_facePyramid_normal {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemW1pWitness 2 f Ω)
    {h : ℝ} (hh : 0 < h)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ facePyramid h Ω) :
    (∫ x in facePyramid h Ω,
      f ((h / x.1) • x.2) * fderiv ℝ φ x (1, 0)) =
      -∫ x in facePyramid h Ω,
        (-x.1⁻¹ * ⟪hf.weakGrad ((h / x.1) • x.2), (h / x.1) • x.2⟫) * φ x := by
  let ψ := φ ∘ facePyramidMap h
  obtain ⟨hψ, hψc, hψs⟩ := compact_test_comp_facePyramidMap hh φ hφ hφc hφs
  have hweak := hf.integral_cylinder_radial_cancellation ψ hψ hψc hψs
  let μ := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω)
  have hmem : ∀ᵐ p ∂μ, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ω := by
    change ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω),
      p ∈ Ioo (0 : ℝ) 1 ×ˢ Ω
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod hΩ)
  have hleft : (∫ x in facePyramid h Ω,
      f ((h / x.1) • x.2) * fderiv ℝ φ x (1, 0)) =
      ∫ p, f p.2 * (p.1 ^ d * fderiv ℝ ψ p (1, 0) -
        p.1 ^ (d - 1) * ∑ i : Fin d, p.2 i *
          fderiv ℝ ψ p (0, EuclideanSpace.single i 1)) ∂μ := by
    rw [integral_face_chart hh hΩ]
    apply integral_congr_ae
    filter_upwards [hmem] with p hp
    have hy := congrArg Prod.snd (facePyramidInv_map hh.ne' p hp.1.1.ne')
    change (h * p.1 ^ d) *
      (f ((facePyramidInv h (facePyramidMap h p)).2) *
        fderiv ℝ φ (facePyramidMap h p) (1, 0)) = _
    rw [hy, mul_left_comm, face_chart_normal_weight hd h hφ]
  have hright : (∫ x in facePyramid h Ω,
      (-x.1⁻¹ * ⟪hf.weakGrad ((h / x.1) • x.2), (h / x.1) • x.2⟫) * φ x) =
      -(∫ p, p.1 ^ (d - 1) * (∑ i : Fin d, p.2 i * hf.weakGrad p.2 i) * ψ p ∂μ) := by
    rw [integral_face_chart hh hΩ, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hmem] with p hp
    have hy := congrArg Prod.snd (facePyramidInv_map hh.ne' p hp.1.1.ne')
    change (h * p.1 ^ d) * (-(h * p.1)⁻¹ *
      ⟪hf.weakGrad ((facePyramidInv h (facePyramidMap h p)).2),
        (facePyramidInv h (facePyramidMap h p)).2⟫ * φ (facePyramidMap h p)) = _
    rw [hy, face_inner_eq_sum]
    have hpow : p.1 ^ d = p.1 ^ (d - 1) * p.1 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpow]
    change _ = -(p.1 ^ (d - 1) * (∑ i : Fin d, p.2 i * hf.weakGrad p.2 i) *
      φ (facePyramidMap h p))
    field_simp [hh.ne', hp.1.1.ne']
  rw [hleft, hright, neg_neg]
  exact hweak

end DeGiorgi
end

noncomputable section

open Set MeasureTheory Filter
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal RealInnerProductSpace

namespace DeGiorgi

/-- Actual weak differentiation of the radial extension, before any global
L² conclusion. The field is the derivative-adjoint pullback of the same face
gradient, with its normal correction retained. -/
theorem MemW1pWitness.hasWeakGrad_faceProjection {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemW1pWitness 2 f s)
    {h : ℝ} (hh : 0 < h) :
    HasWeakGrad (EuclideanSpace.faceGradientPullback h hf.weakGrad)
      (fun x => f (EuclideanSpace.faceProjection h x))
      ((EuclideanSpace.finSuccEquivProd n) ⁻¹' facePyramid h s) := by
  let e := EuclideanSpace.finSuccEquivProd n
  have hS : MeasurableSet (e ⁻¹' facePyramid h s) :=
    (measurableSet_facePyramid hh hs).preimage e.continuous.measurable
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · have hpartial := hasWeakPartialDeriv_comp_continuousLinearEquiv e
      (EuclideanSpace.measurePreserving_finSuccEquivProd n) 0
      (u := fun p => f ((h / p.1) • p.2))
      (v := fun p => -p.1⁻¹ * ⟪hf.weakGrad ((h / p.1) • p.2), (h / p.1) • p.2⟫)
      (Ω := facePyramid h s) (fun φ hφ hφc hφs => by
        rw [EuclideanSpace.finSuccEquivProd_single_zero]
        exact hf.integral_facePyramid_normal hn hs hh φ hφ hφc hφs)
    have hpartial' : HasWeakPartialDeriv 0
        (fun x => -(x 0)⁻¹ * ⟪hf.weakGrad (EuclideanSpace.faceProjection h x),
          EuclideanSpace.faceProjection h x⟫)
        (fun x => f (EuclideanSpace.faceProjection h x))
        (e ⁻¹' facePyramid h s) := hpartial
    apply hpartial'.congr_ae EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hS] with x hx
    symm
    exact EuclideanSpace.faceGradientPullback_zero h hf.weakGrad x hx.1.ne'
  · have hpartial := hasWeakPartialDeriv_comp_continuousLinearEquiv e
      (EuclideanSpace.measurePreserving_finSuccEquivProd n) i.succ
      (u := fun p => f ((h / p.1) • p.2))
      (v := fun p => (h / p.1) * hf.weakGrad ((h / p.1) • p.2) i)
      (Ω := facePyramid h s) (fun φ hφ hφc hφs => by
        rw [EuclideanSpace.finSuccEquivProd_single_succ]
        exact hf.integral_facePyramid_spatial hs hh i φ hφ hφc hφs)
    have hpartial' : HasWeakPartialDeriv i.succ
        (fun x => (h / x 0) * hf.weakGrad (EuclideanSpace.faceProjection h x) i)
        (fun x => f (EuclideanSpace.faceProjection h x))
        (e ⁻¹' facePyramid h s) := hpartial
    apply hpartial'.congr_ae EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hS] with x hx
    symm
    exact EuclideanSpace.faceGradientPullback_succ h hf.weakGrad x hx.1.ne' i

/-- Construct the actual scalar H¹ radial extension on a bounded face pyramid.
The dimension condition is precisely the finite-energy range n+1≥3. -/
def MemW1pWitness.facePyramid {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemW1pWitness 2 f s)
    {h : ℝ} (hh : 0 < h) (hn : 2 ≤ n)
    (hsh : ∀ y ∈ s, ∀ i, |y i| ≤ h) :
    MemW1pWitness 2 (fun x => f (EuclideanSpace.faceProjection h x))
      ((EuclideanSpace.finSuccEquivProd n) ⁻¹' MeasureTheory.facePyramid h s) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    WithLp.toLp 2 '' Metric.closedBall (0 : Fin n → ℝ) h
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _)
  have hsK : s ⊆ K := by
    intro y hy
    refine ⟨y.ofLp, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hh.le).mpr (fun i => hsh y hy i)
  let : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hsK).trans_lt hK.measure_lt_top).ne
  let e := EuclideanSpace.finSuccEquivProd n
  have he : MeasurePreserving e
      (volume.restrict (e ⁻¹' MeasureTheory.facePyramid h s))
      ((volume.prod volume).restrict (MeasureTheory.facePyramid h s)) := by
    simpa only [Measure.volume_eq_prod] using
      (EuclideanSpace.measurePreserving_finSuccEquivProd n).restrict_preimage_emb
        e.toHomeomorph.measurableEmbedding (MeasureTheory.facePyramid h s)
  have hvalue := (hf.memLp.facePyramid_value_and_integral_sq_norm volume hh hs).1
  have hv := hvalue.comp_measurePreserving he
  have hg : MemLp (EuclideanSpace.faceGradientPullback h hf.weakGrad) 2
      (volume.restrict (e ⁻¹' MeasureTheory.facePyramid h s)) := by
    have h := (EuclideanSpace.memLp_faceGradientPullback hh hn hs hsh
      hf.weakGrad_memLp).comp_measurePreserving he
    simpa only [Function.comp_def, e, ContinuousLinearEquiv.symm_apply_apply] using h
  exact
    { memLp := hv
      weakGrad := EuclideanSpace.faceGradientPullback h hf.weakGrad
      weakGrad_component_memLp := fun i => hg.eval_piLp i
      isWeakGrad := hf.hasWeakGrad_faceProjection (by omega) hs hh }

/-- The chosen weak gradient is the same actual projected field at every point. -/
theorem MemW1pWitness.facePyramid_weakGrad {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemW1pWitness 2 f s)
    {h : ℝ} (hh : 0 < h) (hn : 2 ≤ n)
    (hsh : ∀ y ∈ s, ∀ i, |y i| ≤ h)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (hf.facePyramid hs hh hn hsh).weakGrad x =
      EuclideanSpace.faceGradientPullback h hf.weakGrad x := rfl

/-- Exact energy and the cubical factor for that same constructed H¹ witness.
The equality retains the radial correction; the estimate is its Cauchy--Schwarz
consequence on the bounded face. -/
theorem MemW1pWitness.integral_sq_weakGrad_facePyramid {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemW1pWitness 2 f s)
    {h : ℝ} (hh : 0 < h) (hn : 2 ≤ n)
    (hsh : ∀ y ∈ s, ∀ i, |y i| ≤ h) :
    (∫ x in (EuclideanSpace.finSuccEquivProd n) ⁻¹' MeasureTheory.facePyramid h s,
      ‖(hf.facePyramid hs hh hn hsh).weakGrad x‖ ^ 2) =
        (h / ((n - 1 : ℕ) : ℝ)) * ∫ y in s,
          (‖hf.weakGrad y‖ ^ 2 + h⁻¹ ^ 2 * ⟪hf.weakGrad y, y⟫ ^ 2) ∧
    (∫ x in (EuclideanSpace.finSuccEquivProd n) ⁻¹' MeasureTheory.facePyramid h s,
      ‖(hf.facePyramid hs hh hn hsh).weakGrad x‖ ^ 2) ≤
        (((n : ℝ) + 1) * h / ((n - 1 : ℕ) : ℝ)) * ∫ y in s, ‖hf.weakGrad y‖ ^ 2 := by
  let e := EuclideanSpace.finSuccEquivProd n
  have he : MeasurePreserving e
      (volume.restrict (e ⁻¹' MeasureTheory.facePyramid h s))
      ((volume.prod volume).restrict (MeasureTheory.facePyramid h s)) := by
    simpa only [Measure.volume_eq_prod] using
      (EuclideanSpace.measurePreserving_finSuccEquivProd n).restrict_preimage_emb
        e.toHomeomorph.measurableEmbedding (MeasureTheory.facePyramid h s)
  have hchange := he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun p => ‖EuclideanSpace.faceGradientPullback h hf.weakGrad (e.symm p)‖ ^ 2)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hchange
  have henergy := EuclideanSpace.integrableOn_and_integral_faceGradientPullback
    hh hn hs hsh hf.weakGrad_memLp
  change (∫ x in e ⁻¹' MeasureTheory.facePyramid h s,
      ‖EuclideanSpace.faceGradientPullback h hf.weakGrad x‖ ^ 2) = _ ∧
    (∫ x in e ⁻¹' MeasureTheory.facePyramid h s,
      ‖EuclideanSpace.faceGradientPullback h hf.weakGrad x‖ ^ 2) ≤ _
  rw [hchange]
  exact ⟨henergy.2.1, henergy.2.2⟩

/-- The exact value integral of the degree-zero extension, in its actual
Euclidean domain. This identity needs no finite-energy dimension restriction:
the original scalar H¹ witness already supplies integrability of its square. -/
theorem MemW1pWitness.integral_sq_faceProjection {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemW1pWitness 2 f s)
    {h : ℝ} (hh : 0 < h) :
    (∫ x in (EuclideanSpace.finSuccEquivProd n) ⁻¹' MeasureTheory.facePyramid h s,
      ‖f (EuclideanSpace.faceProjection h x)‖ ^ 2) =
        (h / ((n + 1 : ℕ) : ℝ)) * ∫ y in s, ‖f y‖ ^ 2 := by
  let e := EuclideanSpace.finSuccEquivProd n
  have he : MeasurePreserving e
      (volume.restrict (e ⁻¹' MeasureTheory.facePyramid h s))
      ((volume.prod volume).restrict (MeasureTheory.facePyramid h s)) := by
    simpa only [Measure.volume_eq_prod] using
      (EuclideanSpace.measurePreserving_finSuccEquivProd n).restrict_preimage_emb
        e.toHomeomorph.measurableEmbedding (MeasureTheory.facePyramid h s)
  have hchange := he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun p => ‖f ((h / p.1) • p.2)‖ ^ 2)
  have hvalue := (integrableOn_and_integral_facePyramid_radial_value volume hh hs
    (Nat.zero_le (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))
    hf.memLp.norm.integrable_sq).2
  simp only [pow_zero, inv_one, Nat.sub_zero, smul_eq_mul, one_mul,
    finrank_euclideanSpace_fin] at hvalue
  exact hchange.trans hvalue

end DeGiorgi
end
