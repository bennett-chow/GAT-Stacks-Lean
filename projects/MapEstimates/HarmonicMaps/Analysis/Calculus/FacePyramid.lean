/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support

/-!
# The radial face-pyramid chart

The actual polynomial chart, inverse, image and Jacobian are proved directly.
Compact tests pull back through its nonsingular domain; no global properness
or global invertibility across the zero slice is asserted.
-/

noncomputable section

open Set Module

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polynomial chart from radial parameter and face coordinates. -/
def facePyramidMap (h : ℝ) (p : ℝ × E) : ℝ × E :=
  (h * p.1, p.1 • p.2)

/-- The inverse face coordinates, used where the first coordinate is positive. -/
def facePyramidInv (h : ℝ) (x : ℝ × E) : ℝ × E :=
  (x.1 / h, (h / x.1) • x.2)

/-- The open radial pyramid over an arbitrary base set in the face at height `h`. -/
def facePyramid (h : ℝ) (s : Set E) : Set (ℝ × E) :=
  {x | 0 < x.1 ∧ x.1 < h ∧ (h / x.1) • x.2 ∈ s}

/-- The inverse formula on every nonzero radial slice. -/
theorem facePyramidInv_map {h : ℝ} (hh : h ≠ 0) (p : ℝ × E) (hp : p.1 ≠ 0) :
    facePyramidInv h (facePyramidMap h p) = p := by
  apply Prod.ext
  · change h * p.1 / h = p.1
    field_simp
  · change (h / (h * p.1)) • (p.1 • p.2) = p.2
    rw [smul_smul]
    have hc : h / (h * p.1) * p.1 = 1 := by field_simp
    rw [hc, one_smul]

/-- Reconstruct a point from its actual nonzero first coordinate. -/
theorem facePyramidMap_inv {h : ℝ} (hh : h ≠ 0) (x : ℝ × E) (hx : x.1 ≠ 0) :
    facePyramidMap h (facePyramidInv h x) = x := by
  apply Prod.ext
  · change h * (x.1 / h) = x.1
    field_simp
  · change (x.1 / h) • ((h / x.1) • x.2) = x.2
    rw [smul_smul]
    have hc : x.1 / h * (h / x.1) = 1 := by field_simp
    rw [hc, one_smul]

/-- Exact image of the positive radial cylinder. No regularity of the base is needed. -/
theorem facePyramidMap_image {h : ℝ} (hh : 0 < h) (s : Set E) :
    facePyramidMap h '' (Ioo (0 : ℝ) 1 ×ˢ s) = facePyramid h s := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨mul_pos hh hp.1.1, ?_, ?_⟩
    · change h * p.1 < h
      simpa only [mul_one] using mul_lt_mul_of_pos_left hp.1.2 hh
    · change (facePyramidInv h (facePyramidMap h p)).2 ∈ s
      rw [facePyramidInv_map hh.ne' p hp.1.1.ne']
      exact hp.2
  · intro hx
    refine ⟨facePyramidInv h x, ?_, facePyramidMap_inv hh.ne' x hx.1.ne'⟩
    refine ⟨⟨div_pos hx.1 hh, ?_⟩, hx.2.2⟩
    exact (div_lt_one hh).mpr hx.2.1

/-- The actual chart is injective on every positive radial cylinder. -/
theorem facePyramidMap_injOn {h : ℝ} (hh : h ≠ 0) (s : Set E) :
    InjOn (facePyramidMap h) (Ioo (0 : ℝ) 1 ×ˢ s) := by
  intro p hp q hq hpq
  have heq := congrArg (facePyramidInv h) hpq
  rwa [facePyramidInv_map hh p hp.1.1.ne', facePyramidInv_map hh q hq.1.1.ne'] at heq

private def facePyramidDerivative (h : ℝ) (p : ℝ × E) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (h • ContinuousLinearMap.fst ℝ ℝ E).prod
    (p.1 • ContinuousLinearMap.snd ℝ ℝ E +
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight p.2)

private theorem hasFDerivAt_facePyramidMap (h : ℝ) (p : ℝ × E) :
    HasFDerivAt (facePyramidMap h) (facePyramidDerivative h p) p := by
  exact ((h • ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt).prodMk
    ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.smul
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt)

/-- The polynomial pyramid map is differentiable on the whole product space. -/
theorem differentiable_facePyramidMap (h : ℝ) : Differentiable ℝ (facePyramidMap (E := E) h) :=
  fun p => (hasFDerivAt_facePyramidMap h p).differentiableAt

/-- The actual differential includes the radial motion of the face point. -/
theorem fderiv_facePyramidMap_apply (h : ℝ) (p v : ℝ × E) :
    fderiv ℝ (facePyramidMap h) p v = (h * v.1, p.1 • v.2 + v.1 • p.2) := by
  rw [(hasFDerivAt_facePyramidMap h p).fderiv]
  rfl

variable [FiniteDimensional ℝ E]

/-- The exact signed Jacobian, valid also on the slice `t = 0`. -/
theorem det_fderiv_facePyramidMap (h : ℝ) (p : ℝ × E) :
    (fderiv ℝ (facePyramidMap h) p).det = h * p.1 ^ finrank ℝ E := by
  classical
  rw [(hasFDerivAt_facePyramidMap h p).fderiv]
  let b₀ := Basis.singleton Unit ℝ
  let b := Module.finBasis ℝ E
  let C : Matrix (Fin (finrank ℝ E)) Unit ℝ := Matrix.of fun i _ => b.repr p.2 i
  have hm :
      LinearMap.toMatrix (b₀.prod b) (b₀.prod b)
        (facePyramidDerivative h p).toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b₀ b₀ (h • LinearMap.id)) 0 C
        (LinearMap.toMatrix b b (p.1 • LinearMap.id)) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, facePyramidDerivative, b₀, C, Matrix.fromBlocks,
        Basis.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  change LinearMap.det (facePyramidDerivative h p).toLinearMap = _
  rw [← LinearMap.det_toMatrix (b₀.prod b), hm, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]
  simp

end MeasureTheory

namespace MeasureTheory

/-- For an open cubical base, the abstract pyramid is the usual strict face cone. -/
theorem facePyramid_openCube {n : ℕ} {h : ℝ} (hh : 0 < h) :
    facePyramid h {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| < h} =
      {x : ℝ × EuclideanSpace ℝ (Fin n) |
        0 < x.1 ∧ x.1 < h ∧ ∀ i, |x.2 i| < x.1} := by
  ext x
  simp only [facePyramid, mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hxh, hx⟩
    refine ⟨hx0, hxh, fun i => ?_⟩
    have hi := hx i
    change |(h / x.1) * x.2 i| < h at hi
    rw [abs_mul, abs_of_pos (div_pos hh hx0)] at hi
    have heq : h = (h / x.1) * x.1 := by field_simp [hx0.ne']
    exact (mul_lt_mul_iff_right₀ (div_pos hh hx0)).mp (hi.trans_eq heq)
  · rintro ⟨hx0, hxh, hx⟩
    refine ⟨hx0, hxh, fun i => ?_⟩
    change |(h / x.1) * x.2 i| < h
    rw [abs_mul, abs_of_pos (div_pos hh hx0)]
    have heq : (h / x.1) * x.1 = h := by field_simp [hx0.ne']
    exact (mul_lt_mul_of_pos_left (hx i) (div_pos hh hx0)).trans_eq heq

end MeasureTheory
end

noncomputable section

open Set
open scoped ContDiff

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse face coordinates are continuous away from the vertex plane. -/
theorem continuousOn_facePyramidInv (h : ℝ) {s : Set (ℝ × E)}
    (hs : ∀ x ∈ s, x.1 ≠ 0) : ContinuousOn (facePyramidInv h) s := by
  exact (continuous_fst.div_const h).continuousOn.prodMk
    ((continuousOn_const.div continuous_fst.continuousOn hs).smul
      continuous_snd.continuousOn)

/-- Exact cylinder preimage, including exclusion of the singular radial slice. -/
theorem facePyramidMap_preimage {h : ℝ} (hh : 0 < h) (s : Set E) :
    facePyramidMap h ⁻¹' facePyramid h s = Ioo (0 : ℝ) 1 ×ˢ s := by
  ext p
  constructor
  · intro hp
    have ht : 0 < p.1 := (mul_pos_iff_of_pos_left hh).mp hp.1
    have ht1 : p.1 < 1 := by
      have hp1 : h * p.1 < h := hp.2.1
      exact (mul_lt_mul_iff_right₀ hh).mp (by simpa only [mul_one] using hp1)
    refine ⟨⟨ht, ht1⟩, ?_⟩
    have hy : (facePyramidInv h (facePyramidMap h p)).2 ∈ s := hp.2.2
    simpa only [facePyramidInv_map hh.ne' p ht.ne'] using hy
  · intro hp
    rw [← facePyramidMap_image hh s]
    exact mem_image_of_mem (facePyramidMap h) hp

/-- Compact positive-half-space sets have compact preimages under the chart,
because that preimage is the actual inverse image of the compact set. -/
theorem isCompact_preimage_facePyramidMap {h : ℝ} (hh : h ≠ 0)
    {K : Set (ℝ × E)} (hK : IsCompact K) (hK0 : ∀ x ∈ K, x.1 ≠ 0) :
    IsCompact (facePyramidMap h ⁻¹' K) := by
  have heq : facePyramidMap h ⁻¹' K = facePyramidInv h '' K := by
    ext p
    constructor
    · intro hp
      refine ⟨facePyramidMap h p, hp, ?_⟩
      apply facePyramidInv_map hh
      intro ht
      exact hK0 _ hp (by simp only [facePyramidMap, ht, mul_zero])
    · rintro ⟨x, hx, rfl⟩
      change facePyramidMap h (facePyramidInv h x) ∈ K
      rw [facePyramidMap_inv hh x (hK0 x hx)]
      exact hx
  rw [heq]
  exact hK.image_of_continuousOn (continuousOn_facePyramidInv h hK0)

/-- The genuine pyramid chart is smooth, including the collapsed vertex slice. -/
theorem contDiff_facePyramidMap (h : ℝ) : ContDiff ℝ ∞ (facePyramidMap (E := E) h) := by
  exact (contDiff_const.mul contDiff_fst).prodMk (contDiff_fst.smul contDiff_snd)

/-- Pull back one actual compact test in the pyramid. Both smoothness and
compact support are derived, and the support remains in the exact cylinder. -/
theorem compact_test_comp_facePyramidMap {h : ℝ} (hh : 0 < h) {s : Set E}
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ facePyramid h s) :
    ContDiff ℝ ∞ (φ ∘ facePyramidMap h) ∧
      HasCompactSupport (φ ∘ facePyramidMap h) ∧
      tsupport (φ ∘ facePyramidMap h) ⊆ Ioo (0 : ℝ) 1 ×ˢ s := by
  have hsupp := tsupport_comp_subset_preimage φ
    (contDiff_facePyramidMap h).continuous
  refine ⟨hφ.comp (contDiff_facePyramidMap h), ?_, ?_⟩
  · exact (isCompact_preimage_facePyramidMap hh.ne' hφc
      (fun x hx => (hφs hx).1.ne')).of_isClosed_subset
      (isClosed_tsupport _) hsupp
  · intro p hp
    have hmem : p ∈ facePyramidMap h ⁻¹' facePyramid h s := hφs (hsupp hp)
    rwa [facePyramidMap_preimage hh s] at hmem

end MeasureTheory
end
