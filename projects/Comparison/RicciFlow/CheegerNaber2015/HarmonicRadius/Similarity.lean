/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Chart
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Translation and dilation in harmonic coordinates

Precomposition by a positive Euclidean similarity preserves the harmonic
coordinate equation. Simultaneous homothety of the metric cancels the
scaling of coordinate vectors, and scales the metric derivative by exactly
the dilation factor in the source.
-/

noncomputable section
open Set Filter Manifold
open scoped ENNReal Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Operator Geometry.Connection
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]

private def affine (c : ℝ) (hc : 0 < c) (b : Coordinates n) :
    Coordinates n ≃ₜ Coordinates n :=
  (Homeomorph.smulOfNeZero c hc.ne').trans (Homeomorph.subRight b).symm

private theorem affine_apply (c : ℝ) (hc : 0 < c) (b z : Coordinates n) :
    affine c hc b z = c • z + b := rfl

private theorem affine_symm_apply (c : ℝ) (hc : 0 < c) (b z : Coordinates n) :
    (affine c hc b).symm z = c⁻¹ • (z - b) := rfl

/-- A harmonic chart precomposed with z ↦ c z + b. -/
def precomposeSimilarity (φ : OpenPartialHomeomorph (Coordinates n) M)
    (c : ℝ) (hc : 0 < c) (b : Coordinates n) :
    OpenPartialHomeomorph (Coordinates n) M :=
  (affine c hc b).toOpenPartialHomeomorph.trans φ

omit [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] in
@[simp] theorem precomposeSimilarity_apply (φ : OpenPartialHomeomorph (Coordinates n) M)
    (c : ℝ) (hc : 0 < c) (b z : Coordinates n) :
    precomposeSimilarity φ c hc b z = φ (c • z + b) := rfl

private theorem affine_smooth (c : ℝ) (hc : 0 < c) (b : Coordinates n) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (affine c hc b) := by
  change ContMDiff (𝓡 n) (𝓡 n) ∞ (fun z : Coordinates n => c • z + b)
  exact (contDiff_id.const_smul c |>.add contDiff_const).contMDiff

private theorem affine_symm_smooth (c : ℝ) (hc : 0 < c) (b : Coordinates n) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (affine c hc b).symm := by
  change ContMDiff (𝓡 n) (𝓡 n) ∞ (fun z : Coordinates n => c⁻¹ • (z - b))
  exact ((contDiff_id.sub contDiff_const).const_smul c⁻¹).contMDiff

private theorem affine_deriv (c : ℝ) (hc : 0 < c) (b z v : Coordinates n) :
    mfderiv (𝓡 n) (𝓡 n) (affine c hc b) z v = c • v := by
  have hd : fderiv ℝ (affine c hc b) z = c • ContinuousLinearMap.id ℝ (Coordinates n) :=
    (((hasFDerivAt_id z).const_smul c).add_const b).fderiv
  rw [mfderiv_eq_fderiv, hd]
  rfl

private theorem coefficient_affine {g : SmoothRiemannianMetric (𝓡 n) M}
    {φ : OpenPartialHomeomorph (Coordinates n) M} (c : ℝ) (hc : 0 < c)
    (b z : Coordinates n) (hφ : MDifferentiableAt (𝓡 n) (𝓡 n) φ (affine c hc b z))
    (i j : Fin n) :
    coefficient (scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g)
        (φ ∘ affine c hc b) i j z = coefficient g φ i j (affine c hc b z) := by
  unfold coefficient
  rw [mfderiv_comp z hφ ((affine_smooth c hc b).mdifferentiable (by simp) z)]
  rw [scaleMetric_inner]
  change c⁻¹ ^ 2 * g.inner _ (mfderiv (𝓡 n) (𝓡 n) φ _
      (mfderiv (𝓡 n) (𝓡 n) (affine c hc b) z (EuclideanSpace.single i 1)))
      (mfderiv (𝓡 n) (𝓡 n) φ _ (mfderiv (𝓡 n) (𝓡 n) (affine c hc b) z
        (EuclideanSpace.single j 1))) = _
  rw [affine_deriv, affine_deriv]
  let a := affine c hc b z
  let D := mfderiv (𝓡 n) (𝓡 n) φ a
  let e (i : Fin n) : TangentSpace (𝓡 n) a := EuclideanSpace.single i 1
  change c⁻¹ ^ 2 * g.inner (φ a) (D (c • e i)) (D (c • e j)) =
    g.inner (φ a) (D (e i)) (D (e j))
  simp only [map_smul, smul_eq_mul]
  field_simp
  rfl

theorem coefficient_precomposeSimilarity {g : SmoothRiemannianMetric (𝓡 n) M}
    {φ : OpenPartialHomeomorph (Coordinates n) M} (c : ℝ) (hc : 0 < c)
    (b z : Coordinates n) (hφ : MDifferentiableAt (𝓡 n) (𝓡 n) φ (c • z + b))
    (i j : Fin n) :
    coefficient (scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g)
      (precomposeSimilarity φ c hc b) i j z = coefficient g φ i j (c • z + b) :=
  coefficient_affine c hc b z hφ i j

private theorem affine_scalar_harmonic (g : SmoothRiemannianMetric (𝓡 n) M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {y : M} (hy : y ∈ U) (hΔ : laplacian (LeviCivita g) g f y = 0)
    (c : ℝ) (hc : 0 < c) (b : ℝ) :
    laplacian (LeviCivita (scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g))
      (scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g)
      (fun w => c⁻¹ * (f w - b)) y = 0 := by
  let v (w : M) := f w - b
  have hv : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ v U := hf.sub contMDiffOn_const
  have hva := hv.contMDiffAt (hU.mem_nhds hy)
  have hf' : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (c⁻¹ • v) y := contMDiffAt_const.mul hva
  have hn : ∀ᶠ w in 𝓝 y, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) v w := by
    filter_upwards [hU.mem_nhds hy] with w hw
    exact (hv.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)
  let a := c⁻¹ ^ 2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr hc)
  change laplacian (LeviCivita (scaleMetric a ha g)) (scaleMetric a ha g) (c⁻¹ • v) y = 0
  rw [show LeviCivita (scaleMetric a ha g) = LeviCivita g from lcConn_scaleMetric a ha g,
    laplacian_scaleMetric a ha (LeviCivita g) g
      ((gradientFun_contMDiffAt g hf').mdifferentiableAt (by simp)),
    laplacian_smul_at _ _ _ hn ((gradientFun_contMDiffAt g hva).mdifferentiableAt (by simp))]
  have he : laplacian (LeviCivita g) g v y = 0 := by
    exact (laplacian_sub_at_of_contMDiffAt (LeviCivita g) g
      (hf.contMDiffAt (hU.mem_nhds hy)) (contMDiffAt_const (c := b))).trans
        (by rw [hΔ, laplacian_const, sub_zero])
  rw [he, mul_zero, mul_zero]

private theorem metric_bound_affine {g : SmoothRiemannianMetric (𝓡 n) M} {r s : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {x : M} (h : IsChart g x r φ)
    (c : ℝ) (hc : 0 < c) (b : Coordinates n) (hs : 0 < s) (hsc : s * c ≤ r)
    (hmap : MapsTo (affine c hc b) (Metric.ball 0 s) (Metric.ball 0 r)) (i j k : Fin n) :
    let G := scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g
    let f := coefficient G (φ ∘ affine c hc b) i j
    uniformNormOn (Metric.ball 0 s) (fun z => f z - if i = j then 1 else 0) +
      ENNReal.ofReal s * uniformNormOn (Metric.ball 0 s)
        (fun z => fderiv ℝ f z (EuclideanSpace.single k 1)) ≤ ENNReal.ofReal (1 / 1000) := by
  let U := Metric.ball (0 : Coordinates n) s
  let V := Metric.ball (0 : Coordinates n) r
  let A := affine c hc b
  let f := coefficient g φ i j
  let G := scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g
  let f' := coefficient G (φ ∘ A) i j
  let axis : Coordinates n := EuclideanSpace.single k 1
  let d : ℝ := if i = j then 1 else 0
  have he (z : Coordinates n) (hz : z ∈ U) : f' z = f (A z) :=
    coefficient_affine c hc b z ((h.smooth.contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hmap hz))).mdifferentiableAt (by simp)) i j
  have hd (z : Coordinates n) (hz : z ∈ U) :
      fderiv ℝ f' z = c • fderiv ℝ f (A z) := by
    have hev : f' =ᶠ[𝓝 z] f ∘ A := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact he w hw
    rw [hev.fderiv_eq]
    change fderiv ℝ (fun w => f (c • w + b)) z = _
    exact (fderiv_comp_smul (f := fun w => f (w + b)) (x := z) c).trans
      (by rw [fderiv_comp_add_right]; rfl)
  have hb₀ : uniformNormOn U (fun z => f' z - d) ≤ uniformNormOn V (fun z => f z - d) := by
    apply iSup_le
    intro z
    change ENNReal.ofReal |f' z - d| ≤ _
    rw [he z z.property]
    exact le_iSup_of_le ⟨A z, hmap z.property⟩ le_rfl
  let D := uniformNormOn V (fun z => fderiv ℝ f z axis)
  have hb₁ : uniformNormOn U (fun z => fderiv ℝ f' z axis) ≤ ENNReal.ofReal c * D := by
    apply iSup_le
    intro z
    change ENNReal.ofReal |fderiv ℝ f' z axis| ≤ _
    rw [hd z z.property, smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
      ENNReal.ofReal_mul hc.le]
    exact mul_le_mul' le_rfl (le_iSup_of_le ⟨A z, hmap z.property⟩ le_rfl)
  change uniformNormOn U (fun z => f' z - d) +
    ENNReal.ofReal s * uniformNormOn U (fun z => fderiv ℝ f' z axis) ≤ _
  apply le_trans _ (h.metric_bound i j k)
  apply add_le_add hb₀
  calc
    _ ≤ ENNReal.ofReal s * (ENNReal.ofReal c * D) := mul_le_mul' le_rfl hb₁
    _ = ENNReal.ofReal (s * c) * D := by rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hsc) le_rfl

/-- Recentring and dilating a full harmonic chart, including the normalized
uniform first-derivative term and the transformed harmonic inverse. -/
theorem IsChart.similarity {g : SmoothRiemannianMetric (𝓡 n) M} {x : M} {r s : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M} (h : IsChart g x r φ)
    (c : ℝ) (hc : 0 < c) (b : Coordinates n) (hs : 0 < s) (hsc : s * c ≤ r)
    (hmap : ∀ z ∈ Metric.ball 0 s, c • z + b ∈ Metric.ball 0 r) :
    IsChart (scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g) (φ b) s
      (precomposeSimilarity φ c hc b) := by
  let A := affine c hc b
  let ψ := A.toOpenPartialHomeomorph.trans φ
  have hm : MapsTo A (Metric.ball 0 s) (Metric.ball 0 r) := fun z hz => hmap z hz
  have hi : ψ '' Metric.ball 0 s ⊆ φ '' Metric.ball 0 r := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨A z, hm hz, rfl⟩
  have hO := φ.isOpen_image_of_subset_source Metric.isOpen_ball h.source_subset
  change IsChart _ _ _ ψ
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨mem_univ _, h.source_subset (hm hz)⟩
  · change φ (c • (0 : Coordinates n) + b) = _
    rw [smul_zero, zero_add]
  · exact h.smooth.comp (affine_smooth c hc b).contMDiffOn hm
  · exact (affine_symm_smooth c hc b).comp_contMDiffOn (h.smooth_inverse.mono hi)
  · intro i y hy
    have hcoord := (EuclideanSpace.proj i : Coordinates n →L[ℝ] ℝ).contDiff.contMDiff
      |>.comp_contMDiffOn h.smooth_inverse
    exact affine_scalar_harmonic g hO hcoord (hi hy) (h.harmonic i y (hi hy)) c hc (b i)
  · exact metric_bound_affine h c hc b hs hsc hm

theorem IsChart.hasChart_similarity {g : SmoothRiemannianMetric (𝓡 n) M} {x : M} {r s : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M} (h : IsChart g x r φ)
    (c : ℝ) (hc : 0 < c) (b : Coordinates n) (hs : 0 < s) (hsc : s * c ≤ r)
    (hmap : ∀ z ∈ Metric.ball 0 s, c • z + b ∈ Metric.ball 0 r) :
    HasChart (scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g) (φ b) s :=
  ⟨_, h.similarity c hc b hs hsc hmap⟩

end DifferentialGeometry.HarmonicRadius
