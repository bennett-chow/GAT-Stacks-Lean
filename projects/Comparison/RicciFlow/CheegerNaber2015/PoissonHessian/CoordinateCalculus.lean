/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.ChartHessian

/-! # Linearity, continuity and first-jet bounds for the coordinate Hessian estimates -/

noncomputable section
open Set Metric Manifold Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator HarmonicRadius
variable {n : ℕ}
local notation "Xn" => Coordinates n
local notation "Ib" => ModelIndex n

theorem continuousOn_secondEntry {U : Set Xn} (hU : IsOpen U) {f : Xn → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i j : Ib) : ContinuousOn (secondEntry f i j) U := by
  have h₂ := (hf.fderiv_of_isOpen (m := 2) hU (by simp)).fderiv_of_isOpen (m := 1) hU (by norm_num)
  exact (h₂.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const

theorem secondEntry_sub_on {U : Set Xn} (hU : IsOpen U) {f b : Xn → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hb : ContDiffOn ℝ ∞ b U) {z : Xn} (hz : z ∈ U) (i j : Ib) :
    secondEntry (fun y => f y-b y) i j z = secondEntry f i j z - secondEntry b i j z := by
  have he : fderiv ℝ (fun y => f y - b y) =ᶠ[𝓝 z] fun y => fderiv ℝ f y - fderiv ℝ b y := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact (fderiv_fun_sub ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      ((hb.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)))
  have hdf := ((hf.fderiv_of_isOpen (m := 1) hU (by simp)).contDiffAt (hU.mem_nhds hz))
    |>.differentiableAt one_ne_zero
  have hdb := ((hb.fderiv_of_isOpen (m := 1) hU (by simp)).contDiffAt (hU.mem_nhds hz))
    |>.differentiableAt one_ne_zero
  rw [secondEntry,he.fderiv_eq,fderiv_fun_sub hdf hdb]
  rfl

theorem abs_bilinear_entry_le (A : Xn →L[ℝ] Xn →L[ℝ] ℝ) (i j : Ib) :
    |A (modelBasis n i) (modelBasis n j)| ≤ ‖A‖ * modelBasisBound n ^ 2 := by
  have h₁ := A.le_opNorm (modelBasis n i)
  have h₂ := (A (modelBasis n i)).le_opNorm (modelBasis n j)
  exact h₂.trans ((mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_left (modelBasis_norm_bounds i).1
    (norm_nonneg _))) (modelBasis_norm_bounds j).1 (norm_nonneg _) (mul_nonneg (norm_nonneg _)
    (modelBasisBound_pos n).le)).trans_eq (by ring))

theorem abs_secondEntry_difference_le (f : Xn → ℝ) (i j : Ib) (x z : Xn) :
    |secondEntry f i j x - secondEntry f i j z| ≤
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) z‖ * modelBasisBound n ^ 2 :=
  abs_bilinear_entry_le (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) z) i j

def coordinateSlope (n : ℕ) (L G : ℝ) :=
  n * (G * (L * modelBasisBound n)) * modelBasisBound n

theorem coordinateSlope_nonneg (n : ℕ) {L G : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G) :
    0 ≤ coordinateSlope n L G := by
  unfold coordinateSlope
  have := (modelBasisBound_pos n).le
  positivity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}
    {m L r : ℝ} {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M}

theorem norm_fderiv_comp_le (h : IsEllipticChart g m L o r φ) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' ball 0 r)) (z : coordinateBall n r) {G : ℝ}
    (hb : Real.sqrt (normGradSqFun g f (φ z)) ≤ G) :
    ‖fderiv ℝ (f ∘ φ) (z : Xn)‖ ≤ coordinateSlope n L G := by
  let C := G * (L * modelBasisBound n)
  have hC : 0 ≤ C := mul_nonneg ((Real.sqrt_nonneg _).trans hb)
    (mul_nonneg h.ellipticity.upper_nonneg (modelBasisBound_pos n).le)
  have H := covector_norm_le_of_basis (p := fderiv ℝ (f ∘ φ) (z : Xn))
    (fun _ => C.toNNReal) (fun i => (h.partial_scalar_comp_bound hf z hb i).trans
      (Real.le_coe_toNNReal _))
  apply H.trans_eq
  simp only [Real.coe_toNNReal _ hC,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    finrank_euclideanSpace_fin,nsmul_eq_mul,coordinateSlope,C]
  ring

end DifferentialGeometry.PoissonHessian
