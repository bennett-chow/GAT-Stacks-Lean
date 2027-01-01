/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartMetricOrders

/-! # The flat Schauder estimate in chart norms -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Operator norm and half Hölder bounds for the ordinary chart Hessian. -/
def nativeHessianBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (D : ℝ) (u : E → ℝ) : Prop :=
  let H := fderiv ℝ (fderiv ℝ u)
  (∀ x ∈ U, ‖H x‖ ≤ D) ∧
    ∀ x ∈ U, ∀ y ∈ U, ‖H x - H y‖ ≤ D * Real.sqrt ‖x - y‖

/-- The multiplicative constant depends only on the model. The
Laplacian uses the standard real orthonormal frame. -/
def nativeFlatSchauderContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E],
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (u : E → ℝ) (C : ℝ), ContDiff ℝ ∞ u →
      HasCompactSupport u → 0 ≤ C → (∀ x, |u x| ≤ C) →
      let b := stdOrthonormalBasis ℝ E
      let f := fun x => ∑ i, fderiv ℝ (fderiv ℝ u) x (b i) (b i)
      (∀ x, |f x| ≤ C) → (∀ x y, |f x - f y| ≤ C * Real.sqrt ‖x - y‖) →
      nativeHessianBound univ (A * C) u

open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean

section Gauge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem holder_half (f : E → ℝ) (c : ℝ≥0)
    (h : ∀ x y, |f x - f y| ≤ (c : ℝ) * Real.sqrt ‖x - y‖) :
    HolderWith c (1 / 2 : ℝ≥0) f := by
  intro x y
  rw [edist_nndist, edist_nndist,
    ← ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg (1 / 2)),
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp only [coe_nndist, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, dist_eq_norm, Real.norm_eq_abs, ← Real.sqrt_eq_rpow]
  exact h x y

private theorem gauge_hessian (u : E → ℝ) (c : ℝ≥0)
    (h : eContDiffHolderGaugeOn 2 (1 / 2 : ℝ≥0) univ u ≤ c) :
    nativeHessianBound univ c u := by
  constructor
  · intro x hx
    rw [← hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv,
      LinearIsometryEquiv.norm_map]
    exact spatialJet_norm_le h (le_refl 2) hx
  intro x hx y hy
  have h₁ := (topSpatialJet_holderWith_restrict h).dist_le ⟨x, hx⟩ ⟨y, hy⟩
  rw [← hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv,
    ← hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv, ← map_sub,
    LinearIsometryEquiv.norm_map]
  simpa only [Set.domRestrict_apply, Subtype.dist_eq, dist_eq_norm, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat, ← Real.sqrt_eq_rpow] using h₁

end Gauge

private def toBoundedMap {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    (f : X → F) (hf : Continuous f) (hc : HasCompactSupport f) :
    BoundedContinuousFunction X F :=
  ⟨⟨f, hf⟩, by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (hc.isCompact_range hf).isBounded
    exact ⟨C, fun x y => hC (mem_range_self x) (mem_range_self y)⟩⟩

section Constants
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

private theorem heat_size_mul (c : ℝ≥0) (a : ℝ) :
    Real.toNNReal (a * c) = c * Real.toNNReal a := by
  rw [mul_comm, Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe]

private theorem heat_jet (u : BoundedContinuousFunction E ℝ) (j : ℕ) :
    heatSupSpatialJetConst 1 u j =
      ‖u‖₊ * heatSupSpatialJetConst 1 (1 : BoundedContinuousFunction E ℝ) j := by
  have ho : ‖(1 : BoundedContinuousFunction E ℝ)‖ = 1 := norm_one
  match j with
  | 0 =>
    change ‖u‖₊ = ‖u‖₊ * ‖(1 : BoundedContinuousFunction E ℝ)‖₊
    rw [nnnorm_one, mul_one]
  | 1 =>
    let a := (heatScale 1)⁻¹ * heatC1 E
    change Real.toNNReal (a * ‖u‖) =
      ‖u‖₊ * Real.toNNReal (a * ‖(1 : BoundedContinuousFunction E ℝ)‖)
    rw [ho, mul_one]
    exact heat_size_mul ‖u‖₊ a
  | j + 2 =>
    let a := (1 : ℝ)⁻¹ * heatC2 E
    change Real.toNNReal (a * ‖u‖) =
      ‖u‖₊ * Real.toNNReal (a * ‖(1 : BoundedContinuousFunction E ℝ)‖)
    rw [ho, mul_one]
    exact heat_size_mul ‖u‖₊ a

private theorem heat_holder_size (a b d : ℝ) (c : ℝ≥0) :
    max (2 * Real.toNNReal (a * c)) (Real.toNNReal ((c : ℝ) * b * d)) =
      c * max (2 * Real.toNNReal (a * 1)) (Real.toNNReal (1 * b * d)) := by
  rw [mul_assoc (c : ℝ) b d, mul_comm (c : ℝ) (b * d),
    heat_size_mul c, heat_size_mul c, mul_one, one_mul, mul_max_of_nonneg _ _ (by positivity),
    mul_left_comm]

private theorem heat_second (u : BoundedContinuousFunction E ℝ) :
    heatD2SupHolderConst 1 u =
      ‖u‖₊ * heatD2SupHolderConst 1 (1 : BoundedContinuousFunction E ℝ) := by
  unfold heatD2SupHolderConst
  rw [norm_one, mul_assoc ‖u‖ ((1 : ℝ)⁻¹) ((heatScale 1)⁻¹),
    mul_assoc (1 : ℝ) ((1 : ℝ)⁻¹) ((heatScale 1)⁻¹)]
  exact heat_holder_size _ _ _ ‖u‖₊

private theorem heat_size (u : BoundedContinuousFunction E ℝ) :
    heatSupSchauderConst 1 u = ‖u‖₊ *
      heatSupSchauderConst 1 (1 : BoundedContinuousFunction E ℝ) := by
  unfold heatSupSchauderConst heatSupHessianHolderConst
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => heat_jet u j)
    (Finset.sum_congr rfl fun _ _ => heat_second u)

end Constants

section Application
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

private theorem homogeneous_constant (u : BoundedContinuousFunction E ℝ)
    (c : ℝ≥0) (hc : ‖u‖₊ ≤ c) :
    laplacianSchauderConst (1 / 2) c c u ≤
      laplacianSchauderConst (1 / 2) 1 1 (1 : BoundedContinuousFunction E ℝ) * c := by
  have h := heatDuhamelConstSchauderConst_nnreal_mul (V := E) (1 / 2) c 1 1 1
  rw [mul_one] at h
  unfold laplacianSchauderConst
  rw [heat_size u, h, mul_comm _ c, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl

end Application

/-- The source estimate is applied to the Hessian of the very
same function. Both contributions have homogeneous dependence
on C, so no division by the size of the data is needed. -/
theorem native_flat_schauder : nativeFlatSchauderContract := by
  intro E _ _ _ _
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let B := laplacianSchauderConst (1 / 2) 1 1 (1 : BoundedContinuousFunction E ℝ)
  refine ⟨max 1 (B : ℝ), le_max_left _ _, ?_⟩
  intro u C hu hk hc hu₀ b f hf hh
  let c : ℝ≥0 := ⟨C, hc⟩
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have hd₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ u)) := hd.fderiv_right (by simp)
  let w := toBoundedMap u hu.continuous hk
  let dw := toBoundedMap (fderiv ℝ u) hd.continuous (hk.fderiv ℝ)
  let d₂w := toBoundedMap (fderiv ℝ (fderiv ℝ u)) hd₂.continuous ((hk.fderiv ℝ).fderiv ℝ)
  have he : (coreLap d₂w : E → ℝ) = f := funext fun x => coreLap_apply d₂w x
  have h₀ : ‖w‖₊ ≤ c := by
    rw [← NNReal.coe_le_coe]
    exact (BoundedContinuousFunction.norm_le hc).mpr (fun x => hu₀ x)
  have h₁ : ‖coreLap d₂w‖ ≤ (c : ℝ) := by
    apply (BoundedContinuousFunction.norm_le hc).mpr
    intro x
    rw [he]
    exact hf x
  have h₂ : HolderWith c (1 / 2 : ℝ≥0) (coreLap d₂w) := by
    rw [he]
    exact holder_half f c hh
  have h₃ := laplacian_schauder_estimate (by norm_num : 0 < (1 / 2 : ℝ≥0))
    (by norm_num) w dw d₂w (fun x => (hu.differentiable (by simp) x).hasFDerivAt)
    (fun x => (hd.differentiable (by simp) x).hasFDerivAt) h₁ h₂
  have h₄ := h₃.trans (ENNReal.coe_le_coe.mpr (homogeneous_constant w c h₀))
  obtain ⟨h₅, h₆⟩ := gauge_hessian u (B * c) h₄
  have hD : ((B * c : ℝ≥0) : ℝ) ≤ max 1 (B : ℝ) * C :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hc
  exact ⟨fun x hx => (h₅ x hx).trans hD, fun x hx y hy =>
    (h₆ x hx y hy).trans (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _))⟩

end DifferentialGeometry.PDE.RicciFlow
end
