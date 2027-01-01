/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.SliceMass
import RicciFlow.Analysis.Parabolic.LocalCylinder.CoefficientFirstBounds

/-! # Scalar bounds uniform over arbitrary families with common slice mass -/
set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff NNReal
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
private theorem differentiable_spatial_slice
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b R : ℝ} {x₀ : E}
      (f : ℝ → E → F) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ ball x₀ R))
      (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ ball x₀ R) :
      DifferentiableAt ℝ (f t) x :=
    ((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ProperSpace E] [Fintype ι]
  [MeasurableSpace E] [BorelSpace E]

/-- Common coefficient, ellipticity, density and mass bounds give a single scalar
bound for an arbitrary family on every smaller closed cylinder. The constant is
independent of the family index, which can include a later pole and a closed cap. -/
theorem exists_uniform_family_scalar_bound_of_slice_mass
    {β : Type*}
    (μ : Measure E) [μ.IsAddHaarMeasure] (hn : 0 < Module.finrank ℝ E)
    {a a₁ b R r ell C m₀ M₀ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (haa : a < a₁) (hab : a₁ < b) (hrR : r < R)
    (hell : 0 < ell) (hC : 0 ≤ C) (hm₀ : 0 < m₀) (hM₀ : 0 ≤ M₀)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ R ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : β → ℝ → E → Matrix ι ι ℝ)
    (drift : β → ℝ → E → E) (potential u ρ : β → ℝ → E → ℝ)
    (hu : ∀ n, ContDiffOn ℝ ∞ (Function.uncurry (u n)) (Icc a b ×ˢ U))
    (hcoeffsmooth : ∀ n,
      (∀ i j, ContDiffOn ℝ ∞ (fun z : ℝ × E => A n z.1 z.2 i j)
        (Icc a b ×ˢ ball x₀ R)) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (drift n)) (Icc a b ×ˢ ball x₀ R) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (potential n)) (Icc a b ×ˢ ball x₀ R))
    (hAsymm : ∀ n, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, (A n t x).IsHermitian)
    (helliptic : ∀ n, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A n t x i j * z i * z j)
    (hcoeff : ∀ n, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      (∀ i j, |A n t x i j| ≤ C) ∧ ‖drift n t x‖ ≤ C ∧
      (∀ i j, ‖fderiv ℝ (fun y => A n t y i j) x‖ ≤ C) ∧
      ‖fderiv ℝ (drift n t) x‖ ≤ C ∧ ‖fderiv ℝ (potential n t) x‖ ≤ C ∧
      |potential n t x| ≤ C)
    (heq : ∀ n, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      cylinderOperator a b e (A n) (drift n) (u n) t x = potential n t x * u n t x)
    (hu0 : ∀ n, ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ R, 0 ≤ u n t x)
    (hρ : ∀ n, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, m₀ ≤ ρ n t x)
    (hmass : ∀ n, ∀ t ∈ Icc a b,
      ∫⁻ x in ball x₀ R, ENNReal.ofReal (u n t x * ρ n t x) ∂μ ≤ ENNReal.ofReal M₀) :
    ∃ M : ℝ≥0, ∀ n, ∀ t ∈ Icc a₁ b, ∀ x ∈ closedBall x₀ r, |u n t x| ≤ M := by
  let δ := min (R - r) (Real.sqrt (a₁ - a))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hrR) (Real.sqrt_pos.mpr (sub_pos.mpr haa))
  let C₀ := sliceMassCoefficient μ (bernsteinGradientConstant (Fintype.card ι) ell C) m₀
  refine ⟨Real.toNNReal (C₀ * M₀ * δ⁻¹ ^ Module.finrank ℝ E), ?_⟩
  intro n
  have hun := hu n
  have hsn := hcoeffsmooth n
  have hsymn := hAsymm n
  have helln := helliptic n
  have hcn := hcoeff n
  have heqn := heq n
  have hu0n := hu0 n
  have hρn := hρ n
  have hmassn := hmass n
  have hbnd := coordinate_slice_mass_bound μ hn hR hR1 (haa.trans hab) hell hC hm₀ hM₀
    x₀ hU hball e (A n) (drift n) (potential n) (u n) (ρ n) hun
    (fun t ht x hx i j => differentiable_spatial_slice (fun t y => A n t y i j) (hsn.1 i j) t ht x
      hx)
    (differentiable_spatial_slice (drift n) hsn.2.1) (differentiable_spatial_slice (potential n)
      hsn.2.2) hsymn helln
    (fun t ht x hx => (hcn t ht x hx).1)
    (fun t ht x hx => (hcn t ht x hx).2.1)
    (fun t ht x hx => (hcn t ht x hx).2.2.1)
    (fun t ht x hx => (hcn t ht x hx).2.2.2.1)
    (fun t ht x hx => (hcn t ht x hx).2.2.2.2.1)
    (fun t ht x hx => (le_abs_self _).trans (hcn t ht x hx).2.2.2.2.2)
    heqn hu0n hρn hmassn
  intro t ht x hx
  have ht' : t ∈ Icc a b := ⟨haa.le.trans ht.1, ht.2⟩
  have hx' : x ∈ closedBall x₀ R := closedBall_subset_closedBall hrR.le hx
  have hd : δ ≤ parabolicDepth x₀ R a t x :=
    min_le_min (sub_le_sub_left (mem_closedBall.mp hx) R)
      (Real.sqrt_le_sqrt (sub_le_sub_right ht.1 a))
  rw [abs_of_nonneg (hu0n t ht' x hx')]
  exact (hbnd.2 δ hδ t ht' x hx' hd).trans (Real.le_coe_toNNReal _)

end RicciFlow.Analysis.Parabolic.LocalCylinder
