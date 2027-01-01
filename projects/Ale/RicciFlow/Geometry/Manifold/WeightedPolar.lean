/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.WeightedPolarCovariant
import DifferentialGeometry.Bundle.TangentSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # Covariant matrix polar estimates for actual manifold differentials

Only the scalar and matrix fields are expressed in the actual own chart.
Testing tangent vectors are carried by the canonical tangent-model map;
no metric or norm on the tangent space is replaced. The sharp finite-direction
estimate therefore applies to arbitrary actual tangent directions.
-/

noncomputable section
open Bundle Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
namespace Matrix
variable {n ι E : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem differentiableAt_chart
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  have h := hf.differentiableWithinAt_writtenInExtChartAt
  rw [I.range_eq_univ, differentiableWithinAt_univ] at h
  simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp] using h

private theorem mvfderiv_chart
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (X : TangentSpace I x) :
    mvfderiv I f x X = fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)
      (tangentSpaceModelContinuousLinearEquiv (I := I) x X) := by
  rw [mvfderiv_apply_eq_fderivWithin_writtenInExtChartAt hf,
    I.range_eq_univ, fderivWithin_univ]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp]

/-- The full sharp covariant polar estimate on a boundaryless manifold.
The actual vector-valued manifold derivatives and arbitrary tangent directions
are retained. The common skew coefficient is unrestricted in each direction. -/
theorem sqrt_sum_sq_mvfderiv_weightedPolarCenter_add_skew_mul_le
    {w : ι → M → ℝ} {B : ι → M → Matrix n n ℝ} {x : M}
    (hw : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (w i) x)
    (hB : ∀ i, MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) (B i) x)
    (hw0 : ∀ i, 0 ≤ w i x) (hs : ∀ᶠ y in 𝓝 x, ∑ i, w i y = 1)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i x - R) ≤ δ)
    {α : Type*} [Fintype α] (K : α → Matrix n n ℝ) (hK : ∀ j, (K j)ᵀ = -K j)
    (v : α → TangentSpace I x) :
    Real.sqrt (∑ j, (frobeniusNorm (mvfderiv I
      (fun y => weightedPolarCenter (fun i => w i y) (fun i => B i y)) x (v j) +
      K j * weightedPolarCenter (fun i => w i x) (fun i => B i x)))^2) ≤
      (1 - δ)⁻¹ * ((∑ i, w i x * Real.sqrt
        (∑ j, (frobeniusNorm (mvfderiv I (B i) x (v j) + K j * B i x))^2)) +
        δ * ∑ i, Real.sqrt (∑ j, (mvfderiv I (w i) x (v j))^2)) := by
  let S : M → Matrix n n ℝ := fun y => weightedMean (fun i => w i y) (fun i => B i y)
  have hS : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) S x := by
    have hh := MDifferentiableAt.sum (t := Finset.univ)
      (fun i _ => (hw i).smul (hB i))
    convert hh using 1
    ext y
    simp [S, weightedMean]
  have hunit : IsUnit (S x) :=
    isUnit_weightedMean_of_cluster _ _ hw0 hs.self_of_nhds hR hδ hnear
  have hP : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ)
      (fun y => weightedPolarCenter (fun i => w i y) (fun i => B i y)) x :=
    ((contDiffAt_polarFactor hunit).differentiableAt (by simp)).comp_mdifferentiableAt hS
  let z := extChartAt I x x
  let q := (extChartAt I x).symm
  have hqs : ∀ᶠ y in 𝓝 z, ∑ i, w i (q y) = 1 := by
    have hc : Tendsto q (𝓝 z) (𝓝 x) := by
      have hh := (continuousAt_extChartAt_symm (I := I) x).tendsto
      simpa only [extChartAt_to_inv] using hh
    exact hc.eventually hs
  have hh := sqrt_sum_sq_fderiv_weightedPolarCenter_add_skew_mul_le
    (fun i => differentiableAt_chart (hw i)) (fun i => differentiableAt_chart (hB i))
    (by simpa only [Function.comp_apply, extChartAt_to_inv] using hw0) hqs hR hδ
    (by simpa only [Function.comp_apply, extChartAt_to_inv] using hnear) K hK
    (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))
  simp_rw [mvfderiv_chart hP, mvfderiv_chart (hB _), mvfderiv_chart (hw _)]
  simpa only [Function.comp_def, extChartAt_to_inv] using hh

end Matrix
