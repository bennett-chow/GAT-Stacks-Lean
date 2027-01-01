/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.BallH10Coercivity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Scalar
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Actual harmonic replacement in the affine compact-test H1 class. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every actual scalar H1 boundary datum has a unique harmonic variational
replacement on a ball with an exterior anchor and local Ricci control. Boundary
values are encoded by membership of the difference in the standard H1_0 closure. -/
theorem exists_unique_ball_harmonic_replacement
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (u₀ : TensorH1Compl g 0 0) :
    ∃! u : TensorH1Compl g 0 0,
      u - u₀ ∈ scalarH10 g (riemannianBallOf g o R) ∧
      ∀ v ∈ scalarH10 g (riemannianBallOf g o R),
        ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0 := by
  let P := scalarH10 g (riemannianBallOf g o R)
  let D : P →L[ℝ] TensorL2 0 1 g :=
    (tensorCovGradL2Compl g 0 0).comp P.subtypeL
  let B : P →L[ℝ] P →L[ℝ] ℝ := (innerSL ℝ).bilinearComp D D
  obtain ⟨C, hC, hb⟩ := exists_ball_scalarH10_coercivity g hg hn o y hR hq hy hRic
  have hc : IsCoercive B := by
    refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
    intro u
    change C⁻¹ * ‖u‖ * ‖u‖ ≤ ⟪D u, D u⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    calc
      _ = C⁻¹ * ‖u‖ ^ 2 := by ring
      _ ≤ C⁻¹ * (C * ‖D u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hb u u.property) (inv_nonneg.mpr hC.le)
      _ = ‖D u‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  let L : P →L[ℝ] ℝ := -(innerSL ℝ (tensorCovGradL2Compl g 0 0 u₀)).comp D
  let f : P := (InnerProductSpace.toDual ℝ P).symm L
  let e := hc.continuousLinearEquivOfBilin
  let z : P := e.symm f
  have hz (v : P) : B z v = L v := by
    rw [← hc.continuousLinearEquivOfBilin_apply]
    change ⟪e (e.symm f), v⟫_ℝ = L v
    rw [e.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨u₀ + z, ⟨?_, ?_⟩, ?_⟩
  · simpa only [add_sub_cancel_left] using z.property
  · intro v hv
    have hh := hz ⟨v, hv⟩
    change ⟪tensorCovGradL2Compl g 0 0 z, tensorCovGradL2Compl g 0 0 v⟫_ℝ =
      -⟪tensorCovGradL2Compl g 0 0 u₀, tensorCovGradL2Compl g 0 0 v⟫_ℝ at hh
    rw [map_add, inner_add_left, hh, add_neg_cancel]
  · intro u hu
    let w : P := ⟨u - u₀, hu.1⟩
    have hw (v : P) : B w v = L v := by
      change ⟪tensorCovGradL2Compl g 0 0 (u - u₀),
        tensorCovGradL2Compl g 0 0 v⟫_ℝ =
        -⟪tensorCovGradL2Compl g 0 0 u₀, tensorCovGradL2Compl g 0 0 v⟫_ℝ
      rw [map_sub, inner_sub_left, hu.2 v v.property, zero_sub]
    have he : f = e w := hc.unique_continuousLinearEquivOfBilin (fun v => by
      change ⟪(InnerProductSpace.toDual ℝ P).symm L, v⟫_ℝ = B w v
      rw [InnerProductSpace.toDual_symm_apply]
      exact (hw v).symm)
    have hwz : w = z := by
      apply e.injective
      change e w = e (e.symm f)
      rw [e.apply_symm_apply]
      exact he.symm
    have hdiff : u - u₀ = (z : TensorH1Compl g 0 0) := congrArg Subtype.val hwz
    rw [← hdiff]
    abel
end DifferentialGeometry
