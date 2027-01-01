/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.DirichletSpace

/-! Actual Dirichlet variational solutions and quantitative energy bounds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The zero-boundary completion admits a unique solution of the actual
variational equation for every scalar L2 forcing and a proved test Poincare bound. -/
theorem exists_unique_dirichlet_variational
    (g : SmoothRiemannianMetric I M) (Ω : Set M) {CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ S : SmoothCcTensorH1 g 0 0, S ∈ smoothScalarTestsOn g Ω →
      ‖S.toCcTensor‖ ^ 2 ≤ CP * ‖covGrad g 0 0 S.toCcTensor‖ ^ 2)
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ∃! u : scalarH10 g Ω, ∀ v : scalarH10 g Ω,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ =
        ⟪F, tensorH1ScalarLpNoncompact g v⟫_ℝ := by
  let P := scalarH10 g Ω
  let D : P →L[ℝ] TensorL2 0 1 g :=
    (tensorCovGradL2Compl g 0 0).comp P.subtypeL
  let B : P →L[ℝ] P →L[ℝ] ℝ := (innerSL ℝ).bilinearComp D D
  let C := CP + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hb := scalarH10_coercivity_of_test_bound g Ω hP
  have hc : IsCoercive B := by
    refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
    intro u
    change C⁻¹ * ‖u‖ * ‖u‖ ≤ ⟪D u, D u⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    calc
      _ = C⁻¹ * ‖u‖ ^ 2 := by ring
      _ ≤ C⁻¹ * (C * ‖D u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hb u) (inv_nonneg.mpr hC.le)
      _ = ‖D u‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  let L : P →L[ℝ] ℝ := (tensorH1ScalarForcingNoncompact g F).comp P.subtypeL
  let f : P := (InnerProductSpace.toDual ℝ P).symm L
  let e := hc.continuousLinearEquivOfBilin
  refine ⟨e.symm f, ?_, ?_⟩
  · intro v
    change B (e.symm f) v = L v
    rw [← hc.continuousLinearEquivOfBilin_apply]
    change ⟪e (e.symm f), v⟫_ℝ = L v
    rw [e.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply
  · intro u hu
    have he : f = e u := hc.unique_continuousLinearEquivOfBilin (fun v => by
      change ⟪(InnerProductSpace.toDual ℝ P).symm L, v⟫_ℝ = B u v
      rw [InnerProductSpace.toDual_symm_apply]
      exact (hu v).symm)
    apply e.injective
    rw [e.apply_symm_apply]
    exact he.symm

/-- The gradient and scalar L2 energies retain the exact Poincare scaling:
CP for gradient energy and CP² for scalar energy. -/
theorem dirichlet_variational_energy_bounds
    (g : SmoothRiemannianMetric I M) (Ω : Set M) {CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ S : SmoothCcTensorH1 g 0 0, S ∈ smoothScalarTestsOn g Ω →
      ‖S.toCcTensor‖ ^ 2 ≤ CP * ‖covGrad g 0 0 S.toCcTensor‖ ^ 2)
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) (u : scalarH10 g Ω)
    (hu : ∀ v : scalarH10 g Ω,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ =
        ⟪F, tensorH1ScalarLpNoncompact g v⟫_ℝ) :
    ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 ≤ CP * ‖F‖ ^ 2 ∧
      ‖tensorH1ScalarLpNoncompact g u‖ ^ 2 ≤ CP ^ 2 * ‖F‖ ^ 2 := by
  have hp := scalarH10_poincare_of_test_bound g Ω hP u
  have he := hu u
  rw [real_inner_self_eq_norm_sq] at he
  have hi : ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 ≤
      ‖F‖ * ‖tensorH1ScalarLpNoncompact g u‖ := by
    rw [he]
    exact real_inner_le_norm _ _
  have hg : ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 ≤ CP * ‖F‖ ^ 2 := by
    have hs := mul_self_le_mul_self (sq_nonneg ‖tensorCovGradL2Compl g 0 0 u‖) hi
    have hm := mul_le_mul_of_nonneg_left hp (sq_nonneg ‖F‖)
    have hm' : ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 *
        ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 ≤
        (CP * ‖F‖ ^ 2) * ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 := by
      nlinarith only [hs, hm]
    rcases eq_or_lt_of_le (sq_nonneg ‖tensorCovGradL2Compl g 0 0 u‖) with hz | hz
    · rw [← hz]
      positivity
    · exact (mul_le_mul_iff_left₀ hz).mp (by simpa only [mul_comm] using hm')
  refine ⟨hg, hp.trans ?_⟩
  have hb := mul_le_mul_of_nonneg_left hg hCP
  nlinarith only [hb]

end RicciFlow.Analysis.Elliptic
