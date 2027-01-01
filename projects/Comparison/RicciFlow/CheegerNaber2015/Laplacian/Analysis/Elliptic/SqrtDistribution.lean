/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormDistribution

/-! Passing uniform lower bounds for positive square-root regularizations to distributions. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform pointwise lower bounds on positive square-root regularizations pass
to the actual distributional Laplacian, retaining every zero of the energy. -/
theorem neg_sqrt_isLaplacianLEDistributionalOn_of_regularized
    (g : SmoothRiemannianMetric I M) {e b : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ x, 0 ≤ e x) (hb : Continuous b)
    {U : Set M} (hU : IsOpen U)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ x ∈ U,
      -b x ≤ laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + e y)) x) :
    IsLaplacianLEDistributionalOn g (fun x => -Real.sqrt (e x)) b U := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let ε := fun i : ℕ => ((i : ℝ) + 1)⁻¹
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hε1 (i : ℕ) : ε i ≤ 1 := by
    dsimp only [ε]
    exact inv_le_one_of_one_le₀ (by have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  have hεzero : Tendsto ε atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let q := fun i x => Real.sqrt (ε i + e x)
  have hq (i : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q i) :=
    contMDiff_sqrt_pos_add e he he0 (hε i)
  have hweak (i : ℕ) : IsLaplacianLEDistributionalOn g (fun x => -q i x) b U := by
    apply IsLaplacianLEDistributionalOn.of_smooth g hU (hq i).neg
      (hb.continuousOn.locallyIntegrableOn hU.measurableSet)
    intro x hx
    have hd := hbound (ε i) (hε i) x hx
    rw [Δ_g_neg (g := g) (hq i), ← laplacian_levi_eq g (hq i)]
    change -laplacian (LeviCivita g) g (q i) x ≤ b x
    change -b x ≤ laplacian (LeviCivita g) g (q i) x at hd
    linarith
  refine ⟨hU, he.continuous.sqrt.neg.continuousOn.locallyIntegrableOn hU.measurableSet,
    hb.continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
  intro φ hφc hφU hφ0
  have hleft := tendsto_integral_sqrt_add_mul (μ := μ) he.continuous
    (Δ_g_contMDiff g φ).continuous
    (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hφc)) hε1 hεzero
  have htest (i : ℕ) := (hweak i).test_le φ hφc hφU hφ0
  simp only [neg_mul, integral_neg] at htest ⊢
  exact le_of_tendsto hleft.neg (Eventually.of_forall htest)
end DifferentialGeometry
