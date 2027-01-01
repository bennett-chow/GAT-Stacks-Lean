/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.GradientNormL1Density
import CheegerColdingNaber.Analysis.Elliptic.LaplacianDensityMass

/-! The scalar distributional Laplacian is an actual locally integrable function. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar harmonic-gradient Laplacian has a quantitative absolute
integral bound from the original gradient oscillation and a supplied cutoff. -/
theorem integral_abs_gradient_norm_laplacian_density_le_oscillation
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ))
    (η : C^∞⟮I, M; ℝ⟯) {A K : Set M} (hA : MeasurableSet A) (hK : IsCompact K)
    (hηK : tsupport (η : M → ℝ) ⊆ K)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (hηA : ∀ x ∈ A, 1 ≤ η x)
    {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) (c : ℝ) :
    let q := fun x => Real.sqrt (normGradSqFun g u x)
    let ρ := fun x => (normSq0S g x 2 (hessTensorAt g u x) +
      ricciTensor g x (gradFun g u x) (gradFun g u x) - normGradSqFun g q x) / q x
    (∫ x in A, |ρ x| ∂riemannianVolumeMeasure I M g) ≤
      D * (∫ x in K, |q x - c| ∂riemannianVolumeMeasure I M g) +
        2 * κ * ∫ x in K, q x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let q := fun x => Real.sqrt (normGradSqFun g u x)
  let ρ := fun x => (normSq0S g x 2 (hessTensorAt g u x) +
    ricciTensor g x (gradFun g u x) (gradFun g u x) - normGradSqFun g q x) / q x
  let B := fun x => ρ x + κ * q x
  have hq : Continuous q := (normGradSqFun_contMDiff g hu).continuous.sqrt
  have hB (x : M) : 0 ≤ B x := by
    by_cases hp : 0 < normGradSqFun g u x
    · have hk := laplacian_gradient_norm_ge_of_harmonic g hu isOpen_univ
        (fun y _ => hharm y) hRic (mem_univ x) hp
      rw [laplacian_gradient_norm_eq_of_harmonic g hu isOpen_univ
        (fun y _ => hharm y) (mem_univ x) hp] at hk
      have hn : 0 ≤ normSq0S g x 2 (hessTensorAt g u x) /
          ((Module.finrank ℝ E : ℝ) * q x) := by
        apply div_nonneg (normSq0S_nonneg g x 2 _)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      change 0 ≤ ρ x + κ * q x
      change ρ x ≥ _ at hk
      linarith only [hk, hn]
    · have hz : normGradSqFun g u x = 0 :=
        le_antisymm (not_lt.mp hp) (normGradSqFun_nonneg g u x)
      simp only [B, ρ, q, hz, Real.sqrt_zero, div_zero, mul_zero, add_zero, le_refl]
  have hd := laplacian_gradient_norm_eq_locallyIntegrable_density_of_harmonic g hu hharm hκ hRic
  have hh := integral_abs_density_le_oscillation_of_laplacian_cutoff g hq
    (continuous_const.mul hq) (fun x => mul_nonneg hκ (Real.sqrt_nonneg _)) hd.2 η hA hK
    (hd.1 K hK) (fun x _ => by
      change -(κ * q x) ≤ ρ x
      have hb := hB x
      dsimp only [B] at hb
      linarith only [hb])
    hηK hη0 hη1 hηA hΔ c
  simpa only [Pi.mul_apply, integral_const_mul, mul_assoc] using hh

end DifferentialGeometry
