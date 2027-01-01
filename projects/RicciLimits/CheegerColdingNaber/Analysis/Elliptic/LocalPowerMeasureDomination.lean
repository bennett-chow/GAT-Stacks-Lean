/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalLaplacianRNDensity
import CheegerColdingNaber.Analysis.Elliptic.PowerWeightedHessian

/-! Local correction measures dominate the original weighted Hessian density. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian.VolumeComparison Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual local correction measure dominates the weighted Hessian on the
same open set, including the critical points with the canonical real-power value. -/
theorem withDensity_power_weighted_hessian_restrict_le_of_local_laplacian_identity
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U A : Set M} (hU : IsOpen U)
    (hA : IsOpen A) (hAU : A ⊆ U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hRic : ricciBoundedBelowOn g U (-κ)) {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ A →
      (∫ x, Real.sqrt (normGradSqFun g u x) ^ β * ΔG g φ x
        ∂riemannianVolumeMeasure I M g) +
        (∫ x, ((β * κ) * Real.sqrt (normGradSqFun g u x) ^ β) * φ x
          ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν) :
    ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal
      ((β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
        (Module.finrank ℝ E : ℝ)) * normSq0S g x 2 (hessTensorAt g u x) *
          Real.sqrt (normGradSqFun g u x) ^ (β - 2)))).restrict A ≤ ν := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let q := fun x => Real.sqrt (normGradSqFun g u x)
  let C : ℝ := β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
    (Module.finrank ℝ E : ℝ)
  have he := normGradSqFun_contMDiff g hu
  have hq : Continuous (fun x => q x ^ β) :=
    he.continuous.sqrt.rpow_const (fun _ => Or.inr hβ0)
  let V := A ∩ {x | 0 < normGradSqFun g u x}
  have hV : IsOpen V := hA.inter (isOpen_lt continuous_const he.continuous)
  have hqs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => q x ^ β) V := by
    intro x hx
    exact ((Real.contDiffAt_rpow_const_of_ne (Real.sqrt_pos.mpr hx.2).ne').contMDiffAt.comp x
      ((contMDiffOn_sqrt_pos_locus he).contMDiffAt
        ((isOpen_lt continuous_const he.continuous).mem_nhds hx.2))).contMDiffWithinAt
  have hr := (ae_restrict_iff' hV.measurableSet).mp
    (rnDeriv_local_laplacian_measure_eq_on_contMDiffOn g (continuous_const.mul hq) hV hqs
      (fun φ hφ hs => hν φ hφ (hs.trans inter_subset_left)))
  have hle : (A.indicator (fun x => ENNReal.ofReal
      (C * normSq0S g x 2 (hessTensorAt g u x) * q x ^ (β - 2)))) ≤ᵐ[μ] ν.rnDeriv μ := by
    filter_upwards [hr] with x hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      by_cases hp : 0 < normGradSqFun g u x
      · rw [hx ⟨hxA, hp⟩]
        apply ENNReal.ofReal_le_ofReal
        have hb := laplacian_gradient_power_ge_hessian_of_harmonic
          g hu hU hharm hβ0 hβ1 hRic (hAU hxA) hp
        change C * normSq0S g x 2 (hessTensorAt g u x) * q x ^ (β - 2) -
          (β * κ) * q x ^ β ≤ laplacian (LeviCivita g) g (fun y => q y ^ β) x at hb
        change C * normSq0S g x 2 (hessTensorAt g u x) * q x ^ (β - 2) ≤
          laplacian (LeviCivita g) g (fun y => q y ^ β) x + (β * κ) * q x ^ β
        linarith only [hb]
      · have hz : q x = 0 := by
          have hez : normGradSqFun g u x = 0 :=
            le_antisymm (not_lt.mp hp) (normGradSqFun_nonneg g u x)
          simp only [q, hez, Real.sqrt_zero]
        simp only [hz, Real.zero_rpow (by linarith : β - 2 ≠ 0), mul_zero,
          ENNReal.ofReal_zero, zero_le]
    · simp only [indicator_of_notMem hxA, zero_le]
  have hdom := (withDensity_mono hle).trans (Measure.withDensity_rnDeriv_le ν μ)
  rw [withDensity_indicator hA.measurableSet] at hdom
  rw [restrict_withDensity hA.measurableSet]
  exact hdom

end DifferentialGeometry
