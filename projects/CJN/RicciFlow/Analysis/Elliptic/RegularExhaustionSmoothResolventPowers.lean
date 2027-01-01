/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularExhaustionLaplacian

/-!
# Compact smooth functions lie in every resolvent power range

Iterating the actual compact smooth equation R(1 - Delta)phi = phi produces
preimages of every order in the canonical L2 resolvent power ranges.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

theorem regularExhaustionSmoothCompact_resolventPower (k : ℕ)
    (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ)) :
    ∃ F : L2, (φ : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (regularExhaustionResolvent I g 1 zero_lt_one ^ k) F := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let R := regularExhaustionResolvent I g 1 zero_lt_one
  induction k generalizing φ with
  | zero =>
    have hφ : MemLp (φ : M → ℝ) 2 μ := φ.contMDiff.continuous.memLp_of_hasCompactSupport hc
    refine ⟨hφ.toLp φ, ?_⟩
    simpa only [pow_zero, one_apply_eq_self] using hφ.coeFn_toLp.symm
  | succ k ih =>
    have hΔc : HasCompactSupport (ΔG g φ) :=
      DifferentialGeometry.Integral.DivergenceTheorem.hasCompactSupport_divergence_g g
        (hasCompactSupport_grad_g g φ hc)
    let χ : C^∞⟮I, M; ℝ⟯ := ⟨fun x => φ x - ΔG g φ x, φ.contMDiff.sub (Δ_g_contMDiff g φ)⟩
    have hχ : HasCompactSupport (χ : M → ℝ) := hc.sub hΔc
    obtain ⟨F, hF⟩ := ih χ hχ
    have hφ : MemLp (φ : M → ℝ) 2 μ := φ.contMDiff.continuous.memLp_of_hasCompactSupport hc
    let U : L2 := hφ.toLp φ
    have hR : R ((R ^ k) F) = U := regularExhaustionResolvent_smooth I g φ φ.contMDiff hc
      U ((R ^ k) F) hφ.coeFn_toLp hF.symm
    refine ⟨F, ?_⟩
    have he : (R ^ (k + 1)) F = U := by
      rw [pow_succ', mul_apply_eq_comp]
      exact hR
    change (φ : M → ℝ) =ᵐ[μ] (R ^ (k + 1)) F
    rw [he]
    exact hφ.coeFn_toLp.symm
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
