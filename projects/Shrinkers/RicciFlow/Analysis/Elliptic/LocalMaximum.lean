/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.LocalBochner
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum

/-! # Local maximum calculus for the actual Laplace--Beltrami operator -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Elliptic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual Laplacian is nonpositive at a local maximum, using only
smoothness at the evaluation point. -/
theorem laplacian_nonpos_of_max_at (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x)
    (hmax : IsLocalMax f x) : laplacian (LeviCivita g) g f x ≤ 0 := by
  have hfn : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y := by
    have hn := (contMDiffAt_iff_contMDiffAt_nhds (by decide)).mp
      (hf.of_le (by simp) : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f x)
    exact hn.mono (fun _ hy => hy.mdifferentiableAt (by simp))
  have hfx := hf.mdifferentiableAt (by simp)
  have hnegnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (-f) y :=
    hfn.mono (fun _ hy => hy.neg)
  have hmc : IsMetricCompatible (LeviCivita g) g := by
    simpa only [LeviCivita] using leviCivitaConnectionOfMetric_isMetricCompatible g
  have hneg := laplacian_nonneg_at_spatial_min_of_metricCompatible
    (LeviCivita g) g hmc hmax.neg hfx.neg hnegnear
    ((gradientFun_contMDiffAt g hf.neg).mdifferentiableAt (by simp))
  have hlin := laplacian_smul_at (LeviCivita g) g (-1) hfn
    ((gradientFun_contMDiffAt g hf).mdifferentiableAt (by simp))
  have heq : (-f) = (-1 : ℝ) • f := by ext y; simp
  change 0 ≤ laplacian (LeviCivita g) g (-f) x at hneg
  rw [heq, hlin] at hneg
  linarith

/-- The neighborhood formulation of the actual local maximum Laplacian sign. -/
theorem local_laplacian_nonpos_of_max (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U)
    (hmax : IsLocalMax f x) : laplacian (LeviCivita g) g f x ≤ 0 :=
  laplacian_nonpos_of_max_at g (hf.contMDiffAt (hU.mem_nhds hx)) hmax

end RicciFlow.Analysis.Elliptic
