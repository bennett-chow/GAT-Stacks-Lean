/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularExhaustionLaplacian

/-!
# The weak Riemannian heat equation for the actual exhaustion semigroup

Symmetry and the generator-domain inclusion of compact smooth tests give the
heat equation for every ambient L² initial datum. Pairing against any compactly
supported smooth test has the expected strong scalar time derivative: a right
derivative at zero and an ordinary derivative at every positive time.

The operator, measure, and Laplacian are the actual canonical constructions.
Spatial smoothness and a complete pointwise heat kernel remain further steps.
-/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open _root_.MeasureTheory
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- Every L² heat orbit solves the weak Riemannian heat equation, including
the right derivative at zero. -/
theorem regularExhaustionHeat_weak_heat_equation
    (F : L2) (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ))
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s => ∫ x, regularExhaustionHeatSemigroup I g s F x * φ x
        ∂riemannianVolumeMeasure I M g)
      (∫ x, regularExhaustionHeatSemigroup I g t F x * ΔG g φ x
        ∂riemannianVolumeMeasure I M g) (Ici 0) t := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let S := regularExhaustionHeatSemigroup I g
  have hφ : MemLp (φ : M → ℝ) 2 μ := φ.contMDiff.continuous.memLp_of_hasCompactSupport hc
  have hΔc : HasCompactSupport (ΔG g φ) :=
    DifferentialGeometry.Integral.DivergenceTheorem.hasCompactSupport_divergence_g g
      (hasCompactSupport_grad_g g φ hc)
  have hΔ : MemLp (ΔG g φ) 2 μ := (Δ_g_contMDiff g φ).continuous.memLp_of_hasCompactSupport hΔc
  let U := hφ.toLp (φ : M → ℝ)
  let V := hΔ.toLp (ΔG g φ)
  have hgraph := regularExhaustionGenerator_smooth_graph I g
    (φ : M → ℝ) φ.contMDiff hc U V (MemLp.coeFn_toLp hφ) (MemLp.coeFn_toLp hΔ)
  obtain ⟨u, hu, hv⟩ := (regularExhaustionGenerator I g).mem_graph_iff.mp hgraph
  have hd := regularExhaustionHeat_generator_hasDerivWithinAt I g u t ht
  rw [hu, hv] at hd
  have hd' : HasDerivWithinAt (fun s => inner ℝ F (S s U))
      (inner ℝ F (S t V)) (Ici 0) t := by
    simpa only [inner_zero_left, add_zero] using
      (hasDerivWithinAt_const t (Ici 0) F).inner ℝ hd
  rw [← regularExhaustionHeatSemigroup_inner I g t ht F V] at hd'
  have hd'' := hd'.congr_of_mem (fun s hs => regularExhaustionHeatSemigroup_inner I g s hs F U) ht
  have hpair (X Y : L2) (ψ : M → ℝ) (hY : (Y : M → ℝ) =ᵐ[μ] ψ) :
      inner ℝ X Y = ∫ x, X x * ψ x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hY] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  have hfun : (fun s => inner ℝ (S s F) U) = (fun s => ∫ x, S s F x * φ x ∂μ) :=
    funext (fun s => hpair (S s F) U φ (MemLp.coeFn_toLp hφ))
  rw [hfun, hpair (S t F) V (ΔG g φ) (MemLp.coeFn_toLp hΔ)] at hd''
  exact hd''

/-- At positive times the weak Riemannian heat equation has an ordinary time derivative. -/
theorem regularExhaustionHeat_weak_heat_equation_pos
    (F : L2) (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ))
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt
      (fun s => ∫ x, regularExhaustionHeatSemigroup I g s F x * φ x
        ∂riemannianVolumeMeasure I M g)
      (∫ x, regularExhaustionHeatSemigroup I g t F x * ΔG g φ x
        ∂riemannianVolumeMeasure I M g) t :=
  (regularExhaustionHeat_weak_heat_equation I g F φ hc t ht.le).hasDerivAt
    (Ici_mem_nhds ht)
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
