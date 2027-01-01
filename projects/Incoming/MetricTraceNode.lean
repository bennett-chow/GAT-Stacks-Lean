/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import StepSchwarz

/-! # The penalized spatial maximum in the actual metric -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- At each fixed node the pole has a finite cost. The bound is allowed
to vary with the mesh and is removed by the scalar maximum argument. -/
theorem metric_trace_node [T2Space G] [SigmaCompactSpace G] [T2Space B]
    (g₀ g : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B) (f : G → B) :
    MetricTraceNode g₀ g h f := by
  intro kg kh hf κ hκ pos bd τ ht step ψ smooth neg pole K cost
  let Δ := laplacian (LeviCivita g) g
  have cf := SchwarzPotential.contMDiff_real_of_complex hf
  have hs : ContMDiff I 𝓘(ℝ) ∞ (markedTrace g h f) :=
    contMDiff_const.mul (energy_contMDiff g h f cf)
  have hl : ContMDiff I 𝓘(ℝ) ∞ (Real.log ∘ markedTrace g h f) :=
    fun x => (Real.contDiffAt_log.mpr (pos x).ne').contMDiffAt.comp x (hs x)
  refine ⟨hs.continuous, pos, bd, ψ, Δ, K, smooth.continuous, neg, pole, cost,
    step_schwarz g₀ g h f kg kh hf κ hκ pos τ ht step, ?_⟩
  intro δ _ F
  have hd : ContMDiff I 𝓘(ℝ) ∞ (δ • ψ) := contMDiff_const.mul smooth
  constructor
  · intro x
    unfold Δ
    refine (laplacian_add_at (LeviCivita g) g
        (Eventually.of_forall (hl.mdifferentiable (by simp)))
        (Eventually.of_forall (hd.mdifferentiable (by simp)))
        (gradientFun_mdiffAt g hl x) (gradientFun_mdiffAt g hd x)).trans ?_
    rw [laplacian_const_smul (LeviCivita g) g δ (smooth.mdifferentiable (by simp))
        (gradientFun_mdiffAt g smooth x)]
  · intro y hy
    have hF : ContMDiff I 𝓘(ℝ) ∞ F := hl.add hd
    unfold Δ
    rw [laplacian_levi_eq g hF]
    exact Analysis.HeatEquation.laplacian_nonpos_at_max g hF hy

end MMPCheck.Projective
end
