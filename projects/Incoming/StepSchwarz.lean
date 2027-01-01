/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import StepRicci

/-! # The spatial log inequality at one implicit metric step -/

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

private theorem log_step {s b r t q d τ κ : ℝ} (hs : 0 < s) (ht : 0 < τ)
    (step : 2 * τ * r = b - 2 * s) (target : t ≤ 4 * κ * s ^ 2)
    (jet : d ≤ s * q) :
    (b / (2 * s) - 1) / τ - 2 * κ * (2 * s) ≤
      s⁻¹ * (q + r - t) - (s ^ 2)⁻¹ * d := by
  have eq : (b / (2 * s) - 1) / τ = r / s := by
    rw [div_eq_iff ht.ne', sub_eq_iff_eq_add, div_eq_iff (by positivity : 2 * s ≠ 0)]
    field_simp
    linarith only [step]
  rw [eq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left target hs.le, jet]

/-- The full unshifted logarithm is legitimate on the common open.
The holomorphic gradient inequality pays exactly for its negative term. -/
theorem step_schwarz [T2Space G] [T2Space B] (g₀ g : SmoothRiemannianMetric I G)
    (h : SmoothRiemannianMetric J B) (f : G → B) : StepSchwarz g₀ g h f := by
  intro kg kh hol κ bound pos τ ht step x S
  obtain ⟨J₁, J₂, _, _, hf, _⟩ := CanonicalKahler.holomorphic_map_family E F G B g h
    kg.1 kh.1 kg.2 kh.2 f hol
  have smooth := energy_contMDiff g h f hf.1
  have ep (y : G) : 0 < energy g h f y := pos_of_mul_pos_right (pos y) (by norm_num)
  have logSmooth : ContMDiff I 𝓘(ℝ) ∞ (fun y => Real.log (energy g h f y)) :=
    fun y => (Real.contDiffAt_log.mpr (ep y).ne').contMDiffAt.comp y (smooth y)
  have logEq : Real.log ∘ markedTrace g h f =
      fun y => Real.log 2 + Real.log (energy g h f y) :=
    funext fun y => Real.log_mul (by norm_num) (ep y).ne'
  rw [logEq, laplacian_add_const (LeviCivita g) g (Real.log 2)
      (Eventually.of_forall (logSmooth.mdifferentiable (by simp)))
      (gradientFun_mdiffAt g logSmooth x),
    laplacian_log (LeviCivita g) g (smooth.mdifferentiable (by simp)) ep
      (gradientFun_mdiffAt g smooth x),
    laplacian_energy_holomorphic g h J₁ J₂ f hf]
  exact log_step (ep x) ht (step_ricci g₀ g h f τ step x)
    (targetCurvature_le g h f κ bound x) (differentialNormSq_energy_le g h J₁ J₂ f hf x)

end MMPCheck.Projective
end
