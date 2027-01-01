/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialTrackingInputs

/-! # The shifted equation cancels the linear volume increment -/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.PDE.RicciFlow
open ComplexManifold ComplexManifold.PotentialCurrent FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Form₂" => DifferentialForm I G 2
local notation "Sc" => C^∞⟮I, G; ℝ⟯
local notation "J" => canonicalRealTangentJ (E := E) (M := G)

variable [T2Space G] [CompactSpace G]

open private velocityForm velocity_add from OriginalPoissonStepsSources

omit [T2Space G] [CompactSpace G] in
/-- Use the volume of the same current form as the intermediate
factor. Its log cancels before estimating the remainder. -/
theorem spatial_log_increment (θ : Form₂) (l : ℝ) (u w z : Sc) (s : ℝ) :
    SpatialLogIncrement θ l u w z s := by
  unfold SpatialLogIncrement
  intro Ω V ht pt po pv htrace
  have eq : spatialMAForm θ (u + s • w) = Ω + s • V := by
    change θ + velocityForm (u + s • w) = θ + velocityForm u + s • velocityForm w
    rw [velocity_add, add_assoc]
  refine ⟨eq, fun x => ?_⟩
  have ho : IsReal11 Ω := isReal11_add ht (isReal11_manifoldDdc u.contMDiff)
  have hv : IsReal11 (Ω + s • V) :=
    isReal11_add ho (isReal11_smul s (isReal11_manifoldDdc w.contMDiff))
  have a := (twistedGram_posDef ht (pt x)).det_pos
  have b := (twistedGram_posDef ho (po x)).det_pos
  have mul : volumeRatio (Ω + s • V) θ x = volumeRatio Ω θ x * volumeRatio (Ω + s • V) Ω x := by
    unfold volumeRatio
    rw [← Real.sqrt_mul (div_nonneg b.le a.le)]
    congr 1
    field_simp
  unfold spatialLogMap
  rw [eq, mul, Real.log_mul (volumeRatio_pos ho (po x) ht (pt x)).ne'
    (volumeRatio_pos hv (pv x) ho (po x)).ne', htrace]
  change _ - l * (u x + s * w x) - (Real.log (volumeRatio Ω θ x) - l * u x) - s * z x = _
  ring


end MMPCheck.Projective
end
