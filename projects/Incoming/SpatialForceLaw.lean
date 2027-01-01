/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialForceInputs

/-! # Removing the unknown metric from the right hand side -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ContinuousLinearMap

omit [FiniteDimensional ℂ E] in
private theorem hessian_affine {U : Set E} (op : IsOpen U)
    {L u f : E → ℝ} (l : ℝ) (smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ u z)
    (reg : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) (eq : ∀ z ∈ U, L z = f z + l * u z)
    {z : E} (hz : z ∈ U) (a d : E) :
    fderiv ℝ (fderiv ℝ L) z a d =
      fderiv ℝ (fderiv ℝ f) z a d + l * fderiv ℝ (fderiv ℝ u) z a d := by
  have first : fderiv ℝ L =ᶠ[𝓝 z] fun y => fderiv ℝ f y + l • fderiv ℝ u y := by
    filter_upwards [op.mem_nhds hz] with y hy
    have same : L =ᶠ[𝓝 y] fun w => f w + l * u w :=
      mem_of_superset (op.mem_nhds hy) eq
    have hu := (smooth y hy).differentiableAt (by simp)
    rw [same.fderiv_eq, fderiv_fun_add ((reg y hy).differentiableAt (by simp))
      (hu.const_mul l), fderiv_const_mul hu]
  have hu := ((smooth z hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hf := ((reg z hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [first.fderiv_eq, fderiv_fun_add hf
    (show DifferentiableAt ℝ (fun y => l • fderiv ℝ u y) z from hu.const_smul l),
      fderiv_fun_const_smul hu]
  rfl

omit [FiniteDimensional ℂ E] in
/-- Polarize the diagonal identity in the real coordinates before
differentiating the regular part of the force. -/
theorem spatial_force_law (U : Set E) (g A : E → Bilin) (L u f : E → ℝ) (l : ℝ) :
    SpatialForceLaw U g A L u f l := by
  intro op law hf z hz a d
  obtain ⟨smooth, _, sg, sa, diag⟩ := law z hz
  have add := diag (a + d)
  have sym := smooth.isSymmSndFDerivAt (by simp)
  simp only [smul_add, map_add, add_apply, sg d a, sa d a, sym d a,
    sym (Complex.I • a) (Complex.I • d)] at add
  have lin := hessian_affine op l (fun y hy => (law y hy).1) hf
    (fun y hy => (law y hy).2.1) hz
  unfold nativeKahlerForcing
  rw [lin a d, lin (Complex.I • d) (Complex.I • a)]
  have mixed : 2 * g z a d = 2 * A z a d + fderiv ℝ (fderiv ℝ u) z a d +
      fderiv ℝ (fderiv ℝ u) z (Complex.I • d) (Complex.I • a) := by
    linarith only [diag a, diag d, add]
  linarith only [congrArg (fun r : ℝ => l * r) mixed]

end MMPCheck.Projective
end
