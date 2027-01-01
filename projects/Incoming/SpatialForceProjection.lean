/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialForceInputs

/-! # The metric derivative in the contact expression -/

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


open private metric_derivative from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection

/-- Skewness of the complex structure in the second slot accounts
for the minus sign in the lowered connection formula. -/
theorem spatial_force_projection (U : Set E) (g : E → Bilin) :
    SpatialForceProjection U g := by
  intro pos z hz a d v
  have h₁ : (fun y => g y a d) =ᶠ[𝓝 z] fun y => g y d a :=
    Filter.mem_of_superset (pos.1.1.mem_nhds hz) fun y hy => pos.1.2.2.1 y hy a d
  have h₂ : (fun y => g y (Complex.I • a) d) =ᶠ[𝓝 z]
      fun y => -g y (Complex.I • d) a := by
    filter_upwards [pos.1.1.mem_nhds hz] with y hy
    have h : g y (Complex.I • d) (Complex.I • (Complex.I • a)) =
        g y d (Complex.I • a) := pos.1.2.2.2.1 y hy _ _
    refine (pos.1.2.2.1 y hy (Complex.I • a) d).trans (h.symm.trans ?_)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  have hd := ((pos.2 z hz).1.differentiableAt (by simp))
  rw [h₁.fderiv_eq, h₂.fderiv_eq, fderiv_fun_neg, neg_apply,
    metric_derivative g z hd, metric_derivative g z hd, ← sub_eq_add_neg]
  exact ((native_kahler_connection E U g pos z hz).2.2.2.2.2 v d a).symm

end MMPCheck.Projective
end
