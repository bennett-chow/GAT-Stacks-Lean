/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialFixedInputs

/-! # Maximum estimate for the shifted linear correction -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open scoped Matrix.Norms.Elementwise
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

local notation "Met" => SmoothRiemannianMetric I G

open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- Both signs use the same metric. In particular the bound for the
linear correction is independent of the stage of the nonlinear solve. -/
theorem spatial_velocity_cap [T2Space G] [CompactSpace G] [Nonempty G]
    (g : Met) (l : ℝ) (w z : Sc) (C : ℝ) : SpatialVelocityCap g l w z C := by
  intro hl bound eq y
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have side (a : ℝ) (ha : |a| = 1) : a * w y ≤ C / l := by
    have h : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun p => a * w p) := contMDiff_const.mul w.contMDiff
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h.continuous.continuousOn
    have hm := Analysis.HeatEquation.laplacian_nonpos_at_max g h
      (x_max := x) (fun p => hx (mem_univ p))
    have hs := laplacian_smul_at (LeviCivita g) g a
      (Eventually.of_forall (w.contMDiff.mdifferentiable (by simp)))
      ((gradientFun_contMDiffAt g (w.contMDiff x)).mdifferentiableAt (by simp))
    change laplacian (LeviCivita g) g (fun p => a * w p) x = _ at hs
    rw [← laplacian_levi_eq g h, hs, laplacian_levi_eq g w.contMDiff] at hm
    change a * ΔG g w x ≤ 0 at hm
    rw [eq] at hm
    have hz : |a * z x| ≤ C := by
      rw [abs_mul, ha, one_mul, ← Real.norm_eq_abs]
      exact bound x
    exact (hx (mem_univ y)).trans ((le_div_iff₀ hl).mpr (by
      linarith only [hm,(abs_le.mp hz).1]))
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith only [side (-1) (by norm_num)]
  · simpa only [one_mul] using side 1 abs_one


end MMPCheck.Projective
end
