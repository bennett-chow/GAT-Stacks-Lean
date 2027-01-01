/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingIso

/-! # Recovering the projector on a nonzero column -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open scoped NNReal
open DifferentialGeometry.Geometry

/-- Recover a projector from any admissible column and control
all recovered ratios on one neighborhood in matrix space. -/
def nativeDiscMarkingColumnContract : Prop :=
  ∀ {γ : Type*} [Fintype γ] (z : γ → ℂ) (b : γ), z b ≠ 0 →
    let F := nativeDiscProjector z
    let u := fun (G : γ → γ → ℂ) j => G j b / G b b
    nativeDiscProjector (u F) = F ∧
      ∃ (V : Set (γ → γ → ℂ)) (C : ℝ≥0), V ∈ 𝓝 F ∧ (∀ G ∈ V, G b b ≠ 0) ∧
        LipschitzOnWith C u V

/-- A column ratio normalizes by one nonzero scalar. Work on a
matrix neighborhood where the denominator remains nonzero. -/
theorem native_disc_marking_column : nativeDiscMarkingColumnContract := by
  intro γ _ z b hb F u
  obtain ⟨_, hscale, hdiag, hratio⟩ := native_disc_projector z b hb
  have hn : F b b ≠ 0 := (hdiag b).mpr hb
  refine ⟨?_, ?_⟩
  · have he : u F = (z b)⁻¹ • z := by
      funext j
      unfold u F
      rw [hratio, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [he]
    exact hscale _ (inv_ne_zero hb)
  have hcoord (j : γ) : ContDiffAt ℝ 1 (fun G : γ → γ → ℂ => G j b) F :=
    contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_id j) b
  have hd : ContDiffAt ℝ 1 u F := by
    refine contDiffAt_pi.mpr fun j => ?_
    simp only [u, div_eq_mul_inv]
    exact (hcoord j).mul ((hcoord b).inv hn)
  obtain ⟨K, V, hV, hk⟩ := hd.exists_lipschitzOnWith
  exact ⟨V ∩ {G | G b b ≠ 0}, K,
    inter_mem hV ((hcoord b).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hn)),
    fun _ h => h.2, hk.mono inter_subset_left⟩

end DifferentialGeometry.PDE.RicciFlow
end
