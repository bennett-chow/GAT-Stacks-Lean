/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTerminalCircle

/-! # Background potentials across the exceptional set -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Recover a background potential on a chart from its
diagonal identity on the dense open. No extension of a
potential value or of a derivative on that open is used. -/
def nativeDiscProjectiveCircleContract : Prop :=
  ∀ {N X : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    [TopologicalSpace X] [T2Space X] [ChartedSpace N X] [IsManifold 𝓘(ℂ, N) ∞ X]
    (Ω : TopologicalSpace.Opens X) (C : Form N X 2) (e : OpenPartialHomeomorph X N)
    (D : Set N) (Q : N → ℝ),
    Dense (Ω : Set X) → e ∈ IsManifold.maximalAtlas 𝓘(ℂ, N) ∞ X →
    IsOpen D → D ⊆ e.target → (∀ z ∈ D, ContDiffAt ℝ 2 Q z) →
    (∀ z ∈ D, e.symm z ∈ Ω →
      let d := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) e.symm z
      ∀ v, nativeDiscLevi Q z v = C (e.symm z) ![d v, J (e.symm z) (d v)]) →
    ∀ z ∈ D,
      let d := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) e.symm z
      ∀ v, nativeDiscLevi Q z v = C (e.symm z) ![d v, J (e.symm z) (d v)]

open private endpoint_continuous twisted_continuous
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscVerticalLevi

/-- A strict discrepancy of the two continuous pairings would
persist on a neighborhood, hence also at a point of the dense open. -/
theorem native_disc_projective_circle : nativeDiscProjectiveCircleContract := by
  intro N X _ _ _ _ _ _ _ Ω C e D Q hden he ho hd hq h z hz d v
  have ht := (endpoint_continuous (hq z hz) v).sub
    (twisted_continuous C e he z (hd hz) v)
  by_contra hbad
  have hn := ht.eventually_ne (sub_ne_zero.mpr hbad)
  have hp := e.map_target (hd hz)
  have ha : ∃ᶠ y in 𝓝 (e.symm z), y ∈ Ω :=
    mem_closure_iff_frequently.mp (hden (e.symm z))
  have hl : Tendsto e (𝓝 (e.symm z)) (𝓝 z) := by
    simpa only [e.right_inv (hd hz)] using (e.continuousAt hp).tendsto
  obtain ⟨y, hy, hy', hz', hne⟩ := (ha.and_eventually
    ((e.open_source.eventually_mem hp).and
      (hl.eventually ((ho.eventually_mem hz).and hn)))).exists
  exact hne (sub_eq_zero.mpr (h (e y) hz' (by rwa [e.left_inv hy']) v))

end DifferentialGeometry.PDE.RicciFlow
end
