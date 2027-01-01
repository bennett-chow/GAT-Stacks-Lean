/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the regular labels at the restart.
-/
import LiftedCoverPoles

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


open DifferentialGeometry.DifferentialForm
local notation "IC" => 𝓘(ℂ, E)
variable {V W : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℂ, E) ∞ W]
    [T2Space W]

omit [T2Space N] [SigmaCompactSpace N] in
/-- Compare the actual restricted incoming terminal background with the
outgoing initial background. The two regular models use a single cover
on the target, and only their target labels have to agree. -/
theorem restart_form {Y α ι : Type*} [TopologicalSpace Y] [Fintype α] [DecidableEq α]
    {w : Y → α → ℂ} {P : KahlerCover w ι}
    {p : V → Y} {q : W → Y} (hp : Continuous p) (hq : Continuous q)
    {B : Form E V 2} {A : Form E W 2} (hB : ModelsCover P p B) (hA : ModelsCover P q A)
    (i : N → V) (hi : ContMDiff IC IC ∞ i) {B₁ : Form E N 2}
    (res : pullback i (SchwarzPotential.contMDiff_real_of_complex hi) B = B₁)
    (D : TopologicalSpace.Opens N) (j : D → W) (hj : ContMDiff IC IC ∞ j)
    (mark : ∀ x : D, q (j x) = p (i x.val)) :
    pullback j (SchwarzPotential.contMDiff_real_of_complex hj) A =
      pullback (Subtype.val : D → N) contMDiff_subtype_val B₁ := by
  let d := (Subtype.val : D → N)
  have hd : ContMDiff IC IC ∞ d := contMDiff_subtype_val
  have h := models_cover_compare (i ∘ d) (hi.comp hd) j hj hp hq mark hB hA
  rw [pullback_comp d (SchwarzPotential.contMDiff_real_of_complex hd) i
    (SchwarzPotential.contMDiff_real_of_complex hi), res] at h
  exact h.symm

end MMPCheck
end
