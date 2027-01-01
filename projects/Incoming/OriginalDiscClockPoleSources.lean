/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockPole
import OriginalDiscClockCurvatureSources

/-! # Restriction of compact superlevels and chart germs to the original open -/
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
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Use the ambient logarithm only on its positive locus.
All tangent tests are taken in the original restricted chart. -/
def nativeDiscRestrictedPoleContract (Ω : TopologicalSpace.Opens M)
    (A : Form E Ω 2) : Prop :=
  ∀ (hn : Nonempty Ω) (χ : Form E Ω 2) (T : ℝ) (q l : M → ℝ),
    (∀ y, y ∈ Ω ↔ 0 < q y) →
    (∀ z : ℝ, IsCompact {y | 0 < q y ∧ z ≤ l y}) → (∀ x : Ω, l x ≤ 0) →
    (∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      0 ≤ A x e + T * χ x e) →
    (∀ x : Ω, ∃ (c : OpenPartialHomeomorph M E) (z : E),
      let S := c.subtypeRestr hn
      c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M ∧ z ∈ S.target ∧ S.symm z = x ∧
      ContDiffAt ℝ ∞ (l ∘ c.symm) z ∧
      ∀ w, let u := mfderiv II II S.symm z w
        0 ≤ A (S.symm z) ![u, J (S.symm z) u] + nativeDiscLevi (l ∘ c.symm) z w) →
    ∀ r ∈ Ioo 0 T, ∃ P : C^∞⟮II, Ω; ℝ⟯, (∀ x, P x = (1 - r / T) * l x) ∧
      (∀ z : ℝ, IsCompact {x | z ≤ P x}) ∧ (∀ x, P x ≤ 0) ∧
      ∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
        0 ≤ A x e + r * χ x e + manifoldDdc J P P.contMDiff x e

open private restricted_atlas from OriginalDiscPullbackMetricSources

/-- The ambient level set has the same underlying points as
the intrinsic one. At a positive point the two inverse charts
agree after applying the subtype inclusion. -/
theorem native_disc_restricted_pole (Ω : TopologicalSpace.Opens M)
    (A : Form E Ω 2) : nativeDiscRestrictedPoleContract Ω A := by
  intro hn χ T q l hΩ hc hneg ht hp
  refine native_disc_clock_pole A χ T (fun x => l x) ?_ hneg ht ?_
  · intro s
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' {x : Ω | s ≤ l x} = {y | 0 < q y ∧ s ≤ l y} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(hΩ x).mp x.property, hx⟩
      intro hy
      exact ⟨⟨y, (hΩ y).mpr hy.1⟩, hy.2, rfl⟩
    rw [he]
    exact hc s
  intro x
  obtain ⟨c, z, h, hz, hx, hd, hl⟩ := hp x
  let S := c.subtypeRestr hn
  refine ⟨S, z, l ∘ c.symm, restricted_atlas Ω hn c h, hz, hx, ?_, hd, hl⟩
  filter_upwards [S.open_target.mem_nhds hz] with w hw
  exact congrArg l (c.subtypeRestr_symm_apply hn hw).symm

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_restricted_pole))

end DifferentialGeometry.PDE.RicciFlow
end
