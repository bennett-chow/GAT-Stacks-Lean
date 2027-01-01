/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import TerminalOpen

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


omit [T2Space N] [SigmaCompactSpace N] [FiniteDimensional ℂ E] in
/-- The fixed incoming background at the earlier endpoint gives the
lower curvature comparison for the normalized affine slope. -/
theorem earlier_comparison (A β χ : Form E N 2) {T : ℝ} (hT : 0 < T)
    (ha : ∀ x, SemiposAt A x) (hend : A + T • χ = β) :
    ∀ x, SemiposAt ((-(1 / 2 : ℝ)) • χ + (2 * T)⁻¹ • β) x := by
  intro x v
  rw [← hend, form_add_apply, form_smul_apply, form_smul_apply, form_add_apply, form_smul_apply]
  have hv := ha x v
  field_simp
  linarith

omit [T2Space N] [SigmaCompactSpace N] [FiniteDimensional ℂ E] in
/-- Both affine endpoints are in the incoming gauge. No inequality on
a flow metric is substituted for an inequality on a background. -/
theorem restricted_comparison (D : TopologicalSpace.Opens N)
    (A β χ : Form E N 2) {T : ℝ} (hT : 0 < T)
    (ha : ∀ x, SemiposAt A x) (hb : ∀ x, SemiposAt β x) (hend : A + T • χ = β) :
    let R := DifferentialForm.pullback (Subtype.val : D → N) contMDiff_subtype_val (k := 2)
    (∀ x, SemiposAt (R β) x) ∧
      ∀ x, SemiposAt ((-(1 / 2 : ℝ)) • R χ + (2 * T)⁻¹ • R β) x := by
  intro R
  refine ⟨open_semipos D hb, earlier_comparison (R A) (R β) (R χ) hT (open_semipos D ha) ?_⟩
  dsimp only [R]
  rw [← hend, DifferentialForm.pullback_add, DifferentialForm.pullback_smul]

end MMPCheck
end
