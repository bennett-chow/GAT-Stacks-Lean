/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockWeight

/-! # Transfer the local projective cost to restricted chart tests -/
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

/-- A single projective coefficient works at the selected chart
of each point. The weight is tested only on its positive set. -/
def nativeDiscClockAtlasContract (Ω : TopologicalSpace.Opens M)
    (A : Form E Ω 2) : Prop :=
  ∀ (hn : Nonempty Ω) (c : M → OpenPartialHomeomorph M E) (U : M → Set E)
    (P t : M → E → ℝ) (q l : M → ℝ) (b : ℝ),
    (∀ y, y ∈ Ω ↔ 0 < q y) →
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) →
    let S := fun p => (c p).subtypeRestr hn
    (∀ x : Ω, ∃ p, x.val ∈ (c p).source ∧ c p x ∈ U p ∧
      ∀ w, b * nativeDiscLevi (Real.log ∘ t p) (c p x) w ≤
        nativeDiscLevi (P p) (c p x) w) →
    (∀ p, ∀ z ∈ U p ∩ (S p).target, ∀ w,
      let u := mfderiv II II (S p).symm z w
      nativeDiscLevi (P p) z w = A ((S p).symm z) ![u, J ((S p).symm z) u]) →
    (∀ p, ∀ z ∈ U p, 0 < q ((c p).symm z) →
      ContDiffAt ℝ ∞ (l ∘ (c p).symm) z ∧
      ∀ w, 0 ≤ b * nativeDiscLevi (Real.log ∘ t p) z w + nativeDiscLevi (l ∘ (c p).symm) z w) →
    ∀ x : Ω, ∃ (c : OpenPartialHomeomorph M E) (z : E),
      let S := c.subtypeRestr hn
      c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M ∧ z ∈ S.target ∧ S.symm z = x ∧
      ContDiffAt ℝ ∞ (l ∘ c.symm) z ∧
      ∀ w, let u := mfderiv II II S.symm z w
        0 ≤ A (S.symm z) ![u, J (S.symm z) u] + nativeDiscLevi (l ∘ c.symm) z w

omit [FiniteDimensional ℂ E] in
/-- Carry the two estimates to the very same coordinate and
tangent vector on the open. No rank condition is needed. -/
theorem native_disc_clock_atlas (Ω : TopologicalSpace.Opens M) (A : Form E Ω 2) :
    nativeDiscClockAtlasContract Ω A := by
  intro hn c U P t q l b hΩ hc S hsel hmatch hcost x
  obtain ⟨p, hx, hz, hle⟩ := hsel x
  have hxs : x ∈ (S p).source := by
    rw [show (S p).source = Subtype.val ⁻¹' (c p).source from (c p).subtypeRestr_source hn]
    exact hx
  have hzt : c p x ∈ (S p).target := (c p).map_subtype_source (s := Ω) hn (x := x) hx
  have hq : 0 < q ((c p).symm (c p x)) := by
    rw [(c p).left_inv hx]
    exact (hΩ x).mp x.property
  obtain ⟨hd, hb⟩ := hcost p _ hz hq
  refine ⟨c p, c p x, hc p, hzt, (S p).left_inv hxs, hd, ?_⟩
  intro w u
  exact (hb w).trans (add_le_add_left ((hle w).trans_eq (hmatch p _ ⟨hz, hzt⟩ w)) _)

end DifferentialGeometry.PDE.RicciFlow
end
