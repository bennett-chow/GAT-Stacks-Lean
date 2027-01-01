/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialShiftInputs

/-! # Iterating the inverse on smooth data -/

noncomputable section

open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.Spectral
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Met" => SmoothRiemannianMetric I M
local notation "Sc" => C^∞⟮I, M; ℝ⟯

/-- Apply the classical operator once more to the smooth right hand
side before using the induction hypothesis. -/
theorem spatial_resolvent_range (g : Met) : SpatialResolventRange g := by
  intro k
  induction k with
  | zero => exact fun u => ⟨u, rfl⟩
  | succ k ih =>
    intro u
    obtain ⟨v, hv⟩ := ih u.oneSubLapClassical
    refine ⟨v, ?_⟩
    rw [iteratedResolventL2_succ_apply, hv, resolventL2_apply,
      resolvent_smoothToLp_oneSubLapClassical, H1ComplToLp_smoothToH1Compl]


end MMPCheck.Projective
end
