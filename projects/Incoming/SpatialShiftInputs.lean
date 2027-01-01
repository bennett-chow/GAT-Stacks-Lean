/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import DifferentialGeometry.Analysis.Elliptic.Poisson
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling

/-! # Linear correction for the positive exponential equation -/

noncomputable section

open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.Spectral
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Met" => SmoothRiemannianMetric I M
local notation "Sc" => C^∞⟮I, M; ℝ⟯

/-- An arbitrary smooth source lies in the range of every iterated
resolvent by applying the classical differential operator first. -/
def SpatialResolventRange (g : Met) : Prop :=
  ∀ (k : ℕ) (u : SmoothScalar g), ∃ v : SmoothScalar g,
    iteratedResolventL2 g k (smoothToLp g v) = smoothToLp g u

/-- Recover the smooth representative for the same weak solution. -/
def SpatialResolventRegular (g : Met) : Prop :=
  ∀ u : SmoothScalar g, ∃ v : SmoothScalar g,
    smoothToH1Compl g v = resolvent g (smoothToLp g u) ∧ v.oneSubLapClassical = u

/-- The physical real Laplacian equals twice the complex trace.
The positive shift requires no compatibility or normalization. -/
def SpatialPositiveShift (g : Met) : Prop :=
  ∀ l : ℝ, 0 < l → ∀ f : Sc, ∃ w : Sc, ∀ x, ΔG g w x = 2 * (l * w x + f x)


end MMPCheck.Projective
end
