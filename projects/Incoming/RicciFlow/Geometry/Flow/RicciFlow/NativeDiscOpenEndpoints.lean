/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAxisUnits

/-! # Ambient endpoint restriction -/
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

/-- Restrict the two ambient forms to the original open space.
The first needs strict positivity only over the open. The sum
used for the branch calculation is fixed before restriction. -/
def nativeDiscOpenEndpointsContract (Ω : TopologicalSpace.Opens M) : Prop :=
  ∀ A Z : Form E M 2, IsClosedReal11 A → IsClosedReal11 Z →
    IsSemipositive11 A → IsSemipositive11 Z →
    (∀ x : Ω, ∀ v : TangentSpace II (x : M), v ≠ 0 → 0 < A x ![v, J (x : M) v]) →
    let R := fun W : Form E M 2 =>
      DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val W
    IsSemipositive11 (A + Z) ∧ IsClosedReal11 (R A) ∧ IsClosedReal11 (R Z) ∧
      (∀ x v, v ≠ 0 → 0 < R A x ![v, J x v]) ∧ IsSemipositive11 (R Z) ∧
      R (A + Z) = R A + R Z

omit [FiniteDimensional ℂ E] in
private lemma open_pair (Ω : TopologicalSpace.Opens M) (A : Form E M 2) (x : Ω)
    (v w : TangentSpace II x) :
    DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val A x ![v, w] =
      A (x : M) ![v, w] := by
  rw [DifferentialForm.pullback_apply, compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> exact mfderiv_subtype_val_apply Ω x _

omit [FiniteDimensional ℂ E] in
private lemma open_closed (Ω : TopologicalSpace.Opens M) (A : Form E M 2)
    (ha : IsClosedReal11 A) :
    IsClosedReal11 (DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val A) := by
  constructor
  · rw [← DifferentialForm.exteriorDerivative_pullback, ha.1]
    ext x v
    simp [DifferentialForm.pullback_apply]
  intro x v w
  rw [open_pair, open_pair]
  have hj (u : TangentSpace II x) : J x u = J (x : M) u :=
    HolomorphicPullbackHarmonic.canonicalJ_restrictOpen Ω x u
  rw [hj, hj]
  exact ha.2 _ _ _

omit [FiniteDimensional ℂ E] in
/-- Restriction uses the physical tangent identification and
preserves closedness. No positivity at an exceptional center is used. -/
theorem native_disc_open_endpoints (Ω : TopologicalSpace.Opens M) :
    nativeDiscOpenEndpointsContract (E := E) Ω := by
  intro A Z ha hz hA hZ hp R
  have hsum : IsSemipositive11 (A + Z) := by
    constructor
    · intro x v w
      exact congrArg₂ (· + ·) (hA.1 x v w) (hZ.1 x v w)
    exact fun x v => add_nonneg (hA.2 x v) (hZ.2 x v)
  refine ⟨hsum, open_closed Ω A ha, open_closed Ω Z hz, ?_, ⟨(open_closed Ω Z hz).2, ?_⟩, ?_⟩
  · intro x v hv
    unfold R
    rw [open_pair, show J x v = J (x : M) v from
      HolomorphicPullbackHarmonic.canonicalJ_restrictOpen Ω x v]
    exact hp x v hv
  · intro x v
    unfold R
    rw [open_pair, show J x v = J (x : M) v from
      HolomorphicPullbackHarmonic.canonicalJ_restrictOpen Ω x v]
    exact hZ.2 (x : M) v
  apply ContMDiffSection.ext
  intro x
  ext v
  simp [R, DifferentialForm.pullback_apply]

end DifferentialGeometry.PDE.RicciFlow
end
