/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the pulled back volume in ambient coordinates.
-/
import JacobianPositive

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

open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri
open DifferentialGeometry.DifferentialForm (pullback)
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

omit [T2Space N] [SigmaCompactSpace N] in
/-- The twisted Gram matrix on an open is the restriction of the
original one, including where the matrix is singular. -/
theorem open_gram (D : TopologicalSpace.Opens N) (γ : Form E N 2) (hγ : IsReal11 γ) :
    let B := pullback (Subtype.val : D → N) contMDiff_subtype_val γ
    IsReal11 B ∧ ∀ x : D, twistedGram B x = twistedGram γ x.val ∧
      (PosAt γ x.val → PosAt B x) := by
  intro B
  have hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val : D → N) := contMDiff_subtype_val
  have hJ x := canonicalRealTangentJ_mfderiv (hi.mdifferentiable (by simp) x)
  refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
  · intro x v w
    unfold B
    rw [pluri_pair, pluri_pair, hJ x v, hJ x w]
    exact hγ x.val _ _
  · ext i j
    have hev (v w : TangentSpace II x) :
        B x ![v, canonicalRealTangentJ x w] =
          γ x.val ![v, canonicalRealTangentJ x.val w] := by
      unfold B
      rw [pluri_pair, hJ, mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
    exact hev (Module.finBasis ℝ E i) (Module.finBasis ℝ E j)
  · intro hp v hv
    unfold B
    rw [pluri_pair, hJ, mfderiv_subtype_val_apply]
    exact hp v hv

omit [T2Space N] [SigmaCompactSpace N] in
/-- Construct the target background metric on the part of the
resolution where the map to the target is an isomorphism. -/
theorem regular_target_metric (Ω : TopologicalSpace.Opens N) (D : TopologicalSpace.Opens Ω)
    {γ : Form E N 2} (hc : IsClosedReal11 γ) (hp : ∀ x : D, PosAt γ x.val.val) :
    let B := pullback (Subtype.val : D → Ω) contMDiff_subtype_val
      (pullback (Subtype.val : Ω → N) contMDiff_subtype_val γ)
    ∃ k : SmoothRiemannianMetric II D,
      (∀ x v w, k.inner x v w = B x ![v, canonicalRealTangentJ x w]) ∧
      ∀ x : D, MixedTrace.metricGram k x (Module.finBasis ℝ E) = twistedGram γ x.val.val := by
  intro B
  obtain ⟨h₁, he⟩ := open_gram Ω γ hc.2
  obtain ⟨h₂, he'⟩ := open_gram D _ h₁
  have pos (x : D) : PosAt B x := (he' x).2 ((he x.val).2 (hp x))
  let k := metricOfPositiveReal11Form canonicalRealTangentJ B canonicalRealTangentJ_sq h₂ pos
  have hk (x) (v w : TangentSpace II x) :
      k.inner x v w = B x ![v, canonicalRealTangentJ x w] :=
    metricOfPositiveReal11Form_inner _ B _ h₂ pos x v w
  refine ⟨k, hk, fun x => ?_⟩
  rw [← (he x.val).1, ← (he' x).1]
  ext i j
  exact hk x _ _

end MMPCheck
end
