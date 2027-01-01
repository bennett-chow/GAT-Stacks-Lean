/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the pulled back volume in ambient coordinates.
-/
import ProjectiveJacobian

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
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

omit [T2Space N] [SigmaCompactSpace N] in
/-- Positivity of the pulled back target form at a point implies strict
positivity of the actual normalized Jacobian there. -/
theorem jacobian_positive (h : SmoothRiemannianMetric II N)
    (hk : CanonicalKahlerPotential.IsKahler h)
    {γ : Form E N 2} (hγ : IsClosedReal11 γ) {x : N} (hp : PosAt γ x) :
    0 < ambientJacobian h γ x := by
  have h11 : IsReal11 (canonicalFundamentalForm h) := by
    intro y v w
    rw [canonicalFundamentalForm_apply h hk.1, canonicalFundamentalForm_apply h hk.1, hk.1]
  have pos : PosAt (canonicalFundamentalForm h) x := by
    intro v hv
    rw [canonicalFundamentalForm_apply h hk.1, hk.1]
    exact h.pos x v hv
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (volumeRatio_pos hγ.2 hp h11 pos)

omit [T2Space N] [SigmaCompactSpace N] [FiniteDimensional ℂ E] in
/-- Transfer strict positivity from the regular model to the lift. The
proper-time isometry rules out a kernel for the derivative. -/
theorem lifted_positive {V : Type*} [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ V] {Ω : TopologicalSpace.Opens N}
    {i : Ω → V} (hi : nativeDiscPointForward E i)
    {k : SmoothRiemannianMetric II Ω} {l : SmoothRiemannianMetric II V}
    (iso : nativeDiscPointIsometry k l i)
    {hr : ContMDiff II II ∞ i} {B : Form E V 2} {γ : Form E N 2}
    (he : DifferentialForm.pullback i hr B =
      DifferentialForm.pullback (Subtype.val : Ω → N) contMDiff_subtype_val γ)
    (x : Ω) (hx : PosAt B (i x)) : PosAt γ x.val := by
  intro v hv
  have hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val : Ω → N) := contMDiff_subtype_val
  let w : TangentSpace II x := v
  have hw : mfderiv II II i x w ≠ 0 := by
    intro h
    have hp := k.pos x w hv
    rw [iso, h, map_zero] at hp
    simp at hp
  have eq := congrArg (fun A : Form E Ω 2 => A x ![w, canonicalRealTangentJ x w]) he
  rw [pluri_pair, pluri_pair, canonicalRealTangentJ_mfderiv (hi.1.mdifferentiable (by simp) x),
    canonicalRealTangentJ_mfderiv (hs.mdifferentiable (by simp) x),
    mfderiv_subtype_val_apply Ω x] at eq
  exact lt_of_lt_of_eq (hx _ hw) eq

end MMPCheck
end
