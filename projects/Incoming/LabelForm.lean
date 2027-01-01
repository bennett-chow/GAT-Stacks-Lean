/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import LabelUpperInputs

/-! # Transfer the outgoing horizontal inequality on the common labels -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.DifferentialForm (pullback)
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {N O : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [TopologicalSpace O] [ChartedSpace E O] [IsManifold 𝓘(ℂ, E) ∞ O]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri

/-- The factor in the form estimate is unchanged on the resolution. -/
theorem label_form [T2Space N] (D : TopologicalSpace.Opens N) (w : D → O)
    (hw : ContMDiff IC IC ∞ w)
    (kβ : SmoothRiemannianMetric II N) (β : Form E N 2)
    (repr : ∀ x v u, kβ.inner x v u = β x ![v, canonicalRealTangentJ x u])
    (A : Form E O 2)
    (eq : pullback w (SchwarzPotential.contMDiff_real_of_complex hw) A =
      pullback (Subtype.val : D → N) contMDiff_subtype_val β)
    (x : D) (v : TangentSpace II x) :
    let u := mfderiv II II w x v
    (kβ.restrictOpen D).inner x v v = A (w x) ![u, canonicalRealTangentJ (w x) u] := by
  have hi : ContMDiff IC IC ∞ (Subtype.val : D → N) := contMDiff_subtype_val
  have test := congrArg (fun B : Form E D 2 => B x ![v, canonicalRealTangentJ x v]) eq
  rw [pluri_pair, pluri_pair, canonicalRealTangentJ_mfderiv (hw.mdifferentiable (by simp) x),
    canonicalRealTangentJ_mfderiv (hi.mdifferentiable (by simp) x),
    mfderiv_subtype_val_apply] at test
  rw [SmoothRiemannianMetric.restrictOpen_inner]
  exact (repr x.val v v).trans test.symm

end MMPCheck.Projective
end
