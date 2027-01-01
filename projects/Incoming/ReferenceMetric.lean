/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import AmbientCeilingInputs

/-! # Read the target form on the same tangent vectors -/

noncomputable section

open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

open ComplexManifold.PotentialCurrent DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri

variable {N M : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- The two holomorphic maps to the target use the same local potential.
The resulting quadratic identity involves only the common open. -/
theorem reference_metric {Y I J : Type*} [TopologicalSpace Y] [Fintype I] [DecidableEq I]
    {w : Y → I → ℂ} {P : KahlerCover w J}
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold IC ∞ V] [T2Space V]
    {p : V → Y} {r : M → Y} (hp : Continuous p) (hr : Continuous r)
    {B : Form E V 2} {A : Form E M 2} (hB : ModelsCover P p B) (hA : ModelsCover P r A)
    (i : N → V) (hi : ContMDiff IC IC ∞ i) (k : SmoothRiemannianMetric II N)
    (repr : ∀ x v u, k.inner x v u =
      pullback i (SchwarzPotential.contMDiff_real_of_complex hi) B x
        ![v, canonicalRealTangentJ x u])
    (D : TopologicalSpace.Opens N) (Ω : TopologicalSpace.Opens M) (b : Ω ≃ₘ⟮II, II⟯ D)
    (hb : ContMDiff IC IC ∞ b) (compat : ∀ x : Ω, p (i (b x).val) = r x.val)
    (x : Ω) (v : TangentSpace II x) :
    (Diffeomorph.pullbackMetricCross (k.restrictOpen D) b).inner x v v =
      A x.val ![v, canonicalRealTangentJ x.val v] := by
  let j := (Subtype.val : D → N) ∘ b
  have hj : ContMDiff IC IC ∞ j := contMDiff_subtype_val.comp hb
  have hs : ContMDiff IC IC ∞ (Subtype.val : Ω → M) := contMDiff_subtype_val
  have eq := resolution_cover Ω (i ∘ j) (hi.comp hj) hr hp compat hA hB
  rw [DifferentialForm.pullback_comp j (SchwarzPotential.contMDiff_real_of_complex hj)
    i (SchwarzPotential.contMDiff_real_of_complex hi)] at eq
  have test := congrArg (fun R : Form E Ω 2 => R x ![v, canonicalRealTangentJ x v]) eq
  rw [pluri_pair, pluri_pair, canonicalRealTangentJ_mfderiv (hs.mdifferentiable (by simp) x),
    canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x),
    mfderiv_subtype_val_apply, ← repr] at test
  have ht : ContMDiff II II ∞ (Subtype.val : D → N) := contMDiff_subtype_val
  unfold j at test
  rw [mfderiv_comp x (ht.mdifferentiable (by simp) _) (b.contMDiff.mdifferentiable (by simp) x),
    ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply] at test
  rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner]
  exact test.symm

end MMPCheck.Projective
end
