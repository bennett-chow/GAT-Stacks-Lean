/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import IncomingWeight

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


open DifferentialGeometry.DifferentialForm DifferentialGeometry.Geometry.Curvature
open private open_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints

omit [SigmaCompactSpace N] in
/-- The reference curvature agrees on the smaller open. The complex
structure, density and slope are all restricted along its inclusion. -/
theorem restricted_weight (D : TopologicalSpace.Opens N) (h : SmoothRiemannianMetric II N)
    (W : N → ℝ) (hs : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (W x))) (χ : Form E N 2)
    (hc : ∀ (x : N) (u w : TangentSpace II x),
      ((-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hs) x ![u, w] = ricciFormAt h x u w) :
    let i := (Subtype.val : D → N)
    let R := pullback i contMDiff_subtype_val χ
    let hl : ContMDiff II 𝓘(ℝ) ∞ (fun x : D => Real.log (W (i x))) :=
      hs.comp contMDiff_subtype_val
    ∀ (x : D) (u w : TangentSpace II x),
      ((-(1 / 2 : ℝ)) • R + manifoldDdc J _ hl) x ![u, w] =
        ricciFormAt (h.restrictOpen D) x u w := by
  intro i R hl x u w
  have hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ i := contMDiff_subtype_val
  have he : (-(1 / 2 : ℝ)) • R + manifoldDdc J _ hl =
      pullback i contMDiff_subtype_val ((-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hs) := by
    rw [pullback_add, pullback_smul, pullback_manifoldDdc J J _
      (fun y v => canonicalRealTangentJ_mfderiv (hi.mdifferentiable (by simp) y) v)]
    rfl
  dsimp only [i] at he
  rw [he, open_pair]
  refine (hc (x : N) u w).trans ?_
  unfold ricciFormAt
  rw [ricciTensor_restrictOpen, mfderiv_subtype_val_apply D x _, mfderiv_subtype_val_apply D x _,
    HolomorphicPullbackHarmonic.canonicalJ_restrictOpen D x u]

end MMPCheck
end
