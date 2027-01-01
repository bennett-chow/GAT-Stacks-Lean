/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonScalarOperators
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonMovingCollar
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs

/-! # Moving shrinker-potential coordinates on the prescribed pointed model

Keep the model metric and the physical potential F composed with j literally.
All maps, inverse maps, metrics and potentials use a single LocalGradientPatch.
-/

set_option autoImplicit false

noncomputable section
open Bundle Set Filter Function DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy.LocalSoliton
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2

variable {X : Type u}

/-- The actual pointed-model chart uses M.metric and the prescribed F composed with j. -/
def pointedLocalSolitonChart
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (F : X → ℝ)
    (smF : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (F ∘ j)) :
    LocalGradientPatch M.metric ⟨F ∘ j, smF⟩ M.basepoint :=
  localGradientPatch M.metric ⟨F ∘ j, smF⟩ M.basepoint

/-- Forward conversion of the physical shrinker potential. -/
theorem pointedLocalSolitonChart_potential
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (F : X → ℝ)
    (smF : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (F ∘ j)) :
    let P := pointedLocalSolitonChart M j F smF
    ∀ t (x : P.U), P.potential t x = F (j (P.flow t x)) := by
  intro P t x
  rfl

/-- Inverse conversion uses the inverse of that same flow, on its actual chart image. -/
theorem pointedLocalSolitonChart_potential_inverse
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (F : X → ℝ)
    (smF : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (F ∘ j)) :
    let P := pointedLocalSolitonChart M j F smF
    ∀ t q (hq : (P.flow t).symm q ∈ P.U),
      P.potential t ⟨(P.flow t).symm q, hq⟩ = F (j q) := by
  intro P t q hq
  change F (j (P.flow t ((P.flow t).symm q))) = F (j q)
  rw [(P.flow t).apply_symm_apply]

/-- The supplied physical unit tensor gives the transported tensor on the same chart. -/
theorem pointedLocalSolitonChart_soliton
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (F : X → ℝ)
    (smF : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (F ∘ j))
    (hsol : gradientRicciSoliton M.metric ⟨F ∘ j, smF⟩ 1) :
    let P := pointedLocalSolitonChart M j F smF
    ∀ t < 0, gradientRicciSoliton (P.metric t) (P.potential t) (1 / (-t)) := by
  intro P t ht
  exact P.potential_soliton hsol ht

/-- Potential evolution in the moving coordinates on the fixed physical collar. -/
theorem pointedLocalSolitonChart_potential_evolution
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (F : X → ℝ)
    (smF : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (F ∘ j)) :
    let P := pointedLocalSolitonChart M j F smF
    ∀ t ∈ Metric.ball (-1 : ℝ) P.δ, ∀ x : P.U,
      HasDerivAt (fun s => P.potential s x)
        (normGradSqFun (P.metric t) (P.potential t) x) t := by
  intro P t ht x
  exact P.potential_hasDerivAt ht x

end RicciFlow.VolumeDichotomy.LocalSoliton
