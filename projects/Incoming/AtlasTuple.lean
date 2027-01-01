/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of regular coordinates.
-/
import KltFrameDensity

/-! # A regular coordinate tuple in two analytic presentations

Use precisely the same algebraic sections. Only their analytic
Jacobian changes when the tuple is composed with the identification.
-/

noncomputable section

open Set Filter Manifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {F U V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace U] [ChartedSpace F U] [TopologicalSpace V] [ChartedSpace F V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "IC" => 𝓘(ℂ, F)

variable {r : U → (Sℂ ⟶ X)}

/-- Chain rule for the determinant of the same tuple in the two tangent frames. -/
theorem atlas_tuple_det {E : Module.Basis Iₙ ℂ F} (hs : nativeDiscPointSections F
    (fun y => r y (IsLocalRing.closedPoint ℂ)) (fun y => nativeDiscPointEvaluation (r y)))
    (b : V → U) (hb : ContMDiff IC IC ∞ b) (v : V) (c : KltChart (F := F) r E (b v)) :
    ((Pi.basisFun ℂ Iₙ).det.compLinearMap
      (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) (c.ψ ∘ b) v : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E =
    ((Pi.basisFun ℂ Iₙ).det.compLinearMap
      (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ (b v) : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E *
        LinearMap.det (mfderiv IC IC b v : F →L[ℂ] F).toLinearMap := by
  have hψ : ContMDiffAt IC 𝓘(ℂ, Iₙ → ℂ) ∞ c.ψ (b v) := by
    refine contMDiffAt_pi_space.mpr fun l =>
      hs.2 c.patch (b v) c.mem (c.sections l) (fun y => c.ψ y l) ?_
    filter_upwards [c.germ] with y hy
    intro _
    exact hy.choose_spec l
  let A : F [⋀^Iₙ]→ₗ[ℂ] ℂ := (Pi.basisFun ℂ Iₙ).det.compLinearMap
    (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ (b v) : F →L[ℂ] (Iₙ → ℂ)).toLinearMap
  let T : F →ₗ[ℂ] F := (mfderiv IC IC b v : F →L[ℂ] F).toLinearMap
  have ht : A (T ∘ E) = A E * E.det (T ∘ E) := by
    simpa only [AlternatingMap.smul_apply, smul_eq_mul] using!
      DFunLike.congr_fun (A.eq_smul_basis_det E) (T ∘ E)
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one] at ht
  rw [mfderiv_comp v (hψ.mdifferentiableAt (by simp)) (hb.mdifferentiable (by simp) v)]
  exact ht

/-- The stalk, its sections and hence the rational coefficient are
unchanged. Invertibility of the analytic derivative keeps the tuple regular. -/
def atlasTuple {E : Module.Basis Iₙ ℂ F} (hs : nativeDiscPointSections F
    (fun y => r y (IsLocalRing.closedPoint ℂ)) (fun y => nativeDiscPointEvaluation (r y)))
    (b : V → U) (hb : ContMDiff IC IC ∞ b) (v : V)
    (hn : LinearMap.det (mfderiv IC IC b v : F →L[ℂ] F).toLinearMap ≠ 0)
    (c : KltChart (F := F) r E (b v)) : KltChart (F := F) (r ∘ b) E v where
  patch := c.patch
  mem := c.mem
  sections := c.sections
  ψ := c.ψ ∘ b
  germ := hb.continuous.continuousAt.eventually c.germ
  nonsingular := by
    rw [atlas_tuple_det hs b hb v c]
    exact mul_ne_zero c.nonsingular hn

end MMPCheck
end
