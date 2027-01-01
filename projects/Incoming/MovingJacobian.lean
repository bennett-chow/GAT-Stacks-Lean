/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison using Peng Lu's coframe and chart-center lemmas.
-/
import KltFrameDensity
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcoframe

/-! # The holomorphic Jacobian in one fixed chart

In the chart at v we differentiate the fixed coordinate tuple composed
with the inverse chart. Its determinant at nearby points includes the
inverse-chart factor, which is one at the center.
-/

noncomputable section

open Set Filter Manifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

open private coframe_chart from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcoframe
open private frame_center from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointwedge

namespace MMPCheck

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "IC" => 𝓘(ℂ, F)

/-- The determinant in the fixed chart is holomorphic at the center.
The chain rule compares it with the determinant in each moving tangent basis. -/
theorem moving_jacobian {r : V → (Sℂ ⟶ X)} {E : Module.Basis Iₙ ℂ F} {v : V}
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y))) (c : KltChart r E v) :
    let b := chartAt F v
    let z := b v
    let J := fun w => ((Pi.basisFun ℂ Iₙ).det.compLinearMap
      (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ w : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E
    ∃ Jb : F → ℂ, ContDiffAt ℂ ∞ Jb z ∧ Jb z = J v ∧
      ∀ᶠ y in 𝓝 z, Jb y ≠ 0 ∧
        Jb y = J (b.symm y) * LinearMap.det (mfderiv IC IC b.symm y : F →L[ℂ] F).toLinearMap := by
  intro b z J
  have hψ : ∀ᶠ w in 𝓝 v, ContMDiffAt IC 𝓘(ℂ, Iₙ → ℂ) ∞ c.ψ w := by
    filter_upwards [c.germ.eventually_nhds] with w hw
    refine contMDiffAt_pi_space.mpr fun l => hs.2 c.patch w
      hw.self_of_nhds.choose (c.sections l) (fun y => c.ψ y l) ?_
    filter_upwards [hw] with y hy
    intro _
    exact hy.choose_spec l
  let B := fun w => (Pi.basisFun ℂ Iₙ).det.compLinearMap
    (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ w : F →L[ℂ] (Iₙ → ℂ)).toLinearMap
  let R := fun y => (mfderiv IC IC b.symm y : F →L[ℂ] F)
  let Jb := fun y => B (b.symm y) (R y ∘ E)
  have hj : ContDiffAt ℂ ∞ Jb z := (coframe_chart E c.ψ v hψ).2.self_of_nhds
  have he : Jb z = J v := by
    have hR : R z = ContinuousLinearMap.id ℂ F := frame_center v
    unfold Jb
    rw [hR, show b.symm z = v from b.left_inv (mem_chart_source F v)]
    rfl
  have hn : Jb z ≠ 0 := fun h => c.nonsingular (he.symm.trans h)
  refine ⟨Jb, hj, he, ?_⟩
  filter_upwards [hj.continuousAt.eventually_ne hn] with y hy
  refine ⟨hy, ?_⟩
  let A : F [⋀^Iₙ]→ₗ[ℂ] ℂ := B (b.symm y)
  let T : F →ₗ[ℂ] F := (R y).toLinearMap
  have ht : A (T ∘ E) = A E * E.det (T ∘ E) := by
    simpa only [AlternatingMap.smul_apply, smul_eq_mul] using
      DFunLike.congr_fun (A.eq_smul_basis_det E) (T ∘ E)
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one] at ht
  exact ht

end MMPCheck
end
