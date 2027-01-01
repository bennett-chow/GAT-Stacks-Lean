/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.ConjugateHeatLocalIsometry
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesConjugateExamples
import RicciFlow.Bamler.MetricFlow.ShrinkingSolitonPotential
import RicciFlow.Bamler.MetricFlow.ShrinkingSolitonRoundSphere

/-!
# Non-vacuity of the conjugate heat transfer along local isometries

Instances of `RicciFlow.Geometry.Operator.ConjugateHeatLocalIsometry`.

* **A non-identity isometry.** On the static flat plane (`planeFlow`, with the non-constant
  solution `v(t, y) = y₀ / 4`, `isConjugateHeatOn_linearSolution`), the translation
  `τ_a(y) = y + a` is an isometric diffeomorphism.
  `isConjugateHeatOn_linearSolution_comp_translate`: the global transfer gives the solution
  `y ↦ (y + a)₀ / 4`, which differs from `v` for `a = e₀` (`linearSolution_comp_translate_ne`).
  `isConjugateHeatOn_comp_translate_iff`: the two-sided global form, for every `w`.
* **A genuine Ricci flow.** The shrinking round sphere `g_t = |t| g₀` on `(-∞, 0)`
  (`isRicciFlowOn_flow`) has nonzero trace term `-2 R_{g_t}`, and its soliton density solves the
  conjugate heat equation (`isConjugateHeatOn_shrinkerDensity`). With `χ = id` on an open set,
  the Ricci flow form `IsConjugateHeatOn.isConjugateHeatWithin_comp` applies, with no
  differentiability hypothesis (`isConjugateHeatWithin_density_comp_id`); the locality theorem
  then reassembles `IsConjugateHeatOn` from the transferred pieces after `congr`, the pattern of
  the flow-box application (`isConjugateHeatOn_density_of_locally`).
-/

open Set Filter
open DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry.ConjugateHeatLocalIsometryExamples

section Plane

open Bamler.StdParabolic.FlatPlane

/-- The translation `y ↦ y + a` of the plane, a smooth diffeomorphism. -/
def translate (a : Plane) : Plane ≃ₘ⟮𝓡 2, 𝓡 2⟯ Plane where
  toEquiv := Equiv.addRight a
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

theorem translate_apply (a y : Plane) : translate a y = y + a :=
  rfl

/-- The differential of a translation is the identity. -/
theorem mfderiv_translate (a y : Plane) (v : TangentSpace (𝓡 2) y) :
    mfderiv (𝓡 2) (𝓡 2) (translate a) y v = v := by
  have h : ⇑(translate a) = fun x => x + a := rfl
  rw [h, mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rfl

/-- Translations are isometries of the static flat plane. -/
theorem planeFlow_inner_translate (a : Plane) (r : ℝ) (y : Plane)
    (v₁ v₂ : TangentSpace (𝓡 2) y) :
    (planeFlow.base.metric r).inner (translate a y) (mfderiv (𝓡 2) (𝓡 2) (translate a) y v₁)
      (mfderiv (𝓡 2) (𝓡 2) (translate a) y v₂) = (planeFlow.base.metric r).inner y v₁ v₂ := by
  rw [planeFlow_metric, euclideanMetric_inner, euclideanMetric_inner, mfderiv_translate,
    mfderiv_translate]
  rfl

/-- The static metric is differentiable in time. -/
theorem differentiableAt_planeFlow_inner (t : ℝ) (y : Plane) (v₁ v₂ : TangentSpace (𝓡 2) y) :
    DifferentiableAt ℝ (fun s => (planeFlow.base.metric s).inner y v₁ v₂) t := by
  simp only [planeFlow_metric]
  exact differentiableAt_const _

/-- **Global transfer along a translation**: `y ↦ (y + a)₀ / 4` solves the conjugate heat
equation of the static flat plane. -/
theorem isConjugateHeatOn_linearSolution_comp_translate (a : Plane) (c d : ℝ) :
    IsConjugateHeatOn planeFlow.base.metric c d (fun t => linearSolution t ∘ translate a) :=
  (isConjugateHeatOn_linearSolution c d).comp_isLocalDiffeomorph (translate a).isLocalDiffeomorph
    (fun r _ y v₁ v₂ => planeFlow_inner_translate a r y v₁ v₂)
    (fun t _ y v₁ v₂ => differentiableAt_planeFlow_inner t y v₁ v₂)

/-- The transferred solution is not the original one: translation by `e₀` moves it. -/
theorem linearSolution_comp_translate_ne (t : ℝ) :
    linearSolution t ∘ translate (EuclideanSpace.single 0 1) ≠ linearSolution t := by
  intro h
  have h0 := congrFun h 0
  simp [translate_apply, linearSolution, coord] at h0

/-- **The two-sided global form along a translation**, for every `w`. -/
theorem isConjugateHeatOn_comp_translate_iff (a : Plane) (c d : ℝ) (w : ℝ → Plane → ℝ) :
    IsConjugateHeatOn planeFlow.base.metric c d (fun t => w t ∘ translate a) ↔
      IsConjugateHeatOn planeFlow.base.metric c d w :=
  isConjugateHeatOn_comp_iff (translate a).isLocalDiffeomorph (translate a).surjective
    (fun r _ y v₁ v₂ => planeFlow_inner_translate a r y v₁ v₂)
    (fun t _ y v₁ v₂ => differentiableAt_planeFlow_inner t y v₁ v₂)

/-- The converse direction recovers the original solution from the translated one. -/
example (a : Plane) (c d : ℝ) : IsConjugateHeatOn planeFlow.base.metric c d linearSolution :=
  (isConjugateHeatOn_comp_translate_iff a c d linearSolution).1
    (isConjugateHeatOn_linearSolution_comp_translate a c d)

end Plane

section Sphere

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- The soliton density `(4π|t|)^{-1} e^{-f_t}` of the shrinking round sphere. -/
abbrev density : ℝ → S2 → ℝ :=
  shrinkerDensity metric potential gradientRicciSoliton_metric_potential

/-- The identity of the sphere is a local diffeomorphism. -/
theorem isLocalDiffeomorph_id_S2 : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (id : S2 → S2) :=
  (Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph

/-- The identity is an isometry of every slice. -/
theorem flow_inner_id (r : ℝ) (y : S2) (v₁ v₂ : TangentSpace (𝓡 2) y) :
    (flow r).inner (id y) (mfderiv (𝓡 2) (𝓡 2) id y v₁) (mfderiv (𝓡 2) (𝓡 2) id y v₂) =
      (flow r).inner y v₁ v₂ := by
  rw [mfderiv_id]
  rfl

/-- **The Ricci flow form on the shrinking round sphere**: the pullback of the soliton density
along `χ = id` on an open set solves the conjugate heat equation there, with no
time-differentiability hypothesis. -/
theorem isConjugateHeatWithin_density_comp_id {c d : ℝ} (hd : d < 0) {U : Set S2}
    (hU : IsOpen U) : IsConjugateHeatWithin flow c d U (fun t => density t ∘ id) :=
  (isConjugateHeatOn_shrinkerDensity metric potential gradientRicciSoliton_metric_potential hd)
    |>.isConjugateHeatWithin_comp isRicciFlowOn_flow (fun _ hr => hr.2.trans hd) hU
      (isLocalDiffeomorph_id_S2.isLocalDiffeomorphOn U) fun r _ y _ v₁ v₂ => flow_inner_id r y v₁ v₂

/-- **Transfer, congruence and locality together**, the pattern of the flow-box application:
the local pullbacks, rewritten by `congr`, reassemble into a global classical solution. -/
theorem isConjugateHeatOn_density_of_locally {c d : ℝ} (hd : d < 0) :
    IsConjugateHeatOn flow c d density :=
  isConjugateHeatOn_iff_locally.2 fun _ _ _ =>
    ⟨c, d, univ, self_mem_nhdsWithin, univ_mem,
      (isConjugateHeatWithin_density_comp_id hd isOpen_univ).congr isOpen_univ
        fun _ _ _ _ => rfl⟩

/-- The two-sided Ricci flow form along `χ = id` on an open set. -/
example {c d : ℝ} (hd : d < 0) {U : Set S2} (hU : IsOpen U) :
    IsConjugateHeatWithin flow c d (id '' U) density :=
  (isConjugateHeatWithin_comp_iff_of_isRicciFlowOn isRicciFlowOn_flow
    (fun _ hr => hr.2.trans hd) hU (isLocalDiffeomorph_id_S2.isLocalDiffeomorphOn U)
    (fun r _ y _ v₁ v₂ => flow_inner_id r y v₁ v₂)).1 (isConjugateHeatWithin_density_comp_id hd hU)

end Sphere

end RicciFlow.Geometry.ConjugateHeatLocalIsometryExamples
