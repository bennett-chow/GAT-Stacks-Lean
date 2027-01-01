/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.HeatLocalIsometry
import RicciFlow.Geometry.Operator.ConjugateHeatLocalIsometryExamples

/-!
# Non-vacuity of the heat transfer along local isometries

Instances of `RicciFlow.Geometry.Operator.HeatLocalIsometry`, for Bamler, *Compactness theory of
the space of super Ricci flows*, Inventiones 2023, Definition 9.11(4) and the proof of
Theorem 9.12.

## Main results

- `isHeatWithin_comp_id`: **the identity case of the transfer**. On every manifold, `χ = id` on
  an open set `V` satisfies all hypotheses of `IsHeatWithin.comp`.
- `isHeatOn_linearSolution`: on the static flat plane (`planeFlow`), the non-constant function
  `v(t, y) = y₀ / 4` solves the heat equation on every `[c, d]`.
- `isHeatOn_linearSolution_comp_translate`: **a non-identity isometry**. The global transfer
  along the translation `τ_a(y) = y + a` gives the solution `y ↦ (y + a)₀ / 4`, which differs from
  `v` for `a = e₀` (`linearSolution_comp_translate_ne`).
- `isHeatOn_comp_translate_iff`: the two-sided global form along a translation, for every `w`.
- `isHeatOn_linearSolution_of_locally`: transfer, congruence and locality together, the pattern
  of the flow-box application (`Bamler.MetricFlow.flowBox_heat`).
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Geometry.ConjugateHeatLocalIsometryExamples
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry.HeatLocalIsometryExamples

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

/-- **The identity case of the transfer**: `χ = id` on an open set `V` meets every hypothesis of
`IsHeatWithin.comp`, which returns the solution itself. -/
theorem isHeatWithin_comp_id {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ} {V : Set M}
    {v : ℝ → M → ℝ} (hv : IsHeatWithin g c d V v) (hV : IsOpen V) :
    IsHeatWithin g c d V (fun t => v t ∘ id) :=
  hv.comp hV hV ((Diffeomorph.refl I M ∞).isLocalDiffeomorph.isLocalDiffeomorphOn V)
    (mapsTo_id V) fun r _ a _ v₁ v₂ => by
      rw [mfderiv_id]
      rfl

end Identity

section Plane

open Bamler.StdParabolic.FlatPlane

/-- `v(t, y) = y₀ / 4` solves the heat equation of the static flat plane on every `[c, d]`: it
is constant in time and its Laplacian vanishes. -/
theorem isHeatOn_linearSolution {c d : ℝ} (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily planeFlow.base.metric)
      linearSolution := by
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × Plane => linearSolution q.1 q.2 :=
    contDiff_linearSolution.contMDiff.comp contMDiff_snd
  refine (isHeatWithin_univ_iff hcd).1 ⟨hsm.contMDiffOn, hsm.continuous.continuousOn,
    fun _ _ => contDiff_linearSolution.contMDiff.contMDiffOn, fun t _ x _ => ?_⟩
  rw [sliceLaplacian, laplacian_linearSolution]
  exact hasDerivAt_const t ((1 / 4 : ℝ) * coord x)

/-- **Global transfer along a translation**: `y ↦ (y + a)₀ / 4` solves the heat equation of the
static flat plane. -/
theorem isHeatOn_linearSolution_comp_translate (a : Plane) {c d : ℝ} (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily planeFlow.base.metric)
      (fun t => linearSolution t ∘ ConjugateHeatLocalIsometryExamples.translate a) :=
  IsHeatOn.comp_isLocalDiffeomorph (isHeatOn_linearSolution hcd)
    (ConjugateHeatLocalIsometryExamples.translate a).isLocalDiffeomorph
    fun r _ y v₁ v₂ => planeFlow_inner_translate a r y v₁ v₂

/-- **The two-sided global form along a translation**, for every `w`. -/
theorem isHeatOn_comp_translate_iff (a : Plane) {c d : ℝ} (hcd : c ≤ d) (w : ℝ → Plane → ℝ) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily planeFlow.base.metric)
        (fun t => w t ∘ ConjugateHeatLocalIsometryExamples.translate a) ↔
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily planeFlow.base.metric) w :=
  isHeatOn_comp_iff hcd (ConjugateHeatLocalIsometryExamples.translate a).isLocalDiffeomorph
    (ConjugateHeatLocalIsometryExamples.translate a).surjective
    fun r _ y v₁ v₂ => planeFlow_inner_translate a r y v₁ v₂

/-- The converse direction recovers the original solution from the translated one. -/
example (a : Plane) {c d : ℝ} (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily planeFlow.base.metric)
      linearSolution :=
  (isHeatOn_comp_translate_iff a hcd linearSolution).1
    (isHeatOn_linearSolution_comp_translate a hcd)

/-- **Transfer, congruence and locality together**, the pattern of the flow-box application:
the local pullbacks along the identity, rewritten by `congr`, reassemble into a global classical
solution. -/
theorem isHeatOn_linearSolution_of_locally {c d : ℝ} (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily planeFlow.base.metric)
      linearSolution :=
  (isHeatOn_iff_locally hcd).2 fun _ _ _ =>
    ⟨c, d, univ, self_mem_nhdsWithin, univ_mem,
      (isHeatWithin_comp_id (IsHeatOn.isHeatWithin (isHeatOn_linearSolution hcd) univ)
        isOpen_univ).congr isOpen_univ fun _ _ _ _ => rfl⟩

end Plane

end RicciFlow.Geometry.HeatLocalIsometryExamples
