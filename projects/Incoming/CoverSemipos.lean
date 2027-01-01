/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted pullback of the ambient Levi inequality to the resolution.
-/
import AmbientCoverForm
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms

/-! # Semipositivity of an ambient Kähler form on the resolution

At a point choose a strict ambient representative from an incident patch.
Its coordinate functions pull back to holomorphic germs. The Levi form
therefore evaluates on the image of the tangent vector. It vanishes
when that image is zero and is positive otherwise.
-/

noncomputable section
open Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology
open private curve_levi from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms

namespace MMPCheck
open Projective
attribute [local instance] ComplexManifold.realIsManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {Y β ι : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]

local notation "IC" => 𝓘(ℂ, E)

/-- Pullback preserves semipositivity even where the resolution map
has a kernel on tangent vectors. -/
theorem cover_semipos {f : Y → β → ℂ} {P : KahlerCover f ι} {q : M → Y}
    {A : Form E M 2} (hq : Continuous q)
    (hh : ∀ x g, ProjectiveGerm f (q x) g → ContMDiffAt IC 𝓘(ℂ) ∞ (g ∘ q) x)
    (hA : ModelsCover P q A) : ∀ x, SemiposAt A x := by
  intro x v
  obtain ⟨i, hi⟩ := P.covers (q x)
  obtain ⟨m, C, Q, hC, hQ, he⟩ := P.strict i (q x) hi
  have hlocal : P.potential i ∘ q =ᶠ[𝓝 x] Q ∘ (C ∘ q) := by
    filter_upwards [hq.continuousAt.eventually he] with y hy
    exact hy.symm
  let c := chartAt E x
  let Z := (C ∘ q) ∘ c.symm
  have hx := mem_chart_source E x
  have hc := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) x) (c.map_source hx)
  have hZ : ContDiffAt ℂ 2 Z (c x) := by
    apply contDiffAt_pi.mpr
    intro j
    have h : ContMDiffAt IC 𝓘(ℂ) ∞ ((fun y => C y j) ∘ q) (c.symm (c x)) := by
      rw [c.left_inv hx]
      exact hh x _ (hC.1 j)
    exact (h.comp (c x) hc).contDiffAt.of_le (by simp)
  have hz : Z (c x) = C (q x) := congrArg (C ∘ q) (c.left_inv hx)
  have hp : AmbientPositive Q (Z (c x)) := by
    rw [hz]
    exact hQ.self_of_nhds
  rw [(hA.2 i x hi).2, localDdc_congr hlocal, ← curve_levi]
  change 0 ≤ nativeDiscLevi (Q ∘ Z) (c x) (v : E)
  rw [(native_disc_pullback Z Q (c x) hZ (hp.1.of_le (by simp))).2 (v : E)]
  by_cases h : fderiv ℂ Z (c x) (v : E) = 0
  · rw [h]
    simp [nativeDiscLevi]
  exact (hp.2 _ h).le

end MMPCheck
end
