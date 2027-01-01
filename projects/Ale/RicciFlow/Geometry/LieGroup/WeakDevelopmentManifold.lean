/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakDevelopmentAt
import RicciFlow.Geometry.LieGroup.GlobalDevelopment
import RicciFlow.Geometry.LieGroup.TrivializedDifferentialComp
import RicciFlow.Geometry.Manifold.OneFormCoordinates

/-! # Actual weak MC development on manifold domains

The weak hypotheses are imposed on the actual inverse-chart pullbacks of the
one-form. Ordinary local weak development and the inverse-chart differential
identity produce genuine manifold-valued local maps; global continuation then
produces the unique normalized C¹ map on a simply connected source.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold MeasureTheory Set Metric
open scoped Manifold ContDiff Topology
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [I.Boundaryless]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]

/-- A continuous weak MC equation on the actual inverse-chart coefficient form
produces an actual normalized C¹ developing map near the source point. -/
theorem exists_C1_local_development_of_weak_in_chart
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (hc : c 0 = 1)
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (p : N)
    (homega : ContinuousOn (oneFormInExtChart omega p) (extChartAt J p).target)
    (hweak : HasWeakMaurerCartanEquationOn (I := I) (G := G)
      (oneFormInExtChart omega p) (extChartAt J p).target μ) :
    ∃ U : Set N, IsOpen U ∧ p ∈ U ∧ ∃ f : N → G,
      ContMDiffOn J I 1 f U ∧ f p = 1 ∧ ∀ x ∈ U,
        leftTrivializedDifferential (I := I) (J := J) f x = omega x := by
  let e := extChartAt J p
  obtain ⟨r, hr, hrU, f, hf, hfp, hdf⟩ :=
    exists_C1_local_development_of_weak_at c hc (isOpen_extChartAt_target p)
      (mem_extChartAt_target p) homega hweak
  let U := e.source ∩ e ⁻¹' ball (e p) r
  have hU : IsOpen U := isOpen_extChartAt_preimage' p isOpen_ball
  have hp : p ∈ U := ⟨mem_extChartAt_source p, mem_ball_self hr⟩
  have he : ContMDiffOn J 𝓘(ℝ, P) 1 e U :=
    contMDiffOn_extChartAt.mono (fun x hx => by simpa only [e, extChartAt_source] using hx.1)
  refine ⟨U, hU, hp, f ∘ e, hf.comp he (fun _ hx => hx.2), hfp, ?_⟩
  intro x hx
  have hfe := (hf.contMDiffAt (isOpen_ball.mem_nhds hx.2)).mdifferentiableAt (by simp)
  have hex := (he.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [leftTrivializedDifferential_comp hfe hex]
  ext v
  have hdv := congrArg (fun A : P →L[ℝ] E => A (mfderiv J 𝓘(ℝ, P) e x v))
    (hdf _ hx.2)
  exact hdv.trans (congrArg (fun A : TangentSpace J x →L[ℝ] GroupLieAlgebra I G => A v)
    (oneFormInExtChart_comp_mfderiv omega p hx.1))

/-- A chartwise continuous weak MC one-form on a simply connected manifold has
one unique normalized global C¹ development. All local maps and global continuation
are produced. Metric completeness and higher Sobolev regularity are separate. -/
theorem existsUnique_C1_global_development_of_weak_in_charts
    [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (hc : c 0 = 1)
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)
    (homega : ∀ p, ContinuousOn (oneFormInExtChart omega p) (extChartAt J p).target)
    (hweak : ∀ p, HasWeakMaurerCartanEquationOn (I := I) (G := G)
      (oneFormInExtChart omega p) (extChartAt J p).target μ) (p : N) (g₀ : G) :
    ∃! F : N → G, ContMDiff J I 1 F ∧ F p = g₀ ∧
      ∀ x, leftTrivializedDifferential (I := I) (J := J) F x = omega x := by
  apply existsUnique_C1_global_development_of_local omega _ p g₀
  intro x
  obtain ⟨U, hU, hxU, f, hf, _, hdf⟩ :=
    exists_C1_local_development_of_weak_in_chart c hc omega x (homega x) (hweak x)
  exact ⟨U, hU, hxU, f, hf, hdf⟩

end LieGroup
