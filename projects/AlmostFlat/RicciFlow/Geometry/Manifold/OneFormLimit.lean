/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OneFormCoordinates
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Intrinsic convergence and symmetry from actual one-form chart limits

Composing with the fixed chart differential recovers the actual intrinsic
one-form. Consequently chartwise convergence preserves an exact transformation
law for the same limiting one-form, without differentiating that limit.
-/

noncomputable section
open Filter Set
open scoped Manifold Topology
namespace Manifold
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [J.Boundaryless] [IsManifold J 1 N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι}

/-- Actual locally uniform chart convergence implies pointwise operator-norm
convergence of the intrinsic one-form on each actual tangent fiber. -/
theorem tendsto_oneForm_of_chartwise_limit
    (omega : ι → ∀ x : N, TangentSpace J x →L[ℝ] E)
    (omegaL : ∀ x : N, TangentSpace J x →L[ℝ] E)
    (hcharts : ∀ p, TendstoLocallyUniformlyOn (fun n => oneFormInExtChart (omega n) p)
      (oneFormInExtChart omegaL p) l (extChartAt J p).target) (x : N) :
    Tendsto (fun n => omega n x) l (𝓝 (omegaL x)) := by
  have hx : x ∈ (extChartAt J x).source := mem_extChartAt_source x
  have h := (hcharts x).tendsto_at ((extChartAt J x).map_source hx)
  have hc : Continuous (fun T : P →L[ℝ] E =>
      T.comp (mfderiv J 𝓘(ℝ, P) (extChartAt J x) x : P →L[ℝ] P)) :=
    continuous_id.clm_comp (E := P) (F := P) (G := E) continuous_const
  have hh := hc.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, oneFormInExtChart_comp_mfderiv _ x hx] using hh

omit [J.Boundaryless] [IsManifold J 1 N] in
/-- An actual one-form transformation law passes to its intrinsic pointwise
limit. Smoothness of the limiting one-form is not needed for this algebraic law. -/
theorem oneForm_transformation_of_tendsto [NeBot l]
    (omega : ι → ∀ x : N, TangentSpace J x →L[ℝ] E)
    (omegaL : ∀ x : N, TangentSpace J x →L[ℝ] E)
    (hlim : ∀ x, Tendsto (fun n => omega n x) l (𝓝 (omegaL x)))
    (f : N → N) (A : E →L[ℝ] E)
    (hact : ∀ n x, (omega n (f x)).comp (mfderiv J J f x) = A.comp (omega n x)) :
    ∀ x, (omegaL (f x)).comp (mfderiv J J f x) = A.comp (omegaL x) := by
  intro x
  have hc : Continuous (fun T : P →L[ℝ] E => T.comp (mfderiv J J f x : P →L[ℝ] P)) :=
    continuous_id.clm_comp (E := P) (F := P) (G := E) continuous_const
  have hd : Continuous (fun T : P →L[ℝ] E => A.comp T) :=
    continuous_const.clm_comp continuous_id
  have hleft := hc.continuousAt.tendsto.comp (hlim (f x))
  have hright := hd.continuousAt.tendsto.comp (hlim x)
  change Tendsto (fun n => (omega n (f x)).comp (mfderiv J J f x)) l _ at hleft
  change Tendsto (fun n => A.comp (omega n x)) l _ at hright
  have he : (fun n => (omega n (f x)).comp (mfderiv J J f x)) =
      (fun n => A.comp (omega n x)) := funext (fun n => hact n x)
  rw [he] at hleft
  exact tendsto_nhds_unique hleft hright

end Manifold
