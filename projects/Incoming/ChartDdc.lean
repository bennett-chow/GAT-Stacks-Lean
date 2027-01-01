/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of compactly supported current tests.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDdcBound
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullbackSmooth
import RicciFlow.Analysis.Complex.ManifoldDc

/-! # The complex Hessian in a holomorphic chart

Agreement on the open chart target suffices to identify both
derivatives and both actions of the complex structure there.
-/

noncomputable section
open Set Filter Bundle IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {m : ℕ} {c : OpenPartialHomeomorph V E}
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "IC" => 𝓘(ℂ, E)

private theorem chart_match_d (hc : c ∈ maximalAtlas IC ∞ V)
    {σ : Form E V m} {τ : Form E E m} (h : ∀ z ∈ c.target, chartPullback c σ z = τ z) :
    ∀ z ∈ c.target, chartPullback c (exteriorDerivative σ) z = exteriorDerivative τ z := by
  intro z hz
  have hr := ComplexManifold.maximalAtlas_real hc
  have he := contMDiffOn_of_mem_maximalAtlas hr
  have hes := contMDiffOn_symm_of_mem_maximalAtlas hr
  have hl : chartPullback c σ =ᶠ[𝓝 z] (fun y => (τ y : E [⋀^Fin m]→L[ℝ] ℝ)) :=
    (c.open_target.eventually_mem hz).mono h
  exact (chartPullback_exteriorDerivative c he hes σ hz).trans
    (hl.extDeriv_eq.trans (exteriorDerivative_modelSpace τ z).symm)

private theorem chart_match_J (hc : c ∈ maximalAtlas IC ∞ V)
    {σ : Form E V m} {τ : Form E E m} (h : ∀ z ∈ c.target, chartPullback c σ z = τ z) :
    ∀ z ∈ c.target, chartPullback c (jPullback jPullbackSmooth σ) z =
      jPullback jPullbackSmooth τ z := by
  intro z hz
  refine (chartPullback_jPullback jPullbackSmooth hc σ hz).trans ?_
  rw [h z hz]
  ext v
  apply congrArg (τ z)
  funext i
  exact (canonicalJ_isComplexI (E := E) (M := E) z (v i)).symm

/-- A test with the prescribed chart pullback has the prescribed pullback
of its ddᶜ on that same open set. -/
theorem test_ddc_in_chart (hc : c ∈ maximalAtlas IC ∞ V)
    {σ : Form E V m} {τ : Form E E m} (h : ∀ z ∈ c.target, chartPullback c σ z = τ z) :
    ∀ z ∈ c.target, chartPullback c (formDdc jPullbackSmooth σ) z =
      formDdc jPullbackSmooth τ z := by
  unfold formDdc
  apply chart_match_d hc
  intro z hz
  unfold formDc
  exact (chartPullback_smul c _ _ z).trans
    (congrArg (((-1 : ℝ) ^ (m + 1) / 2) • ·)
      (chart_match_J hc (chart_match_d hc (chart_match_J hc h)) z hz))

end MMPCheck
end
