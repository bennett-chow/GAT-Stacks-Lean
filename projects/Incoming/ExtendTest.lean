/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted passage from chart tests to global tests of the initial current.
-/
import DifferentialGeometry.Tensor.Exterior.Descent
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent

/-! # Extension of a chart test by zero

Pull the model form back on the chart source. Its support lies in the
inverse image of a compact subset of the chart target, so the extension
agrees locally with zero at every point outside the source.
-/

noncomputable section

open Bundle Manifold IsManifold Filter Set
open DifferentialGeometry ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (chartPullback mfderiv_mfderiv_symm_apply)
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- A compactly supported model test pulls back to a smooth global form
which vanishes off the corresponding compact set. -/
theorem extend_test {c : OpenPartialHomeomorph V E} (hc : c ∈ maximalAtlas IC ∞ V)
    {m : ℕ} (τ : Form E E m) {K : Set E} (hK : IsCompact K) (hs : K ⊆ c.target)
    (hτ : VanishesOff τ K) :
    ∃ σ : Form E V m, VanishesOff σ (c.symm '' K) ∧
      ∀ x ∈ c.source, σ x = (τ (c x)).compContinuousLinearMap (mfderiv II II c x) := by
  classical
  let σ : ∀ x : V, TangentSpace II x [⋀^Fin m]→L[ℝ] ℝ := fun x =>
    if x ∈ c.source then (τ (c x)).compContinuousLinearMap (mfderiv II II c x) else 0
  have hp (x : V) (hx : x ∈ c.source) :
      σ x = (τ (c x)).compContinuousLinearMap (mfderiv II II c x) := ite_eq_left hx
  have hz (x : V) (hx : x ∉ c.symm '' K) : σ x = 0 := by
    by_cases h : x ∈ c.source
    · have hn : c x ∉ K := fun hk => hx ⟨c x, hk, c.left_inv h⟩
      rw [hp x h, hτ _ hn]
      ext v
      rfl
    exact ite_eq_right h
  have hk := hK.image_of_continuousOn (c.symm.continuousOn.mono hs)
  let pack (y : V) (b : TangentSpace II y [⋀^Fin m]→L[ℝ] ℝ) :=
    (⟨y, b⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin m) E (TangentSpace II) ℝ (Bundle.Trivial V ℝ)))
  refine ⟨⟨σ, ?_⟩, hz, hp⟩
  intro x
  by_cases hx : x ∈ c.source
  · have h := contMDiffAt_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hx
    refine (h.alternating_pullback (α := fun y => τ y)
      (τ.contMDiff (c x))).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact congrArg (pack y) (hp y hy)
  have hn : x ∉ c.symm '' K := by
    rintro ⟨z, h, rfl⟩
    exact hx (c.map_target (hs h))
  refine ((0 : Form E V m).contMDiff x).congr_of_eventuallyEq ?_
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hn] with y hy
  exact congrArg (pack y) (hz y hy)

/-- The chart expression of the extended test is the original model
form throughout the chart target. -/
theorem extend_test_chart {c : OpenPartialHomeomorph V E} (hc : c ∈ maximalAtlas IC ∞ V)
    {m : ℕ} (τ : Form E E m) {K : Set E} (hK : IsCompact K) (hs : K ⊆ c.target)
    (hτ : VanishesOff τ K) :
    ∃ σ : Form E V m, VanishesOff σ (c.symm '' K) ∧
      ∀ z ∈ c.target, chartPullback c σ z = (τ z : E [⋀^Fin m]→L[ℝ] ℝ) := by
  obtain ⟨σ, hσ, hp⟩ := extend_test hc τ hK hs hτ
  refine ⟨σ, hσ, ?_⟩
  intro z hz
  have hr := ComplexManifold.maximalAtlas_real hc
  have he := contMDiffOn_of_mem_maximalAtlas hr
  have hes := contMDiffOn_symm_of_mem_maximalAtlas hr
  let G : E → E [⋀^Fin m]→L[ℝ] ℝ := fun x : E => (τ x : E [⋀^Fin m]→L[ℝ] ℝ)
  have hG : G (c (c.symm z)) = G z := by rw [c.right_inv hz]
  rw [chartPullback, hp _ (c.map_target hz)]
  ext v
  change G (c (c.symm z)) (fun i =>
    mfderiv II II c (c.symm z) (mfderiv II II c.symm z (v i))) = G z v
  rw [hG]
  exact congrArg (G z) (funext fun i => mfderiv_mfderiv_symm_apply c he hes hz (v i))

end MMPCheck
end
