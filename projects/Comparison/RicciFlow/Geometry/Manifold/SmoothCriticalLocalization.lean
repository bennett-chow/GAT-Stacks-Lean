/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Normed.Group.CompactFamilySeparation
import RicciFlow.Geometry.Operator.Gradient.SmoothTopology
import RicciFlow.Geometry.Manifold.SmoothCriticalPersistence

/-! # Actual critical-point localization on a compact manifold region

The search region may cross arbitrarily many charts. Its compactness and the
original smooth-function topology produce an intrinsic positive gradient-square
margin outside the local branch neighborhood. No perturbed noncriticality is
assumed. The local quadratic deficit remains in the fixed base chart.
-/
noncomputable section
open Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace SmoothMapTopology
variable {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace P]

/-- Base noncriticality on a compact locus gives a common positive lower bound
on the actual squared metric-gradient norm for all nearby parameters. The
metric is fixed, the parameter space is arbitrary, and the locus may be empty. -/
theorem exists_uniform_gradient_margin_on_compact
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hf : Continuous f)
    {K : Set M} (hK : IsCompact K) (p₀ : P)
    (hne : ∀ x ∈ K, mvfderiv 𝓘(ℝ, E) (f p₀) x ≠ 0) :
    ∃ δ > 0, ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
      ∀ p ∈ U, ∀ x ∈ K, δ ≤ normGradSqFun q (f p) x := by
  have hG := continuous_normGradSqFun_of_continuous q hf
  have hne' (x : M) (hx : x ∈ K) : normGradSqFun q (f p₀) x ≠ 0 := by
    intro hz
    apply hne x hx
    exact normGradSqFun_eq_zero_iff.mp hz
  obtain ⟨δ, hδ, U, hU, hp, hbound⟩ := hK.exists_uniform_norm_lower_bound
    (fun p x => normGradSqFun q (f p) x) isOpen_univ (subset_univ K)
    hG.continuousOn hne'
  refine ⟨δ, hδ, U, hU, hp, fun p hp x hx => ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (normGradSqFun_nonneg q (f p) x)] using
    hbound p hp x hx

variable [T2Space M]

/-- A unique base critical point in a compact search region persists as its
only critical point for nearby smooth functions. Strict negativity of the actual
base intrinsic Hessian supplies local strict maxima and a fixed-chart quadratic
deficit; an intrinsic gradient-square margin excludes extra critical points
throughout the rest of the compact region. This is not a global maximum claim. -/
theorem exists_continuous_maximum_family_on_compact
    (f : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hf : Continuous f)
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p₀ : P)
    {K : Set M} (hK : IsCompact K) {x₀ : M} (hx₀ : x₀ ∈ interior K)
    (hcrit : mvfderiv 𝓘(ℝ, E) (f p₀) x₀ = 0)
    (honly : ∀ x ∈ K, mvfderiv 𝓘(ℝ, E) (f p₀) x = 0 → x = x₀)
    (hneg : ∀ v : TangentSpace 𝓘(ℝ, E) x₀, v ≠ 0 →
      abstractHessian q (f p₀) x₀ v v < 0) :
    ∃ μ > 0, ∃ δ > 0, ∃ U : Set P, ∃ W : Set M,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ x₀ ∈ W ∧ W ⊆ interior K ∧
      W ⊆ (chartAt E x₀).source ∧ ∃ c : P → M,
        ContinuousOn c U ∧ c p₀ = x₀ ∧
        (∀ p ∈ U, c p ∈ W ∧ mvfderiv 𝓘(ℝ, E) (f p) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ K, mvfderiv 𝓘(ℝ, E) (f p) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ K \ W, δ ≤ normGradSqFun q (f p) x) ∧
        (∀ p ∈ U, ∀ x ∈ W, f p x ≤ f p (c p) - μ *
          ‖extChartAt 𝓘(ℝ, E) x₀ x - extChartAt 𝓘(ℝ, E) x₀ (c p)‖ ^ 2) ∧
        (∀ p ∈ U, IsLocalMax (f p) (c p) ∧
          ∀ᶠ x in 𝓝[≠] (c p), f p x < f p (c p)) := by
  obtain ⟨μ, hμ, U₁, W₁, hU₁, hp₁, hW₁, hx₁, hWchart, c, hc, hc₀,
      hcs, hu, hdef, hmax⟩ := exists_continuous_maximum_family f hf q p₀ x₀ hcrit hneg
  let W := W₁ ∩ interior K
  have hW : IsOpen W := hW₁.inter isOpen_interior
  have hxW : x₀ ∈ W := ⟨hx₁, hx₀⟩
  let U₂ := U₁ ∩ c ⁻¹' W
  have hU₂ : IsOpen U₂ := hc.isOpen_inter_preimage hU₁ hW
  have hp₂ : p₀ ∈ U₂ := ⟨hp₁, by simpa only [mem_preimage, hc₀] using hxW⟩
  have hne (x : M) (hx : x ∈ K \ W) : mvfderiv 𝓘(ℝ, E) (f p₀) x ≠ 0 := by
    intro hz
    exact hx.2 (honly x hx.1 hz ▸ hxW)
  obtain ⟨δ, hδ, U₃, hU₃, hp₃, hgap⟩ :=
    exists_uniform_gradient_margin_on_compact q hf (hK.diff hW) p₀ hne
  refine ⟨μ, hμ, δ, hδ, U₂ ∩ U₃, W, hU₂.inter hU₃, ⟨hp₂, hp₃⟩,
    hW, hxW, inter_subset_right, inter_subset_left.trans hWchart,
    c, hc.mono (inter_subset_left.trans inter_subset_left), hc₀,
    fun p hp => ⟨hp.1.2, (hcs p hp.1.1).2⟩, ?_,
    fun p hp => hgap p hp.2,
    fun p hp x hx => hdef p hp.1.1 x hx.1, fun p hp => hmax p hp.1.1⟩
  intro p hp x hx hz
  by_cases hxW' : x ∈ W
  · exact hu p hp.1.1 x hxW'.1 hz
  · have h := hgap p hp.2 x ⟨hx, hxW'⟩
    have hn : normGradSqFun q (f p) x = 0 := normGradSqFun_eq_zero_iff.mpr hz
    rw [hn] at h
    exact (not_le_of_gt hδ h).elim

end SmoothMapTopology
