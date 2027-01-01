/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.StaticHeatPDE

/-! # The static heat semigroup is a uniform approximate identity

On a compact connected boundaryless manifold, the static heat kernels depend only on the elapsed
time (`staticHeatKernel_eq_of_sub_eq`), and for continuous `f` the integrals
`∫ f dν_{x, s + τ; s}` converge to `f(x)` uniformly in `s` and `x` as `τ ↓ 0`
(`eventually_dist_integral_staticHeatKernel_lt`). `exists_pos_of_eventually_nhdsGE` turns such a
filter statement into a uniform positive window. These general facts were first proved inside
the Bamler-specific `SmoothFlowStaticTopology` (journal Theorem 3.36(D), static case).
-/

open MeasureTheory ProbabilityTheory Set Filter
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian (SmoothScalar)
open scoped Manifold ContDiff Topology

noncomputable section

/-- A filter statement on `𝓝[≥] 0` gives a uniform positive window. -/
theorem exists_pos_of_eventually_nhdsGE {P : ℝ → Prop} (h : ∀ᶠ τ in 𝓝[≥] (0 : ℝ), P τ) :
    ∃ δ > 0, ∀ τ : ℝ, 0 ≤ τ → τ < δ → P τ := by
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, hδ, fun τ hτ0 hτδ => hP ?_ hτ0⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ0]
  exact hτδ

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

/-- Static kernels depend only on the elapsed time. -/
theorem staticHeatKernel_eq_of_sub_eq (g : SmoothRiemannianMetric I M) {s t a b : ℝ}
    (h : t - s = b - a) : staticHeatKernel g s t = staticHeatKernel g a b := by
  have hiff : s < t ↔ a < b := by constructor <;> intro <;> linarith
  unfold staticHeatKernel timeKernel
  split_ifs with h1 h2 h2
  · simp only [staticHeatDensity, staticVolume, h]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- **The static heat semigroup is a uniform approximate identity.** For continuous `f` and
`ε > 0`, for all small `τ ≥ 0`, `|∫ f dν_{x, s + τ; s} - f(x)| < ε` for all `s` and `x`. -/
theorem eventually_dist_integral_staticHeatKernel_lt [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[≥] (0 : ℝ), ∀ s : ℝ, ∀ x : M,
      dist (∫ y, f y ∂staticHeatKernel g s (s + τ) x) (f x) < ε := by
  have := borelSpace_borelOf M
  obtain ⟨u, hu, -⟩ := hf.exists_contMDiff_approx I (⊤ : ℕ∞)
    (continuous_const : Continuous fun _ : M => ε / 3) (fun _ => by positivity)
  let φ : SmoothScalar g := ⟨u, u.contMDiff⟩
  have hcont := continuousOn_integral_staticHeatKernel_Icc g 0 φ 1
  obtain ⟨v, hv, hvu⟩ := isCompact_univ.mem_uniformity_of_prod
    (f := fun r x => ∫ y, φ.toFun y ∂staticHeatKernel g 0 (0 + r) x) (s := Icc (0 : ℝ) 1)
    (q := 0) (by simpa only [Function.uncurry_def] using hcont) ⟨le_rfl, zero_le_one⟩
    (Metric.dist_mem_uniformity (by positivity : 0 < ε / 3))
  rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at hv
  filter_upwards [hv] with τ hτ s x
  have hk : staticHeatKernel g s (s + τ) = staticHeatKernel g 0 (0 + τ) :=
    staticHeatKernel_eq_of_sub_eq g (by ring)
  have h0 : ∫ y, φ.toFun y ∂staticHeatKernel g 0 (0 + 0) x = u x := by
    rw [add_zero, staticHeatKernel_self, Kernel.id_apply, integral_dirac]
  have h1 : dist (∫ y, φ.toFun y ∂staticHeatKernel g 0 (0 + τ) x) (u x) < ε / 3 := by
    have h := hvu τ hτ x (mem_univ x)
    rw [← h0]
    exact h
  have hi_f := integrable_staticHeatKernel_of_continuous g s (s + τ) hf x
  have hi_u := integrable_staticHeatKernel_of_continuous g s (s + τ) u.contMDiff.continuous x
  have h2 : dist (∫ y, f y ∂staticHeatKernel g s (s + τ) x)
      (∫ y, u y ∂staticHeatKernel g s (s + τ) x) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub hi_f hi_u]
    have hb := norm_integral_le_of_norm_le_const (μ := staticHeatKernel g s (s + τ) x)
      (f := fun y => f y - u y) (C := ε / 3) (ae_of_all _ fun y => by
        rw [← dist_eq_norm, dist_comm]
        exact (hu y).le)
    simpa using hb
  have h3 : ∫ y, u y ∂staticHeatKernel g s (s + τ) x =
      ∫ y, φ.toFun y ∂staticHeatKernel g 0 (0 + τ) x := by
    rw [hk]
  have h4 : dist (u x) (f x) < ε / 3 := hu x
  have h1' : dist (∫ y, u y ∂staticHeatKernel g s (s + τ) x) (u x) < ε / 3 := by
    rw [h3]
    exact h1
  calc dist (∫ y, f y ∂staticHeatKernel g s (s + τ) x) (f x)
      ≤ dist (∫ y, f y ∂staticHeatKernel g s (s + τ) x)
          (∫ y, u y ∂staticHeatKernel g s (s + τ) x) +
        dist (∫ y, u y ∂staticHeatKernel g s (s + τ) x) (u x) + dist (u x) (f x) :=
        dist_triangle4 _ _ _ _
    _ < ε := by linarith

end RicciFlow.Analysis.Heat.SmoothKernel

end
