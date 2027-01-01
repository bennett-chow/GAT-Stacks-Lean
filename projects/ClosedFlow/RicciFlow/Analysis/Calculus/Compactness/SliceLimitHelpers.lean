/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Generic helpers for restricting smooth convergence and identifying limit densities

* `mapCPConvergenceOn_of_shift`, `MapCPConvergenceOn.shift`: dropping a finite prefix.
* `mapCPConvergenceOn_congr_limit`: `C^p` convergence on `K` only sees the limit near `K`.
* `continuousOn_of_mapCPConvergenceOn_zero`, `continuousOn_of_mapCInfConvergenceOnCompacts`:
  locally uniform limits of continuous maps are continuous.
* `ofReal_eqOn_of_withDensity_eq`: two densities of one measure that are continuous on an open
  set `U` agree on `U` (after `ENNReal.ofReal`), for an open-positive σ-finite measure.
* `KernelSmoothOn.contMDiffOn_earlier`: the kernel is jointly smooth in the earlier
  space-time variable at a fixed later point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Calculus.Compactness

open DifferentialGeometry.CheegerGromovCompactness

section Conv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `C^p` convergence of a tail gives `C^p` convergence of the sequence. -/
theorem mapCPConvergenceOn_of_shift {K : Set E} {p : ℕ} {Φ : ℕ → E → F} {Φ₀ : E → F} (N : ℕ)
    (h : MapCPConvergenceOn K p (fun k => Φ (k + N)) Φ₀) : MapCPConvergenceOn K p Φ Φ₀ := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  refine ⟨k0 + N, fun k hk r hr x hx => ?_⟩
  have h1 := hk0 (k - N) (by omega) r hr x hx
  simp only at h1
  rwa [Nat.sub_add_cancel (by omega : N ≤ k)] at h1

/-- `C^p` convergence of a sequence gives `C^p` convergence of each tail. -/
theorem MapCPConvergenceOn.shift {K : Set E} {p : ℕ} {Φ : ℕ → E → F} {Φ₀ : E → F}
    (h : MapCPConvergenceOn K p Φ Φ₀) (N : ℕ) :
    MapCPConvergenceOn K p (fun k => Φ (k + N)) Φ₀ := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  exact ⟨k0, fun k hk => hk0 (k + N) (by omega)⟩

/-- `C^p` convergence on `K` depends on the limit only on an open neighbourhood of `K`. -/
theorem mapCPConvergenceOn_congr_limit {K O : Set E} (hO : IsOpen O) (hKO : K ⊆ O) {p : ℕ}
    {Φ : ℕ → E → F} {Φ₀ Ψ₀ : E → F} (heq : EqOn Φ₀ Ψ₀ O) (h : MapCPConvergenceOn K p Φ Φ₀) :
    MapCPConvergenceOn K p Φ Ψ₀ := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have h1 : (fun y => Φ k y - Ψ₀ y) =ᶠ[𝓝 x] (fun y => Φ k y - Φ₀ y) := by
    filter_upwards [hO.mem_nhds (hKO hx)] with y hy
    rw [heq hy]
  have h2 := hk0 k hk r hr x hx
  simp only [mapDerivNorm] at h2 ⊢
  rwa [(h1.iteratedFDeriv ℝ r).eq_of_nhds]

/-- A `C⁰` limit of eventually continuous maps is continuous. -/
theorem continuousOn_of_mapCPConvergenceOn_zero {K : Set E} {Φ : ℕ → E → F} {Φ₀ : E → F}
    (h : MapCPConvergenceOn K 0 Φ Φ₀) (hc : ∀ᶠ k in atTop, ContinuousOn (Φ k) K) :
    ContinuousOn Φ₀ K := by
  refine TendstoUniformlyOn.continuousOn ?_ hc.frequently
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k0, hk0⟩ := h (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop k0] with k hk x hx
  have h2 := hk0 k hk 0 le_rfl x hx
  simp only [mapDerivNorm, norm_iteratedFDeriv_zero] at h2
  rw [dist_eq_norm, norm_sub_rev]
  linarith

/-- A `C^∞`-on-compacta limit of eventually continuous maps is continuous on open subsets. -/
theorem continuousOn_of_mapCInfConvergenceOnCompacts [ProperSpace E] {U O : Set E}
    (hO : IsOpen O) (hOU : O ⊆ U) {Φ : ℕ → E → F} {Φ₀ : E → F}
    (h : MapCInfConvergenceOnCompacts U Φ Φ₀) (hc : ∀ᶠ k in atTop, ContinuousOn (Φ k) O) :
    ContinuousOn Φ₀ O := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO x hx
  have hsub : Metric.closedBall x (δ / 2) ⊆ O :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  have hcont := continuousOn_of_mapCPConvergenceOn_zero
    (h _ (isCompact_closedBall x _) (hsub.trans hOU) 0) (hc.mono fun k hk => hk.mono hsub)
  exact (hcont.continuousAt (Metric.closedBall_mem_nhds x (half_pos hδ))).continuousWithinAt

end Conv

/-- **Local uniqueness of continuous densities**: densities of one measure, both continuous on
an open set `U`, have the same positive part on `U`. -/
theorem ofReal_eqOn_of_withDensity_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [SigmaFinite μ] [μ.IsOpenPosMeasure] {U : Set X}
    (hU : IsOpen U) {f₁ f₂ : X → ℝ} (hf₁ : ContinuousOn f₁ U) (hf₂ : ContinuousOn f₂ U)
    (h : μ.withDensity (fun x => ENNReal.ofReal (f₁ x)) =
      μ.withDensity (fun x => ENNReal.ofReal (f₂ x))) :
    EqOn (fun x => ENNReal.ofReal (f₁ x)) (fun x => ENNReal.ofReal (f₂ x)) U := by
  have c₁ : ContinuousOn (fun x => ENNReal.ofReal (f₁ x)) U :=
    ENNReal.continuous_ofReal.comp_continuousOn hf₁
  have c₂ : ContinuousOn (fun x => ENNReal.ofReal (f₂ x)) U :=
    ENNReal.continuous_ofReal.comp_continuousOn hf₂
  have hr : (μ.restrict U).withDensity (fun x => ENNReal.ofReal (f₁ x)) =
      (μ.restrict U).withDensity (fun x => ENNReal.ofReal (f₂ x)) := by
    rw [← restrict_withDensity hU.measurableSet, ← restrict_withDensity hU.measurableSet, h]
  have hae := (withDensity_eq_iff_of_sigmaFinite (c₁.aemeasurable hU.measurableSet)
    (c₂.aemeasurable hU.measurableSet)).1 hr
  exact Measure.eqOn_open_of_ae_eq hae hU c₁ c₂

end RicciFlow.Analysis.Calculus.Compactness

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- At a fixed later point `(x, t)`, the kernel `(s, y) ↦ K x t y s` is jointly smooth for
`a < s < t`. -/
theorem KernelSmoothOn.contMDiffOn_earlier {K : KernelFunction M} {a b t : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (htb : t ≤ b) (x : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => K x t q.2 q.1)
      (Ioo a t ×ˢ univ) := by
  intro q hq
  obtain ⟨U, hU, F, hF, heq⟩ := hK ((t, x), q) ⟨hq.1.1.le, hq.1.2, htb⟩
  let f : ℝ × M → (ℝ × M) × (ℝ × M) := fun q' => ((t, x), q')
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod I) ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞ f :=
    contMDiff_const.prodMk contMDiff_id
  have hcomp := (hF.contMDiffAt hU).comp q hf.contMDiffAt
  refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hO : IsOpen (Ioo a t ×ˢ (univ : Set M)) := isOpen_Ioo.prod isOpen_univ
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds hU, hO.mem_nhds hq]
    with q' hq' hq''
  exact (heq ⟨hq', hq''.1.1.le, hq''.1.2, htb⟩).symm

end RicciFlow.Analysis.Heat.Evolving
