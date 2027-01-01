/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LeviExtension
import RicciFlow.Analysis.Distribution.LeviQuadratic

/-! # Reading the product metric from one smooth local potential -/

open Filter
open scoped Topology ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem second_add {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    deriv (deriv (fun r => f r + g r)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  have eq : deriv (fun r => f r + g r) = fun r => deriv f r + deriv g r := by
    funext r
    exact (((hf.differentiable (by simp) r).hasDerivAt).fun_add
      (hg.differentiable (by simp) r).hasDerivAt).deriv
  rw [eq]
  exact (((hf.deriv' (n := ∞)).differentiable (by simp) 0).hasDerivAt.fun_add
    ((hg.deriv' (n := ∞)).differentiable (by simp) 0).hasDerivAt).deriv

/-- Additivity on the two real lines testing a complex direction. -/
theorem leviTest_add (J : E → E) {f g : E × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (v : E) (s t : ℝ) (x : E) (r q : ℝ) :
    leviTest J (fun p => f p + g p) v s t x r q =
      leviTest J f v s t x r q + leviTest J g v s t x r q := by
  have line (u : E) (a b : ℝ) :
      ContDiff ℝ ∞ (fun z : ℝ => (x + z • u, r + z * a, q + z * b)) := by fun_prop
  unfold leviTest
  have realPart := second_add (hf.comp (line v s t)) (hg.comp (line v s t))
  have imagPart := second_add (hf.comp (line (J v) (-t) s)) (hg.comp (line (J v) (-t) s))
  simp only [Function.comp_def] at realPart imagPart
  dsimp only
  rw [realPart, imagPart]
  ring

/-- A spatial primitive contributes one half its real spatial weight,
regardless of the vertical component of the direction. -/
theorem leviTest_spatial (J : E → E) {a : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (v : E) (s t : ℝ) (x : E) (r q : ℝ) :
    leviTest J (fun p => a p.1) v s t x r q = spatialWeight J a v x / 2 := by
  change leviTest J (fun p => a p.1) v 0 0 x r q = _
  simpa using leviTest_product J ha (ψ := fun _ => 1) (χ := fun _ => 1)
    contDiff_const contDiff_const v 0 x r q

/-- If F represents the sum of the spatial background, the node
potential and the vertical quadratic near p, recover the three terms
of the metric and the local smoothness of the node potential itself. -/
theorem leviTest_of_product_primitive (J : E → E) {a : E → ℝ} {F u : E × ℝ × ℝ → ℝ}
    {p : E × ℝ × ℝ} {M : ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ F)
    (eq : ∀ᶠ z in 𝓝 p, F z = a z.1 + u z + 2 * M * z.2.1 ^ 2) :
    ContDiffAt ℝ ∞ u p ∧ ∀ v s t,
      leviTest J F v s t p.1 p.2.1 p.2.2 = spatialWeight J a v p.1 / 2 +
        leviTest J u v s t p.1 p.2.1 p.2.2 + M * (s ^ 2 + t ^ 2) := by
  let g := fun z : E × ℝ × ℝ => F z - a z.1 - 2 * M * z.2.1 ^ 2
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have near : u =ᶠ[𝓝 p] g := by
    filter_upwards [eq] with z hz
    unfold g
    rw [hz]
    ring
  refine ⟨hg.contDiffAt.congr_of_eventuallyEq near, ?_⟩
  intro v s t
  have full : F =ᶠ[𝓝 p] fun z => a z.1 + g z + 2 * M * z.2.1 ^ 2 := by
    filter_upwards [eq, near] with z hz he
    rw [hz, he]
  have bg : ContDiff ℝ ∞ (fun z : E × ℝ × ℝ => a z.1) := ha.comp contDiff_fst
  rw [leviTest_congr full, leviTest_add_quadratic J (bg.add hg), leviTest_add J bg hg,
    leviTest_spatial J ha, leviTest_congr near]

end Real
