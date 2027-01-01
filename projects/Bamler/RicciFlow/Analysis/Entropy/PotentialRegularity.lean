/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanV
import DifferentialGeometry.Topology.Manifold.ContMDiffLogarithm

/-! # Joint smoothness of the exact Gaussian-normalized logarithmic potential -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A positive smooth density and positive smooth time parameter give joint
smoothness of the actual canonical potential on the exact arbitrary time set. -/
theorem contMDiffOn_perelmanPotential_of_time_parameter
    {A : Set ℝ} {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (A ×ˢ univ))
    (hpos : ∀ t ∈ A, ∀ x, 0 < u t x) {τ : ℝ → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ A) (hτpos : ∀ t ∈ A, 0 < τ t) (n : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => perelmanPotential n (τ p.1) (u p.1) p.2) (A ×ˢ univ) := by
  have ht : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => τ p.1) (A ×ˢ univ) :=
    hτ.contMDiffOn.comp contMDiffOn_fst (fun p hp => hp.1)
  have hl := (contMDiffOn_const.mul ht).log (fun p hp =>
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos) (hτpos p.1 hp.1)).ne')
  have hf := (hu.log (fun p hp => (hpos p.1 hp.1 p.2).ne')).neg.sub
    (contMDiffOn_const (c := (n : ℝ) / 2) |>.mul hl)
  apply hf.congr
  intro p hp
  rw [perelmanPotential_eq_neg_log (hτpos p.1 hp.1) (hpos p.1 hp.1)]
  rfl

end RicciFlow.Analysis.Entropy
