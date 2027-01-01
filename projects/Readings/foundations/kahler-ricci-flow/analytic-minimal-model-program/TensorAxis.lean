/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StationaryLog
import RicciFlow.Analysis.Elliptic.DiskAxes
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! # A stationary dual tensor along a real axis

In adapted frames the dual tensor has constant diagonal coefficients
σᵢ. Both metric matrices are stationary and equal to the identity at
the center. We keep both indices until after differentiating.
-/

open Filter InnerProductSpace Laplacian
open scoped Topology

/-- There is no mixed first derivative in the product at a stationary point. -/
theorem HasStationarySecond.mul {f g : ℝ → ℂ} {b c : ℂ}
    (hf : HasStationarySecond f b) (hg : HasStationarySecond g c) :
    HasStationarySecond (fun t => f t * g t) (b * g 0 + f 0 * c) := by
  have he : deriv (fun t => f t * g t) =ᶠ[𝓝 0]
      fun t => deriv f t * g t + f t * deriv g t := by
    filter_upwards [hf.1, hg.1] with t ht hu using (ht.hasDerivAt.mul hu.hasDerivAt).deriv
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hf.1, hg.1] with t ht hu using ht.mul hu
  · simpa using! hf.2.1.mul hg.2.1
  · refine HasDerivAt.congr_of_eventuallyEq ?_ he
    simpa using! (hf.2.2.mul hg.2.1).add (hf.2.1.mul hg.2.2)

namespace Real

variable {ι : Type*} [Fintype ι]

/-- Normal metric factors for a tensor of constant diagonal coefficients
along one real axis. The entries and second derivatives are complex.
Only the real diagonal sums are needed in the curvature calculation. -/
def HasTensorAxis (f : ℝ → ℝ) (σ d : ι → ℝ) : Prop :=
  ∃ (G H : ι → ι → ℝ → ℂ) (g h : ι → ι → ℂ),
    (∀ i j, HasStationarySecond (G i j) (g i j)) ∧
    (∀ i j, HasStationarySecond (H i j) (h i j)) ∧
    (∀ i, G i i 0 = 1 ∧ H i i 0 = 1) ∧
    (∀ i j, j ≠ i → G i j 0 = 0 ∧ H i j 0 = 0) ∧
    (∀ i, d i = (g i i + h i i).re) ∧
    f =ᶠ[𝓝 0] fun t => ∑ i, ∑ j, σ i * σ j * (G i j t * H i j t).re

variable {f : ℝ → ℝ} {σ d : ι → ℝ}

/-- Compute the second derivative of the log squared norm. The
off-diagonal contributions vanish only after the product rule. -/
theorem HasTensorAxis.log_second (axis : HasTensorAxis f σ d) (pos : 0 < f 0) :
    deriv (deriv (fun t => log (f t))) 0 = (∑ i, σ i ^ 2 * d i) / f 0 := by
  classical
  obtain ⟨G, H, g, h, hg, hh, diag, off, hd, eq⟩ := axis
  let F := fun t => ∑ i, ∑ j, σ i * σ j * (G i j t * H i j t).re
  let D := fun i j => σ i * σ j * (g i j * H i j 0 + G i j 0 * h i j).re
  have st : HasStationarySecond F (∑ i, ∑ j, D i j) := by
    apply HasStationarySecond.sum (f := fun i t =>
      ∑ j, σ i * σ j * (G i j t * H i j t).re)
    intro i _
    apply HasStationarySecond.sum (f := fun j t => σ i * σ j * (G i j t * H i j t).re)
    intro j _
    exact ((hg i j).mul (hh i j)).re.const_mul _
  have row (i : ι) : ∑ j, D i j = σ i ^ 2 * d i := by
    rw [Finset.sum_eq_single i]
    · simp [D, (diag i).1, (diag i).2, hd i, sq]
    · intro j _ hji
      simp [D, (off i j hji).1, (off i j hji).2]
    · simp
  have h0 : f 0 = F 0 := eq.eq_of_nhds
  have he : (fun t => log (f t)) =ᶠ[𝓝 0] fun t => log (F t) :=
    eq.mono fun _ h => congrArg log h
  rw [he.deriv.deriv_eq, (st.log (h0 ▸ pos.ne')).2.2.deriv, ← h0]
  simp_rw [row]

/-- Passing from two real axes to one complex direction accounts for
the factor four in the curvature convention. -/
theorem tensor_axis_laplacian {u : ℂ → ℝ} {e : ι → ℝ}
    (x : HasTensorAxis (fun t : ℝ => u (t • (1 : ℂ))) σ d)
    (y : HasTensorAxis (fun t : ℝ => u (t • Complex.I)) σ e)
    (pos : 0 < u 0) (smooth : ContDiffAt ℝ 2 u 0) :
    -Δ (fun z => log (u z)) 0 = (∑ i, σ i ^ 2 * (-(d i + e i))) / u 0 := by
  have cx := x.log_second (by simpa using! pos)
  have cy := y.log_second (by simpa using! pos)
  simp only [zero_smul] at cx cy
  rw [← axisSum_complex (smooth.log pos.ne'), axisSum, cx, cy,
    ← add_div, ← Finset.sum_add_distrib, ← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end Real
