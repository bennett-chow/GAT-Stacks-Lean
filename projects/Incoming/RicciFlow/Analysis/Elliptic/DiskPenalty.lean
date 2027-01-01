/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskSubmean
import RicciFlow.Analysis.Distribution.LeviQuadratic

/-! # A strict disk inequality at arbitrarily small uniform cost -/

open scoped ContDiff

namespace Complex

variable {g f : ℂ → ℝ}

/-- Differentiating along the two real axes commutes with addition. -/
theorem diskLevi_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    diskLevi (fun y => f y + g y) z = diskLevi f z + diskLevi g z := by
  have second {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
      deriv (deriv (fun t => a t + b t)) 0 = deriv (deriv a) 0 + deriv (deriv b) 0 := by
    have e : deriv (fun t => a t + b t) = fun t => deriv a t + deriv b t :=
      funext fun t => deriv_fun_add (ha.differentiable (by simp) t) (hb.differentiable (by simp) t)
    rw [e]
    exact deriv_fun_add ((ha.deriv' (n := ∞)).differentiable (by simp) 0)
      ((hb.deriv' (n := ∞)).differentiable (by simp) 0)
  have x : ContDiff ℝ ∞ (fun t : ℝ => z + t) := contDiff_const.add ofRealCLM.contDiff
  have y : ContDiff ℝ ∞ (fun t : ℝ => z + t * I) :=
    contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)
  unfold diskLevi
  rw [second (a := fun t : ℝ => f (z + t)) (b := fun t : ℝ => g (z + t))
        (hf.comp x) (hg.comp x),
    second (a := fun t : ℝ => f (z + t * I)) (b := fun t : ℝ => g (z + t * I))
        (hf.comp y) (hg.comp y)]
  ring

/-- Only one axis needs a quadratic. It supplies a quarter Laplacian
of exactly C while changing values by at most twice C on the disk. -/
theorem diskLevi_quadratic (C : ℝ) (z : ℂ) :
    diskLevi (fun y => 2 * C * y.re ^ 2) z = C := by
  have h := Real.leviTest_add_quadratic (E := ℝ) id
    (f := fun _ => (0 : ℝ)) contDiff_const C 0 1 0 0 z.re z.im
  simpa [diskLevi, Real.leviTest, Complex.add_re, Complex.mul_re] using h

/-- The factor five accounts for a uniform value error δ and the
extra quadratic of size at most 4δ. -/
theorem strictDiskApproximation_of_error
    (h : ∀ i : Circle, ∀ δ : ℝ, 0 < δ → ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → |g z - f ((i : ℂ) * z)| ≤ δ ∧ -δ ≤ diskLevi g z) :
    HasStrictDiskApproximation f := by
  intro i ε he
  let δ := ε / 5
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g, hg, near⟩ := h i δ hd
  have hq : ContDiff ℝ ∞ (fun y : ℂ => 2 * (2 * δ) * y.re ^ 2) :=
    contDiff_const.mul (reCLM.contDiff.pow 2)
  refine ⟨_, hg.add hq, fun z hz => ?_, fun z hz => ?_⟩
  · change 0 < diskLevi (fun y => g y + 2 * (2 * δ) * y.re ^ 2) z
    rw [diskLevi_add hg hq, diskLevi_quadratic]
    linarith [(near z hz.le).2]
  · have bound : z.re ^ 2 ≤ 1 := by
      obtain ⟨l, u⟩ := abs_le.mp ((abs_re_le_norm z).trans hz)
      nlinarith
    have upper := mul_le_mul_of_nonneg_left bound hd.le
    have lower := mul_nonneg hd.le (sq_nonneg z.re)
    obtain ⟨lo, hi⟩ := abs_le.mp (near z hz).1
    change |g z + 2 * (2 * δ) * z.re ^ 2 - f ((i : ℂ) * z)| ≤ ε
    have eq : ε = 5 * δ := by unfold δ; ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Complex
