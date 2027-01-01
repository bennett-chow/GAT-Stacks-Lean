/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LeviQuadratic
import RicciFlow.Analysis.Elliptic.AffineDiskForm
import RicciFlow.Analysis.Elliptic.RegularMassChart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Reading the spatial Hessian on a centered disk -/

open Filter Real Matrix Set Metric
open scoped ContDiff Topology

namespace MeasureTheory.RegularMassChart

variable {n : ℕ}

private theorem real_dir (w : Fin n → ℂ) :
    ∑ i, ((w i).re • realAxis i - (w i).im • imagAxis i) = star w := by
  ext j
  suffices ↑(w j).re - ↑(w j).im * Complex.I = star (w j) by
    simpa [Finset.sum_apply, realAxis, imagAxis, Pi.single_apply, Complex.real_smul,
      Finset.sum_sub_distrib] using this
  apply Complex.ext <;> simp

private theorem imag_dir (w : Fin n → ℂ) :
    ∑ i, ((w i).im • realAxis i + (w i).re • imagAxis i) = Complex.I • star w := by
  ext j
  suffices ↑(w j).im + ↑(w j).re * Complex.I = Complex.I * star (w j) by
    simpa [Finset.sum_apply, realAxis, imagAxis, Pi.single_apply, Complex.real_smul,
      Finset.sum_add_distrib] using this
  apply Complex.ext <;> simp

/-- With the chart convention for the imaginary entries, the complex line
has direction conjugate w when the matrix is evaluated on w. -/
theorem chartLevi_disk {f : (Fin n → ℂ) → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (w : Fin n → ℂ) :
    star w ⬝ᵥ chartLevi f realAxis imagAxis *ᵥ w =
      (Complex.diskLevi (fun z => f (z • star w)) 0 : ℂ) := by
  have c (t : ℝ) (v : Fin n → ℂ) : (t : ℂ) • v = t • v := by
    ext i
    simp [Complex.real_smul]
  rw [chartLevi_quadratic hf]
  rw [real_dir, imag_dir, axisHessian_self, axisHessian_self]
  simp only [Complex.diskLevi, zero_add, mul_smul, c]

variable {X Y : Type*} {C : RegularMassChart X Y n}

/-- Each point of a centered chart has a smooth change to coordinates
centered at that point, on a neighborhood of the original center. -/
def HasRecentering (C : RegularMassChart X Y n) : Prop :=
  ∀ x, ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∃ q : (Fin n → ℂ) → Fin n → ℂ,
    q z = 0 ∧ ContDiffAt ℝ ∞ q z ∧ C.chart x =ᶠ[𝓝 z] C.chart (C.chart x z) ∘ q

/-- Pointwise smoothness in the centered charts yields smoothness on
a whole neighborhood without taking an intersection over all orders. -/
theorem HasRecentering.smooth (recen : C.HasRecentering) {u : X → ℝ}
    (h : ∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) (x : X) :
    ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ContDiffAt ℝ ∞ (u ∘ C.chart x) z := by
  filter_upwards [recen x] with z hz
  obtain ⟨q, eq, sm, loc⟩ := hz
  have step : ContDiffAt ℝ ∞ (u ∘ C.chart (C.chart x z)) (q z) := eq.symm ▸ h _
  exact (step.comp z sm).congr_of_eventuallyEq (loc.fun_comp u)

private theorem extend_disk {g : ℂ → ℝ} (h : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ g z) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 0] g := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp h
  let k : ContDiffBump (0 : ℂ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun z => k z * g z, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ ball (0 : ℂ) r
    · exact (k.contDiffAt).mul (sub hz)
    have lt : r / 2 < dist z 0 := (half_lt_self hr).trans_le (not_lt.mp hz)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds lt)] with y hy
    exact mul_eq_zero_of_left (k.zero_of_le_dist hy.le) _
  filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < r / 4 by positivity)] with z hz
  rw [k.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]

/-- The spatial matrix minus its background represents exactly the disk
Levi forms of the potential on these same charts. -/
theorem HasRecentering.disks (recen : C.HasRecentering) {u : X → ℝ}
    (h : ∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) (x : X) :
    Complex.IsDiskForm (fun w z => C.chart x (z • star w)) u
      (C.spatialMatrix u x - C.background x) := by
  intro w
  let line : ℂ → Fin n → ℂ := fun z => z • star w
  have sm : ContDiff ℝ ∞ line := contDiff_id.smul contDiff_const
  have at0 : Tendsto line (𝓝 0) (𝓝 0) := by simpa [line] using sm.continuous.tendsto 0
  obtain ⟨g, cg, near⟩ := extend_disk (g := (u ∘ C.chart x) ∘ line)
    ((at0.eventually (recen.smooth h x)).mono fun z hz => hz.comp z sm.contDiffAt)
  refine ⟨g, cg, near, ?_⟩
  rw [spatialMatrix, add_sub_cancel_left, chartLevi_disk (h x)]
  have eq (v : ℂ) :
      (fun r : ℝ => g (0 + r * v)) =ᶠ[𝓝 0]
        fun r : ℝ => ((u ∘ C.chart x) ∘ line) (0 + r * v) := by
    apply near.comp_tendsto
    simpa using (show Continuous (fun r : ℝ => (0 : ℂ) + r * v) by fun_prop).tendsto 0
  have re := (eq 1).deriv.deriv_eq
  have im := (eq Complex.I).deriv.deriv_eq
  simp only [mul_one] at re
  unfold Complex.diskLevi
  rw [re, im]
  rfl

end MeasureTheory.RegularMassChart
