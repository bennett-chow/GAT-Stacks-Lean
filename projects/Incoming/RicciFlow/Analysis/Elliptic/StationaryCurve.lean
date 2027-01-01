/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! # Second derivatives of stationary curves

Use genuine derivatives at the point and differentiability in a
neighborhood. Only first derivatives at the center must vanish.
-/

open Filter
open scoped Topology

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- The curve is differentiable near zero, is stationary at zero and
has second derivative b there. -/
def HasStationarySecond (f : ℝ → A) (b : A) : Prop :=
  (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t) ∧
    HasDerivAt f 0 0 ∧ HasDerivAt (deriv f) b 0

namespace HasStationarySecond

/-- Multiplication by a constant preserves stationarity. -/
theorem const_mul {f : ℝ → A} {b : A} (hf : HasStationarySecond f b) (c : A) :
    HasStationarySecond (fun t => c * f t) (c * b) := by
  have he : deriv (fun t => c * f t) =ᶠ[𝓝 0] fun t => c * deriv f t := by
    filter_upwards [hf.1] with t ht using (ht.hasDerivAt.const_mul c).deriv
  refine ⟨hf.1.mono (fun _ ht => ht.const_mul _), ?_, ?_⟩
  · simpa using hf.2.1.const_mul c
  · exact (hf.2.2.const_mul c).congr_of_eventuallyEq he

variable {ι : Type*} {s : Finset ι} {f : ι → ℝ → A} {b : ι → A}

/-- Both derivatives of a finite sum may be computed term by term. -/
theorem sum (hf : ∀ i ∈ s, HasStationarySecond (f i) (b i)) :
    HasStationarySecond (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, b i) := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ s, DifferentiableAt ℝ (f i) t :=
    (eventually_all_finset _).mpr fun i hi => (hf i hi).1
  have he : deriv (fun t => ∑ i ∈ s, f i t) =ᶠ[𝓝 0] fun t => ∑ i ∈ s, deriv (f i) t := by
    filter_upwards [h] with t ht using
      (HasDerivAt.fun_sum fun i hi => (ht i hi).hasDerivAt).deriv
  refine ⟨h.mono (fun _ ht => DifferentiableAt.fun_sum ht), ?_, ?_⟩
  · simpa using HasDerivAt.fun_sum (fun i hi => (hf i hi).2.1)
  · exact (HasDerivAt.fun_sum fun i hi => (hf i hi).2.2).congr_of_eventuallyEq he

/-- In the second product rule every cross term has a vanishing
first derivative. One factor at a time is differentiated twice. -/
theorem prod [DecidableEq ι] (hf : ∀ i ∈ s, HasStationarySecond (f i) (b i)) :
    HasStationarySecond (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j 0) * b i) := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ s, DifferentiableAt ℝ (f i) t :=
    (eventually_all_finset _).mpr fun i hi => (hf i hi).1
  have he : deriv (fun t => ∏ i ∈ s, f i t) =ᶠ[𝓝 0]
      fun t => ∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * deriv (f i) t := by
    filter_upwards [h] with t ht
    simpa only [smul_eq_mul] using
      (HasDerivAt.fun_finsetProd fun i hi => (ht i hi).hasDerivAt).deriv
  refine ⟨h.mono (fun _ ht => DifferentiableAt.fun_finsetProd ht), ?_, ?_⟩
  · simpa using HasDerivAt.fun_finsetProd (fun i hi => (hf i hi).2.1)
  · refine HasDerivAt.congr_of_eventuallyEq ?_ he
    apply HasDerivAt.fun_sum
    intro i hi
    have rest := HasDerivAt.fun_finsetProd (u := s.erase i)
      fun j hj => (hf j (Finset.mem_of_mem_erase hj)).2.1
    simpa using! rest.mul (hf i hi).2.2

end HasStationarySecond
