/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ForcedDerivative
import RicciFlow.Analysis.Elliptic.PatchValues
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Interior compactness from numerical bounds through order three

On a compact convex patch, one further derivative bound supplies the
same modulus of continuity for the entire family. All bounds can
depend on the patch.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {B : ℝ}

/-- The domain has its subspace metric. Derivatives at the boundary
are taken in the ambient chart. -/
theorem patch_equicontinuous {w : ℕ → E → F} (conv : Convex ℝ K)
    (df : ∀ j, ∀ x ∈ K, DifferentiableAt ℝ (w j) x)
    (le : ∀ j, ∀ x ∈ K, ‖fderiv ℝ (w j) x‖ ≤ B) :
    Equicontinuous (fun j (x : K) => w j x) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have c : Continuous (fun y : K => B * ‖(x : E) - (y : E)‖) := by fun_prop
  have small : B * ‖(x : E) - (x : E)‖ < ε := by simpa using hε
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds small)] with y hy j
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (conv.norm_image_sub_le_of_norm_fderiv_le (df j) (le j)
    y.property x.property) hy

/-- A common norm estimate for the derivatives of a family.
The target can itself be a space of linear maps. -/
def HasPatchDerivativeBound (K : Set E) (w : ℕ → E → F) (B : ℝ) : Prop :=
  ∀ j, ∀ x ∈ K, ‖fderiv ℝ (w j) x‖ ≤ B

/-- Bounds on three successive Fréchet derivatives and the values.
We keep the differentiability assertions explicit, since the Lean
derivative is total even at a point where differentiability fails. -/
structure ThirdBounds (K : Set E) (f : ℕ → E → ℝ) (B : ℝ) : Prop where
  /-- First derivatives exist on the patch. -/
  d₁ : ∀ j, ∀ x ∈ K, DifferentiableAt ℝ (f j) x
  /-- Second derivatives exist on the patch. -/
  d₂ : ∀ j, ∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ (f j)) x
  /-- Third derivatives exist on the patch. -/
  d₃ : ∀ j, ∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (f j))) x
  /-- The values are uniformly bounded. -/
  b₀ : ∀ j, ∀ x ∈ K, ‖f j x‖ ≤ B
  /-- Uniform first derivative bound. -/
  b₁ : HasPatchDerivativeBound K f B
  /-- Uniform second derivative bound. -/
  b₂ : HasPatchDerivativeBound K (fun j => fderiv ℝ (f j)) B
  /-- Uniform third derivative bound. -/
  b₃ : HasPatchDerivativeBound K (fun j => fderiv ℝ (fderiv ℝ (f j))) B

variable {f : ℕ → E → ℝ} {g : E → ℝ}

/-- The conclusion includes boundary values. -/
theorem ThirdBounds.uniform [MeasurableSpace E] (b : ThirdBounds K f B)
    (hk : IsCompact K) (conv : Convex ℝ K) (cg : ContinuousOn g K)
    {μ : Measure K} [μ.IsOpenPosMeasure]
    (h : TendstoInMeasure μ (fun j (x : K) => f j x) atTop (fun x => g x)) :
    TendstoUniformlyOn f g atTop K := by
  exact uniform_of_measure_patch hk (patch_equicontinuous conv b.d₁ b.b₁)
    (isCompact_closedBall (0 : ℝ) B) (fun j x hx => by simpa using b.b₀ j x hx) cg h

/-- Interior convergence of the full second derivative. The first
application is on scalar functions, the next on linear-map valued
functions. -/
theorem ThirdBounds.second [FiniteDimensional ℝ E] (b : ThirdBounds K f B)
    (hk : IsCompact K) (conv : Convex ℝ K) (h : TendstoUniformlyOn f g atTop K)
    {x : E} (hx : x ∈ interior K) :
    Tendsto (fun j => fderiv ℝ (fderiv ℝ (f j)) x) atTop (𝓝 (fderiv ℝ (fderiv ℝ g) x)) := by
  have first : ∀ y ∈ interior K,
      Tendsto (fun j => fderiv ℝ (f j) y) atTop (𝓝 (fderiv ℝ g y)) :=
    fun _ hy => fderiv_tendsto_on_patch hk
      (fun j z hz => (b.d₁ j z (interior_subset hz)).differentiableWithinAt)
      (fun _ hz => h.tendsto_at (interior_subset hz)) (patch_equicontinuous conv b.d₂ b.b₂)
      (isCompact_closedBall 0 B) (fun j z hz => by simpa using b.b₁ j z hz) hy
  exact fderiv_tendsto_on_patch (f := fun j => fderiv ℝ (f j)) hk
    (fun j z hz => (b.d₂ j z (interior_subset hz)).differentiableWithinAt) first
    (patch_equicontinuous conv b.d₃ b.b₃) (isCompact_closedBall 0 B)
    (fun j z hz => by simpa using b.b₂ j z hz) hx

end Real
