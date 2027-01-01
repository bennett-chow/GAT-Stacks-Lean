/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.TensorAxis
import RicciFlow.Analysis.Elliptic.TraceContraction
import RicciFlow.Analysis.Elliptic.FlatDual

/-! # The tensor contact argument for a trace estimate

The differential is viewed as a single holomorphic covector on a
bundle of homomorphisms. At a contact we extend its dual in normal
frames. The resulting scalar pairing is holomorphic. No singular value
or eigenvector is differentiated.
-/

open Filter InnerProductSpace Laplacian
open scoped InnerProductSpace

namespace Real

variable {ι : Type*} [Fintype ι] {σ r b : ι → ℝ} {T : ℝ}

/-- Exchange the two sums before inserting the curvature identities.
The two real derivatives account for four times the complex trace. -/
theorem tensor_trace_identity {u : ι → ℂ → ℝ} {d e : ι → ι → ℝ}
    (pos : 0 < T) (center : ∀ k, u k 0 = T)
    (smooth : ∀ k, ContDiffAt ℝ 2 (u k) 0)
    (x : ∀ k, HasTensorAxis (fun t : ℝ => u k (t • (1 : ℂ))) σ (d k))
    (y : ∀ k, HasTensorAxis (fun t : ℝ => u k (t • Complex.I)) σ (e k))
    (curv : ∀ i, ∑ k, -(d k i + e k i) = 4 * (r i - b i)) :
    (∑ k, -(Δ (fun z => log (u k z)) 0)) = 4 * (∑ i, σ i ^ 2 * (r i - b i)) / T := by
  have eq (k : ι) := tensor_axis_laplacian (x k) (y k) (by rwa [center]) (smooth k)
  simp_rw [eq, center]
  rw [← Finset.sum_div, Finset.sum_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, curv]
  ring

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ψ : X → ℝ} {w : X → H} {L C B K c N : ℝ}

/-- Pointwise frame data. The metric entries occur in HasTensorAxis,
the curvature sign in curvature, and the trace of the correction in
penalty. The assumptions include no upper estimate for the trace. -/
structure HasTraceFrame (ι : Type*) [Fintype ι] (w : X → H) (ψ : X → ℝ)
    (L C B K c N : ℝ) (y : X) where
  /-- Diagonal coefficients of the differential in the chosen orthonormal frames. -/
  weight : ι → ℝ
  /-- Domain Ricci curvature in each diagonal direction at contact. -/
  domainRicci : ι → ℝ
  /-- Target curvature contribution traced over the source directions. -/
  targetTrace : ι → ℝ
  /-- Directional complex Hessian of the logarithmic divisor correction. -/
  divisor : ι → ℝ
  /-- Coordinate disks through the contact point, one for each source direction. -/
  disk : ι → ℂ → X
  /-- Local dual test tensor along each disk, represented in the chosen fiber model. -/
  dual : ι → ℂ → H
  /-- Sum of diagonal second derivatives of the two metric factors on each real axis. -/
  firstAxis : ι → ι → ℝ
  /-- The same sum on the imaginary axis of each disk. -/
  secondAxis : ι → ι → ℝ
  total : ∑ i, weight i ^ 2 = ‖w y‖ ^ 2
  corrected : ∀ i, 0 ≤ C * weight i ^ 2 + divisor i
  ric : ∀ i, -L - (C * weight i ^ 2 + divisor i) ≤ domainRicci i
  target : ∀ i, targetTrace i ≤ B * ‖w y‖ ^ 2
  center : ∀ k, disk k 0 = y
  value : ∀ k, dual k 0 = w y
  pairing : ∀ k, AnalyticAt ℂ (fun z => ⟪w (disk k z), dual k z⟫_ℂ) 0
  smooth : ∀ k, ContDiffAt ℝ 2 (fun z => ‖dual k z‖ ^ 2) 0
  test : ∀ k, ContDiffAt ℝ 2 (ψ ∘ disk k) 0
  horizontal : ∀ k, HasTensorAxis
    (fun t : ℝ => ‖dual k (t • (1 : ℂ))‖ ^ 2) weight (firstAxis k)
  vertical : ∀ k, HasTensorAxis
    (fun t : ℝ => ‖dual k (t • Complex.I)‖ ^ 2) weight (secondAxis k)
  curvature : ∀ i, ∑ k, -(firstAxis k i + secondAxis k i) =
    4 * (domainRicci i - targetTrace i)
  penalty : 4 * ((∑ i, divisor i) + K * (c * ‖w y‖ ^ 2 - N)) ≤
    ∑ k, Δ (ψ ∘ disk k) 0

/-- Control the trace at a maximum of the penalized logarithm. -/
theorem HasTraceFrame.at_contact {y : X} (frame : HasTraceFrame ι w ψ L C B K c N y)
    (hw : w y ≠ 0) (margin : C + B + 1 ≤ K * c)
    (maximal : ∀ x, log (‖w x‖ ^ 2) + ψ x ≤ log (‖w y‖ ^ 2) + ψ y) :
    ‖w y‖ ^ 2 ≤ L + K * N := by
  have pos : 0 < ‖w y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) _
  refine trace_at_maximum (t := fun i => frame.weight i ^ 2) (fun i => sq_nonneg _)
    frame.total pos frame.corrected frame.ric frame.target margin ?_
  have eq := tensor_trace_identity (u := fun k z => ‖frame.dual k z‖ ^ 2)
    pos (fun k => by rw [frame.value]) frame.smooth frame.horizontal frame.vertical frame.curvature
  have contact (k : ι) :
      -(Δ (fun z => log (‖frame.dual k z‖ ^ 2)) 0) ≤ -(Δ (ψ ∘ frame.disk k) 0) := by
    simpa only [one_mul] using Complex.laplacian_le_at_dual (δ := 1)
      hw (frame.center k) (frame.value k) (frame.pairing k) (frame.smooth k)
        (frame.test k) (by simpa only [one_mul] using maximal)
  have le := Finset.sum_le_sum (s := Finset.univ) fun k _ => contact k
  rw [eq, Finset.sum_neg_distrib, mul_div_assoc] at le
  linarith [frame.penalty]

end Real
