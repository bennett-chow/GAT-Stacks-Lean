/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LineCoordinateTimeRigidity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Separation.Basic

/-! # Dense good slices suffice for the canonical-coordinate time reduction -/
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.VolumeDichotomy

/-- Actual smooth bounded Fourier modes need satisfy their ODE only at dense
set of times. Continuity of their derivatives extends it to every interior time;
the unbounded coordinate itself needs no continuity premise. -/
theorem lineCoordinate_eq_of_dense_fourier_mode_odes
    (b : ℝ → ℝ) {J G : Set ℝ} (hJ : IsOpen J) (hconn : IsPreconnected J)
    (hG : G ⊆ J) (hdense : J ⊆ closure G)
    (hsmooth : ∀ k a, ContDiffOn ℝ ∞
      (fun r => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r - a))) J)
    (hd : ∀ k a t, t ∈ G →
      HasDerivAt (fun r => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r - a)))
        (-k ^ 2 * (Real.exp (-k ^ 2 * t) * Real.cos (k * (b t - a)))) t)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : b s = b t := by
  apply lineCoordinate_eq_of_fourier_mode_odes b hJ hconn _ hs ht
  intro k a r hr
  let u := fun q : ℝ => Real.exp (-k ^ 2 * q) * Real.cos (k * (b q - a))
  have hu : ContDiffOn ℝ ∞ u J := hsmooth k a
  have hc : ContinuousOn (fun q => deriv u q + k ^ 2 * u q) J :=
    (hu.continuousOn_deriv_of_isOpen hJ (by simp)).add (hu.continuousOn.const_mul _)
  have hzero : deriv u r + k ^ 2 * u r = 0 := by
    apply (hc r hr).mono hG |>.eq_const_of_mem_closure (hdense hr)
    intro q hq
    have he := (hd k a q hq).deriv
    change deriv u q = -k ^ 2 * u q at he
    rw [he]
    ring
  have he : deriv u r = -k ^ 2 * u r := by linarith
  change HasDerivAt u (-k ^ 2 * u r) r
  rw [← he]
  exact (hu.contDiffAt (hJ.mem_nhds hr)).differentiableAt (by simp) |>.hasDerivAt
end RicciFlow.VolumeDichotomy
