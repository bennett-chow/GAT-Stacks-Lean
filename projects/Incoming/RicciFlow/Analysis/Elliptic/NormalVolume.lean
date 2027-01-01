/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StationaryLogDet
import RicciFlow.Analysis.Elliptic.DiskAxes

/-! # Normal coordinates for the product metric

The Hermitian matrix has smooth entries and vanishing first derivatives
at zero. A quarter of its potential gives the diagonal entries by plane
Laplacians. One distinguished coordinate will be used for the dual.
-/

open Filter
open scoped ContDiff Topology

namespace Matrix

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]

/-- Normal coordinate data. The potential is divided by four so that
no further factor enters the sums over the two real axes. Functions may
be extended smoothly outside a small chart. -/
structure IsNormalPotential (G : E → Matrix ι ι ℂ) (F : E → ℝ) (u v : ι → E) : Prop where
  center : G 0 = 1
  smooth : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)
  stationary : ∀ i j, fderiv ℝ (fun x => G x i j) 0 = 0
  potential : ContDiff ℝ ∞ F
  diagonal : ∀ i, (fun x => (G x i i).re) = Real.planeLaplacian (u i) (v i) F

namespace IsNormalPotential

variable {G : E → Matrix ι ι ℂ} {F : E → ℝ} {u v : ι → E}

private theorem line (h : IsNormalPotential G F u v) (a : E) (i j : ι) :
    ContDiffAt ℝ 2 (fun t : ℝ => G (t • a) i j) 0 ∧
    deriv (fun t : ℝ => G (t • a) i j) 0 = 0 := by
  have hL : ContDiff ℝ ∞ (fun t : ℝ => t • a) := by fun_prop
  have hw : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const a
  refine ⟨((h.smooth i j).comp hL).contDiffAt.of_le (by simp), ?_⟩
  have hd := ((h.smooth i j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hw
  simpa only [Function.comp_def, zero_smul, h.stationary, _root_.zero_apply] using
    hd.deriv

private theorem entry (h : IsNormalPotential G F u v) (i : ι) :
    ContDiff ℝ ∞ (fun x => (G x i i).re) :=
  Complex.reCLM.contDiff.comp (h.smooth i i)

/-- Along any pair of axes the second variation of log volume is the
sum of those of the diagonal entries. -/
theorem log_volume [Fintype ι] (h : IsNormalPotential G F u v) (a b : E) :
    Real.axisSum a b (fun x => Real.log (G x).det.re) =
      ∑ i, Real.axisSum a b (fun x => (G x i i).re) := by
  have eq (w : E) := deriv_deriv_log_det_normal (G := fun t : ℝ => G (t • w))
    (by rw [zero_smul, h.center]) (fun i j => (h.line w i j).1) (fun i j => (h.line w i j).2)
  unfold Real.axisSum
  rw [eq a, eq b, Finset.sum_add_distrib]

/-- The logarithm of the squared length of a constant field supported
in coordinate k has the same second variation as the kth diagonal
entry itself. The field need not have unit length at zero. -/
theorem log_length (h : IsNormalPotential G F u v) (k : ι) {c : ℝ} (hc : 0 < c)
    (a b : E) :
    Real.axisSum a b (fun x => Real.log (c * (G x k k).re)) =
      Real.axisSum a b (fun x => (G x k k).re) := by
  have eq (w : E) :
      deriv (deriv (fun t : ℝ => Real.log (c * (G (t • w) k k).re))) 0 =
        deriv (deriv (fun t : ℝ => (G (t • w) k k).re)) 0 := by
    obtain ⟨hd, h0⟩ := h.line w k k
    refine Real.deriv_deriv_log_mul_normal hc (Complex.reCLM.contDiff.contDiffAt.comp 0 hd)
      (by simp [h.center]) ?_
    exact (HasStationarySecond.of_contDiffAt hd h0).re.2.1.deriv
  exact congrArg₂ (· + ·) (eq a) (eq b)

/-- Exchange the distinguished coordinate and the coordinate of
summation by commuting the two plane operators on the same potential. -/
theorem traced_log_length [Fintype ι] (h : IsNormalPotential G F u v) (k : ι) {c : ℝ} (hc : 0 < c) :
    (∑ i, Real.axisSum (u i) (v i) (fun x => Real.log (c * (G x k k).re))) =
      Real.axisSum (u k) (v k) (fun x => Real.log (G x).det.re) := by
  rw [h.log_volume]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.log_length k hc, Real.axisSum_smooth (h.entry k), Real.axisSum_smooth (h.entry i),
    h.diagonal k, h.diagonal i, Real.planeLaplacian_commute h.potential]

end IsNormalPotential

end Matrix
