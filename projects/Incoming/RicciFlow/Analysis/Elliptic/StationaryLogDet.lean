/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StationaryDeterminant
import RicciFlow.Analysis.Elliptic.StationaryLog

/-! # Differentiating a normal Hermitian metric in a real direction -/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In normal coordinates the logarithm of the determinant has second
derivative equal to the sum of the diagonal second derivatives. The real
part lets us use the statement directly for a Hermitian metric. -/
theorem deriv_deriv_log_det_normal {G : ℝ → Matrix ι ι ℂ} (h0 : G 0 = 1)
    (hc : ∀ i j, ContDiffAt ℝ 2 (fun t => G t i j) 0)
    (hn : ∀ i j, deriv (fun t => G t i j) 0 = 0) :
    deriv (deriv (fun t => Real.log (G t).det.re)) 0 =
      ∑ i, deriv (deriv (fun t => (G t i i).re)) 0 := by
  let B : Matrix ι ι ℂ := Matrix.of fun i j => deriv (deriv (fun t => G t i j)) 0
  have h (i j : ι) : HasStationarySecond (fun t => G t i j) (B i j) :=
    HasStationarySecond.of_contDiffAt (hc i j) (hn i j)
  have eq := ((stationary_det h0 h).re.log (by simp [h0])).2.2.deriv
  have diag (i : ι) : deriv (deriv (fun t => (G t i i).re)) 0 = (B i i).re :=
    (h i i).re.2.2.deriv
  rw [eq]
  simp [h0, Matrix.trace, diag]

end Matrix

/-- The additive constant in the logarithm of the squared length of
an extended vector does not affect its second derivative. -/
theorem Real.deriv_deriv_log_mul_normal {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : ContDiffAt ℝ 2 f 0) (h0 : f 0 = 1) (hn : deriv f 0 = 0) :
    deriv (deriv (fun t => Real.log (c * f t))) 0 = deriv (deriv f) 0 := by
  have h := (HasStationarySecond.of_contDiffAt hs hn).const_mul c
  have eq := (h.log (by simp [h0, hc.ne'])).2.2.deriv
  simpa [h0, hc.ne'] using eq
