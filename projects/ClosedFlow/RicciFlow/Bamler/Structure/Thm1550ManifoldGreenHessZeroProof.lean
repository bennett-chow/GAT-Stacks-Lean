/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550SliceGreenZeroSplit
import RicciFlow.Analysis.Integration.ByParts.CompactLeftGreen

/-! # Theorem 15.50 (v), child (8a): Green's identity against a Hessian-free function

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430 (`Δy∞_l = 0` since `∇²y∞_l = 0`). This file proves child (8a)
`Thm1550ManifoldGreenHessZeroStatement` (`Thm1550SliceGreenZeroSplit.lean`).

Proof: the first Green identity with only the test factor compactly supported
(`integral_gradient_pairing_eq_neg_laplacian_of_compact_left`) gives
`∫ ⟨∇Φ, ∇Y⟩ = -∫ Φ ΔY`, and `ΔY = tr_g ∇²Y = 0` pointwise (`lap_eq_hess_on`). No cutoff is
needed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Integration.ByParts
open scoped Manifold ContDiff
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (8a), proved.** On a Hausdorff σ-compact boundaryless Riemannian manifold, a smooth
compactly supported `Φ` and a smooth `Y` with `∇²Y = 0` satisfy `∫ ⟨∇Φ, ∇Y⟩ dvol_g = 0`. -/
theorem thm1550ManifoldGreenHessZero : Thm1550ManifoldGreenHessZeroStatement.{u} := by
  intro d M _ _ _ _ _ g Φ Y hΦ hY hc hH
  have hlap : ∀ p, laplacian (LeviCivita g) g Y p = 0 := by
    intro p
    rw [lap_eq_hess_on g isOpen_univ hY.contMDiffOn (mem_univ p), hH p]
    have h := inner0S_add_right g p 2 (metricTensor0S g p) 0 0
    rw [add_zero] at h
    unfold metricTracePair0SAt
    linarith only [h]
  rw [integral_gradient_pairing_eq_neg_laplacian_of_compact_left g hΦ hY hc]
  simp only [hlap, mul_zero, integral_zero, neg_zero]

end RicciFlow.Bamler.Structure
