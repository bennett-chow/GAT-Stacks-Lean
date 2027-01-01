/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.NormalVolume
import RicciFlow.Analysis.Elliptic.TensorAxis

/-! # The two factors of a dual tensor in normal frames -/

open Filter
open scoped ContDiff Topology

namespace Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {G H : E → Matrix (Fin n) (Fin n) ℂ} {F : E → ℝ} {u v : Fin n → E}

/-- A matrix field in a frame normal at the origin. -/
structure IsStationaryMetric (G : E → Matrix (Fin n) (Fin n) ℂ) : Prop where
  center : G 0 = 1
  smooth : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)
  stationary : ∀ i j, fderiv ℝ (fun x => G x i j) 0 = 0

/-- A potential gives more structure than the first jet used here. -/
theorem IsNormalPotential.stationary_metric (h : IsNormalPotential G F u v) :
    IsStationaryMetric G := ⟨h.center, h.smooth, h.stationary⟩

/-- The second derivative of each entry along one real line. -/
theorem IsStationaryMetric.line (h : IsStationaryMetric G) (w : E) (i j : Fin n) :
    HasStationarySecond (fun t : ℝ => G (t • w) i j)
      (deriv (deriv (fun t : ℝ => G (t • w) i j)) 0) := by
  have hl : ContDiff ℝ ∞ (fun t : ℝ => t • w) := by fun_prop
  have hw : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
  refine HasStationarySecond.of_contDiffAt
    (((h.smooth i j).comp hl).contDiffAt.of_le (by simp)) ?_
  have hd := ((h.smooth i j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hw
  simpa only [Function.comp_def, zero_smul, h.stationary, _root_.zero_apply] using hd.deriv

/-- The contribution of the diagonal metric entries to the variation
of the dual norm. -/
noncomputable def tensorSecond (G H : E → Matrix (Fin n) (Fin n) ℂ) (w : E) (i : Fin n) : ℝ :=
  deriv (deriv (fun t : ℝ => (G (t • w) i i).re)) 0 +
  deriv (deriv (fun t : ℝ => (H (t • w) i i).re)) 0

/-- The full squared tensor norm must be differentiated before
discarding the off-diagonal terms. -/
theorem IsStationaryMetric.tensor (g : IsStationaryMetric G) (h : IsStationaryMetric H)
    (w : E) {s : Fin n → ℝ} {f : ℝ → ℝ}
    (eq : ∀ᶠ t in 𝓝 (0 : ℝ), f t = ∑ i, ∑ j,
      s i * s j * (G (t • w) i j * H (t • w) i j).re) :
    Real.HasTensorAxis f s (tensorSecond G H w) := by
  refine ⟨fun i j t => G (t • w) i j, fun i j t => H (t • w) i j,
    _, _, g.line w, h.line w, ?_, ?_, ?_, eq⟩
  · intro i
    simp [g.center, h.center]
  · intro i j hij
    simp [g.center, h.center, Ne.symm hij]
  intro i
  rw [tensorSecond, (g.line w i i).re.2.2.deriv, (h.line w i i).re.2.2.deriv, Complex.add_re]

/-- The potential commutes the two differentiated indices. -/
theorem IsNormalPotential.trace_diagonal (g : IsNormalPotential G F u v) (i : Fin n) :
    (∑ k, Real.axisSum (u k) (v k) (fun z => (G z i i).re)) =
      Real.axisSum (u i) (v i) (fun z => Real.log (G z).det.re) := by
  rw [← g.traced_log_length i zero_lt_one]
  exact Finset.sum_congr rfl fun k _ => (g.log_length i zero_lt_one _ _).symm

end Matrix
