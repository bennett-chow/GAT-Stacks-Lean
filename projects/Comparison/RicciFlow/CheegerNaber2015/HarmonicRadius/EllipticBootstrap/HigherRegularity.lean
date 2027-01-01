/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.DifferentiatedEquation

/-! # One full gain in scalar elliptic regularity at every finite order -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin n) ℝ

omit [NeZero n] in
theorem locallyHolderOn_fderiv_jetDir {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {α : ℝ≥0} (hH : LocallyHolderOn α (fderiv ℝ (fderiv ℝ u)) U)
    (v : E) : LocallyHolderOn α (fderiv ℝ (jetDir v u)) U := by
  let l := ContinuousLinearMap.apply ℝ ℝ v
  let P := (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ) l
  apply (hH.clm P).congr hU
  intro x hx
  ext w
  exact (jetDir_jetDir_eq_hessian (v := w) (w := v) (hu.contDiffAt (hU.mem_nhds hx))).symm

theorem hasHolderJet_succ_of_weak_elliptic {U : Set E} (hU : IsOpen U)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) (k : ℕ) {A : Fin n → Fin n → E → ℝ}
    (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => A i j x))
    (hA : ∀ i j, HasHolderJet α U (k + 1) (A i j)) {u f : E → ℝ}
    (hu : HasHolderJet α U (k + 1) u) (hf : HasHolderJet α U k f)
    (hw : HasFrameDivergence b U (frameFlux b A u) f) : HasHolderJet α U (k + 2) u := by
  induction k generalizing u f with
  | zero =>
    obtain ⟨hr, hH⟩ := contDiffOn_two_of_local_weak_divergence hU hpos
      (fun i j => (hA i j).contDiffOn hU hα) hα hα' (fun i j => (hA i j).holder_fderiv hα)
      (hu.contDiffOn hU hα) (hu.holder_fderiv hα) hf hw
    exact ⟨hu, hu.differentiableOn, fun v => hasHolderJet_one_of_contDiffOn hU hα'.le
      (contDiffOn_jetDir_of_two hU hr v) (locallyHolderOn_fderiv_jetDir hU hr hH v)⟩
  | succ k ih =>
    have htwo : (2 : ℕ∞ω) ≤ ((k + 1 + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)
    have hone : (1 : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have ha₂ i j := ((hA i j).contDiffOn hU hα).of_le htwo
    have hu₂ := (hu.contDiffOn hU hα).of_le htwo
    have hf₁ := (hf.contDiffOn hU hα).of_le hone
    refine ⟨hu, hu.differentiableOn, fun v => ?_⟩
    let B := coefficientDerivativeFlux b A u v
    have hB i : HasHolderJet α U (k + 1) (B i) := hasHolderJet_sum hU fun j =>
      ((hA i j).direction v).mul hU hα (hu.direction (b j))
    have hsource := (hf.direction v).sub hU (hasHolderJet_sum hU fun i => (hB i).direction (b i))
    exact ih (fun i j => (hA i j).prev) (hu.direction v) hsource
      (hw.derivative_solution hU ha₂ hu₂ hf₁ v)

end DifferentialGeometry.HarmonicRadius
