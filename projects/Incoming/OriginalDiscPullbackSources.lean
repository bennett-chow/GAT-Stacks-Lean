/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPullback
import OriginalDiscCoresSources

/-! # Logarithmic corrections in the projection charts -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Pull back a local potential and allow an arbitrary
logarithmic correction from a nonvanishing holomorphic
coefficient, including the chart Jacobian. -/
def nativeDiscCorrectionContract : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : E → F) (f : F → ℝ) (J : E → ℂ) (x : E) (c d : ℝ),
    ContDiffAt ℂ 2 g x → ContDiffAt ℝ 2 f (g x) → AnalyticAt ℂ J x → J x ≠ 0 →
    let u := fun y => f (g y) + c * Real.log ‖J y‖ + d
    ContDiffAt ℝ 2 u x ∧
    ∀ v, nativeDiscLevi u x v = nativeDiscLevi f (g x) (fderiv ℂ g x v)

open InnerProductSpace Laplacian

private theorem line_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℝ) (x v : E) (hf : ContDiffAt ℝ 2 f x) :
    let F := fun z : ℂ => f (x + z • v)
    ContDiffAt ℝ 2 F 0 ∧ Δ F 0 = 2 * nativeDiscLevi f x v := by
  intro F
  obtain ⟨hh, h⟩ := native_disc_metric f x v 0 (by simpa using hf)
  refine ⟨hh, ?_⟩
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, add_zero, F] using h

/-- Restrict the logarithmic correction to each affine line
through the point. Its ordinary two-dimensional Laplacian
vanishes there since the coefficient is analytic and nonzero. -/
theorem native_disc_correction : nativeDiscCorrectionContract := by
  intro E F _ _ _ _ g f J x c d hg hf hJ hn u
  obtain ⟨hfg, hlevi⟩ := native_disc_pullback g f x hg hf
  have hJr : ContDiffAt ℝ 2 J x := (hJ.contDiffAt (n := 2)).restrict_scalars ℝ
  have hu : ContDiffAt ℝ 2 u x :=
    (hfg.add (contDiffAt_const.mul ((hJr.norm ℝ hn).log (norm_ne_zero_iff.mpr hn)))).add
      contDiffAt_const
  refine ⟨hu, ?_⟩
  intro v
  let L := fun z : ℂ => x + z • v
  let w := fun z => c * Real.log ‖J (L z)‖
  have h0 : L 0 = x := by simp [L]
  have hl : AnalyticAt ℂ L 0 := by unfold L; fun_prop
  have hj : AnalyticAt ℂ (J ∘ L) 0 :=
    (show AnalyticAt ℂ J (L 0) by rwa [h0]).comp hl
  have hn' : (J ∘ L) 0 ≠ 0 := by rwa [Function.comp_apply, h0]
  have hw : HarmonicAt w 0 := (hj.harmonicAt_log_norm hn').const_smul (c := c)
  let A := (f ∘ g) ∘ L
  have hA : ContDiffAt ℝ 2 A 0 := (line_trace _ x v hfg).1
  let B : ℂ → ℝ := fun _ => d
  have hb : HarmonicAt B 0 := harmonicAt_const d
  have haw : ContDiffAt ℝ 2 (A + w) 0 := hA.add hw.1
  have he := haw.laplacian_add hb.1
  rw [hA.laplacian_add hw.1, hw.2.eq_of_nhds, hb.2.eq_of_nhds] at he
  simp only [Pi.zero_apply, add_zero] at he
  have he' : 2 * nativeDiscLevi u x v = 2 * nativeDiscLevi (f ∘ g) x v :=
    (line_trace u x v hu).2.symm.trans (he.trans (line_trace _ x v hfg).2)
  rw [hlevi v] at he'
  exact mul_left_cancel₀ two_ne_zero he'

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_correction))

end DifferentialGeometry.PDE.RicciFlow
end
