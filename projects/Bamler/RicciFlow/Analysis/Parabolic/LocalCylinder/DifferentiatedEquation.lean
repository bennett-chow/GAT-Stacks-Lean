/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.MaximumPrinciple
import RicciFlow.Analysis.Parabolic.LocalCylinder.SpatialCommutator
import RicciFlow.Analysis.Calculus.TimeWithinDirectional

/-! # Differentiating the actual coordinate equation through the final time -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The actual equation for a fixed spatial derivative, retaining the derivatives
of the leading coefficients, drift and potential. Joint smoothness is required
only within the closed time slab and open spatial region. -/
theorem cylinderOperator_directional_of_equation
    {a b t : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (potential : ℝ → E → ℝ) (u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A t y i j) x)
    (hB : DifferentiableAt ℝ (drift t) x)
    (hpotential : DifferentiableAt ℝ (potential t) x)
    (heq : ∀ y ∈ U, cylinderOperator a b e A drift u t y = potential t y * u t y)
    (v : E) :
    cylinderOperator a b e A drift (fun s y => fderiv ℝ (u s) y v) t x =
      potential t x * fderiv ℝ (u t) x v +
      u t x * fderiv ℝ (potential t) x v +
      (∑ i, ∑ j, fderiv ℝ (fun y => A t y i j) x v *
        fderiv ℝ (fderiv ℝ (u t)) x (e i) (e j)) +
      fderiv ℝ (u t) x (fderiv ℝ (drift t) x v) := by
  have hJ := uniqueDiffOn_Icc hab
  have hacc : Icc a b ⊆ closure (interior (Icc a b)) := by
    rw [interior_Icc, closure_Ioo hab.ne]
  have hslice : ContDiffOn ℝ ∞ (u t) U :=
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  have hf : ContDiffAt ℝ 3 (u t) x :=
    (hslice.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hfd := hf.differentiableAt (by norm_num)
  have hdf := (hf.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hh (i j : ι) : DifferentiableAt ℝ
      (fun y => fderiv ℝ (fderiv ℝ (u t)) y (e i) (e j)) x :=
    ((((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hdif : DifferentiableAt ℝ
      (fun y => ∑ i, ∑ j, A t y i j * fderiv ℝ (fderiv ℝ (u t)) y (e i) (e j)) x :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (hA i j).fun_mul (hh i j)
  have hdrift : DifferentiableAt ℝ (fun y => fderiv ℝ (u t) y (drift t y)) x :=
    hdf.clm_apply hB
  have he : (fun y => derivWithin (fun s => u s y) (Icc a b) t) =ᶠ[𝓝 x]
      (fun y => ((∑ i, ∑ j, A t y i j * fderiv ℝ (fderiv ℝ (u t)) y (e i) (e j)) +
        fderiv ℝ (u t) y (drift t y)) + potential t y * u t y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have h := heq y hy
    unfold cylinderOperator at h
    linarith
  have he' := congrArg (fun L : E →L[ℝ] ℝ => L v) he.fderiv_eq
  rw [fderiv_fun_add (hdif.fun_add hdrift) (hpotential.fun_mul hfd),
    fderiv_fun_add hdif hdrift, fderiv_fun_mul hpotential hfd] at he'
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at he'
  rw [fderiv_diffusion_apply hf e (A t) hA,
    fderiv_drift_apply (hf.of_le (by norm_num)) (drift t) hB] at he'
  have htime := (hasDerivWithinAt_spatial_directional hJ hacc hU hu ht hx v).derivWithin
    (hJ t ht)
  unfold cylinderOperator
  rw [htime, he']
  ring

end RicciFlow.Analysis.Parabolic.LocalCylinder
