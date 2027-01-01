/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.TimeJet.EndpointJets
import RicciFlow.Analysis.Parabolic.LocalCylinder.MaximumPrinciple
import RicciFlow.Analysis.Parabolic.LocalCylinder.SpatialCommutator
import RicciFlow.Analysis.Calculus.TimeWithinDirectional

/-! # Actual coordinate operator commutation with a spatial direction -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

private theorem directional_of_source
    {a b t : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (source : E → ℝ) (u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A t y i j) x)
    (hB : DifferentiableAt ℝ (drift t) x)
    (hsource : DifferentiableAt ℝ source x)
    (heq : ∀ y ∈ U, cylinderOperator a b e A drift u t y = source y)
    (v : E) :
    cylinderOperator a b e A drift (fun s y => fderiv ℝ (u s) y v) t x =
      fderiv ℝ source x v +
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
        fderiv ℝ (u t) y (drift t y)) + source y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have h := heq y hy
    unfold cylinderOperator at h
    linarith
  have he' := congrArg (fun L : E →L[ℝ] ℝ => L v) he.fderiv_eq
  rw [fderiv_fun_add (hdif.fun_add hdrift) hsource,
    fderiv_fun_add hdif hdrift] at he'
  simp only [_root_.add_apply] at he'
  rw [fderiv_diffusion_apply hf e (A t) hA,
    fderiv_drift_apply (hf.of_le (by norm_num)) (drift t) hB] at he'
  have htime := (hasDerivWithinAt_spatial_directional hJ hacc hU hu ht hx v).derivWithin
    (hJ t ht)
  unfold cylinderOperator
  rw [htime, he']
  ring



/-- The actual coordinate operator commutes with one fixed spatial direction
up to the exact leading-coefficient and drift commutators. No equation or
source estimate is assumed. The available top time is included. -/
theorem cylinderOperator_directional_commutator
    {a b t : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A t y i j) x)
    (hB : DifferentiableAt ℝ (drift t) x) (v : E) :
    cylinderOperator a b e A drift (fun s y => fderiv ℝ (u s) y v) t x =
      fderiv ℝ (fun y => cylinderOperator a b e A drift u t y) x v +
      (∑ i, ∑ j, fderiv ℝ (fun y => A t y i j) x v *
        fderiv ℝ (fderiv ℝ (u t)) x (e i) (e j)) +
      fderiv ℝ (u t) x (fderiv ℝ (drift t) x v) := by
  have hdt : ContDiffOn ℝ ∞
      (fun p : ℝ × E => derivWithin (fun s => u s p.2) (Icc a b) p.1) (Icc a b ×ˢ U) := by
    simpa only [iteratedDerivWithin_one] using
      DifferentialGeometry.Analysis.time_iteratedDerivWithin_contDiffOn
        (uniqueDiffOn_Icc hab) hU hu 1
  have hds : DifferentiableAt ℝ (fun y => derivWithin (fun s => u s y) (Icc a b) t) x :=
    ((hdt.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hs : ContDiffAt ℝ 3 (u t) x :=
    ((hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hH (i j : ι) : DifferentiableAt ℝ
      (fun y => fderiv ℝ (fderiv ℝ (u t)) y (e i) (e j)) x :=
    ((((hs.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hdiff : DifferentiableAt ℝ
      (fun y => ∑ i, ∑ j, A t y i j * fderiv ℝ (fderiv ℝ (u t)) y (e i) (e j)) x :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (hA i j).fun_mul (hH i j)
  have hdb : DifferentiableAt ℝ (fun y => fderiv ℝ (u t) y (drift t y)) x :=
    ((hs.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).clm_apply hB
  exact directional_of_source hab hU e A drift
    (fun y => cylinderOperator a b e A drift u t y) u hu ht hx hA hB
    ((hds.fun_sub hdiff).fun_sub hdb) (fun _ _ => rfl) v

/-- Equality on the actual closed time slab and an open spatial neighborhood
preserves the actual coordinate operator at every point of that domain. -/
theorem cylinderOperator_congr_on
    {a b t : ℝ} {U : Set E} (hU : IsOpen U)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u v : ℝ → E → ℝ)
    (heq : ∀ s ∈ Icc a b, ∀ y ∈ U, u s y = v s y)
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U) :
    cylinderOperator a b e A drift u t x = cylinderOperator a b e A drift v t x := by
  have htime := derivWithin_congr (fun s hs => heq s hs x hx) (heq t ht x hx)
  have hspace : u t =ᶠ[𝓝 x] v t := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq t ht y hy
  unfold cylinderOperator
  rw [htime, hspace.fderiv_eq, hspace.fderiv.fderiv_eq]

end RicciFlow.Analysis.Parabolic.LocalCylinder
