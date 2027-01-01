/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.Derivative
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Naturality
import DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Identities
import DifferentialGeometry.Geometry.Connection.LeviCivita.CovariantDerivative.Pointwise
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.Euclidean
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Defs
import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Flat metrics in moving shear coordinates -/

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow.Pullback DifferentialGeometry.PDE.DeTurck
open Bundle Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace RicciFlow.Geometry.ShearGauge

/-- Horizontal shear of the Euclidean plane, written as the complex plane over the reals. -/
def shear (f : ℝ → ℝ) (z : ℂ) : ℂ := z + (f z.im : ℝ)

-- BEGIN READER shear_comp
theorem shear_comp (f g : ℝ → ℝ) (z : ℂ) :
    shear f (shear g z) = shear (fun y => g y + f y) z := by
  simp [shear, add_assoc]
-- END READER shear_comp

/-- The inverse subtracts the same horizontal displacement. -/
def shearDiffeo (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ℂ ≃ₘ[ℝ] ℂ where
  toFun := shear f
  invFun := shear (-f)
  left_inv z := by simp [shear]
  right_inv z := by simp [shear]
  contMDiff_toFun := (contDiff_id.add (Complex.ofRealCLM.contDiff.comp
    (hf.comp Complex.imCLM.contDiff))).contMDiff
  contMDiff_invFun := (contDiff_id.add (Complex.ofRealCLM.contDiff.comp
    (hf.neg.comp Complex.imCLM.contDiff))).contMDiff

-- BEGIN READER shear_tangent
theorem shear_tangent {f : ℝ → ℝ} {p : ℝ} {z : ℂ} (hf : HasDerivAt f p z.im) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (shear f) z v = v + ((p * v.im : ℝ) : ℂ) := by
  have a := hf.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have b := Complex.ofRealCLM.hasFDerivAt.comp z a
  have c := (hasFDerivAt_id z).add b
  rw [mfderiv_eq_fderiv, show fderiv ℝ (shear f) z = _ from c.fderiv]
  rfl
-- END READER shear_tangent

/-- The smooth Riemannian metric obtained by pulling the Euclidean metric back. -/
def metric (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ :=
  Diffeomorph.pullbackMetric (euclideanMetric (E := ℂ)) (shearDiffeo f hf)

-- BEGIN READER shear_inner
theorem shear_inner {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {p : ℝ} {z : ℂ}
    (hd : HasDerivAt f p z.im) (v w : ℂ) :
    (metric f hf).inner z v w =
      (v.re + p * v.im) * (w.re + p * w.im) + v.im * w.im := by
  have h := pullbackMetric_inner_eq_inner_mfderiv
    (fun _ : ℝ => euclideanMetric (E := ℂ)) (fun _ => shearDiffeo f hf) z v w 0
  change (metric f hf).inner z v w = inner ℝ
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (shear f) z v)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (shear f) z w) at h
  rw [h, shear_tangent hd, shear_tangent hd]
  change ((w + ↑(p * w.im)) * star (v + ↑(p * v.im))).re = _
  simp [Complex.mul_re, mul_comm]

-- END READER shear_inner

-- BEGIN READER shear_ricci
theorem shear_ricci (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (z v w : ℂ) :
    ricciTensor (metric f hf) z v w = 0 := by
  unfold metric
  rw [ricciTensor_pullback (I := 𝓘(ℝ, ℂ)) (euclideanMetric (E := ℂ)) (shearDiffeo f hf) z v w]
  exact DifferentialGeometry.Geometry.euclideanMetric_ricciTensor _ _ _
-- END READER shear_ricci


open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

private theorem euclidean_derivative (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z v : ℂ) :
    (LeviCivita (I := 𝓘(ℝ, ℂ)) (euclideanMetric (E := ℂ))).toFun X z v =
      fderiv ℝ X z v := by
  let γ (t : ℝ) : ℂ := z + t • v
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have h₀ : γ 0 = z := by simp [γ]
  have hvel : HasDerivAt γ v 0 := by
    simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
  have hsec := ((contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (V := X)
    (x := γ 0)).2 hX.contDiffAt).mdifferentiableAt (by simp)
  have h := covDerivAlong_restrict_eq_leviCivita (I := 𝓘(ℝ, ℂ))
    (euclideanMetric (E := ℂ)) γ X 0 hγ.contMDiff hsec
  rw [covDerivAlong_euclideanMetric_eq_deriv] at h
  have hspeed : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 (1 : ℝ) = v := by
    rw [mfderiv_eq_fderiv, hvel.hasFDerivAt.fderiv]
    change (1 : ℝ) • v = v
    simp
  have htrace := ((hX.differentiable (by decide) (γ 0)).hasFDerivAt).comp_hasDerivAt 0 hvel
  change deriv (X ∘ γ) 0 = _ at h
  rw [htrace.deriv, hspeed, h₀] at h
  exact h.symm

/-- A constant vector in the Euclidean image, viewed before applying the shear. -/
def parallelField (f : ℝ → ℝ) (w z : ℂ) : ℂ := w - ((deriv f z.im * w.im : ℝ) : ℂ)

private theorem field_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (w : ℂ) :
    ContDiff ℝ ∞ (parallelField f w) := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  exact contDiff_const.sub (Complex.ofRealCLM.contDiff.comp
    ((hd.comp Complex.imCLM.contDiff).mul contDiff_const))

private theorem pushed_field {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (w : ℂ) :
    Diffeomorph.pushforward (shearDiffeo f hf) (parallelField f w) = (fun _ => w) := by
  funext u
  obtain ⟨z, rfl⟩ := (shearDiffeo f hf).surjective u
  refine (Diffeomorph.pushforward_image (shearDiffeo f hf) (parallelField f w) z).trans ?_
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (shear f) z (parallelField f w z) = w
  rw [shear_tangent ((hf.differentiable (by decide)) _).hasDerivAt]
  simp [parallelField]
  rfl

-- BEGIN READER connection_difference
theorem connection_difference {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z v w : ℂ) :
    connectionDifference (I := 𝓘(ℝ, ℂ)) (metric f hf) (euclideanMetric (E := ℂ))
        z (parallelField f w z) v =
      ((deriv (deriv f) z.im * v.im * w.im : ℝ) : ℂ) := by
  let X := parallelField f w
  have hX := field_smooth hf w
  have hsec := ((contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (V := X)
    (x := z)).2 hX.contDiffAt).mdifferentiableAt (by simp)
  have hpush := LeviCivita_covariantDerivative_pullback_pointwise
    (I := 𝓘(ℝ, ℂ)) (euclideanMetric (E := ℂ)) (shearDiffeo f hf) v hsec
  rw [show Diffeomorph.pushforward (shearDiffeo f hf) X = (fun _ => w) from
    pushed_field hf w] at hpush
  have hflat := euclidean_derivative (fun _ => w) contDiff_const ((shearDiffeo f hf) z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (shearDiffeo f hf) z v)
  have h := hpush.trans hflat
  rw [(hasFDerivAt_const w ((shearDiffeo f hf) z)).fderiv] at h
  have hz : (LeviCivita (I := 𝓘(ℝ, ℂ)) (metric f hf)).toFun X z v = 0 := by
    have inv := Diffeomorph.mfderiv_symm_self (shearDiffeo f hf) z
      ((LeviCivita (I := 𝓘(ℝ, ℂ)) (metric f hf)).toFun X z v)
    refine inv.symm.trans ?_
    let D := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (shearDiffeo f hf).symm ((shearDiffeo f hf) z)
    exact (congrArg D h).trans (map_zero D)
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have h1 := ((hd.differentiable (by decide) z.im).hasDerivAt).comp_hasFDerivAt z
    Complex.imCLM.hasFDerivAt
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp z (h1.mul_const w.im)
  have h3 := (hasFDerivAt_const w z).sub h2
  refine (connectionDifference_apply (I := 𝓘(ℝ, ℂ)) (metric f hf) (euclideanMetric (E := ℂ))
    hsec v).trans ?_
  have hbg := euclidean_derivative X hX z v
  rw [show fderiv ℝ X z = _ from h3.fderiv] at hbg
  exact (congrArg₂ (fun a b : ℂ => a - b) hz hbg).trans (by
    change 0 - (0 - ((w.im * (deriv (deriv f) z.im * v.im) : ℝ) : ℂ)) = _
    simp [mul_comm])
-- END READER connection_difference


private def basisVector (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

-- BEGIN READER shear_gauge_field
theorem shear_gauge_field {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    (deTurckVF (I := 𝓘(ℝ, ℂ)) (metric f hf) (euclideanMetric (E := ℂ))) z =
      ((deriv (deriv f) z.im : ℝ) : ℂ) := by
  let e := finCongr Complex.finrank_real_complex
  let F (i : Fin (Module.finrank ℝ ℂ)) := parallelField f (basisVector (e i)) z
  have hinner (i j : Fin 2) :
      (metric f hf).inner z (parallelField f (basisVector i) z)
        (parallelField f (basisVector j) z) = if i = j then 1 else 0 := by
    rw [shear_inner hf ((hf.differentiable (by decide)) _).hasDerivAt]
    fin_cases i <;> fin_cases j <;> simp [parallelField, basisVector]
  have hon i j : (metric f hf).inner z (F i) (F j) = if i = j then 1 else 0 := by
    simpa [F] using hinner (e i) (e j)
  refine (deTurckVF_eq_orthonormal_trace (I := 𝓘(ℝ, ℂ)) _ _ z F hon).trans ?_
  let entry (j : Fin 2) := connectionDifference (I := 𝓘(ℝ, ℂ)) (metric f hf)
    (euclideanMetric (E := ℂ)) z (parallelField f (basisVector j) z)
    (parallelField f (basisVector j) z)
  change (∑ i, entry (e i)) = _
  rw [Equiv.sum_comp e entry, Fin.sum_univ_two]
  unfold entry
  rw [connection_difference hf, connection_difference hf]
  change ((deriv (deriv f) z.im * (parallelField f (basisVector 0) z).im *
    (basisVector 0).im : ℝ) : ℂ) + ((deriv (deriv f) z.im *
    (parallelField f (basisVector 1) z).im * (basisVector 1).im : ℝ) : ℂ) = _
  simp [basisVector, parallelField]
-- END READER shear_gauge_field

-- BEGIN READER restore_initial_metric
theorem restore_initial_metric {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Diffeomorph.pullbackMetric (metric f hf) (shearDiffeo (g - f) (hg.sub hf)) = metric g hg := by
  unfold metric
  rw [Diffeomorph.pullbackMetric_trans]
  have eqv : (shearDiffeo (g - f) (hg.sub hf)).trans (shearDiffeo f hf) = shearDiffeo g hg := by
    ext z
    change shear f (shear (g - f) z) = shear g z
    rw [shear_comp]
    simp [shear]
  rw [eqv]
-- END READER restore_initial_metric


/-- Directional derivative of a horizontal vector field in the actual pulled-back metric. -/
private theorem horizontal_covariant {f a : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ContDiff ℝ ∞ a) (z v : ℂ) :
    (LeviCivita (I := 𝓘(ℝ, ℂ)) (metric f hf)).toFun
      (fun u : ℂ => ((a u.im : ℝ) : ℂ)) z v = ((deriv a z.im * v.im : ℝ) : ℂ) := by
  let X (u : ℂ) : ℂ := ((a u.im : ℝ) : ℂ)
  have hX : ContDiff ℝ ∞ X := Complex.ofRealCLM.contDiff.comp (ha.comp Complex.imCLM.contDiff)
  have hsec := ((contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (V := X)
    (x := z)).2 hX.contDiffAt).mdifferentiableAt (by simp)
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z
    (((ha.differentiable (by decide) z.im).hasDerivAt).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt)
  have hbg := euclidean_derivative X hX z v
  rw [show fderiv ℝ X z = _ from hd.fderiv] at hbg
  have hdiff := connection_difference hf z v (X z)
  have hid : parallelField f (X z) z = X z := by simp [parallelField, X]
  rw [hid] at hdiff
  have hz : connectionDifference (I := 𝓘(ℝ, ℂ)) (metric f hf) (euclideanMetric (E := ℂ))
      z (X z) v = 0 := hdiff.trans (by change (_ : ℂ) = 0; simp [X])
  have hsum := (connectionDifference_apply (I := 𝓘(ℝ, ℂ)) (metric f hf) (euclideanMetric (E := ℂ))
    hsec v).symm.trans hz
  exact (sub_eq_zero.mp hsum).trans hbg

-- BEGIN READER shear_rhs
theorem shear_rhs {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z v w : ℂ) :
    DifferentialGeometry.PDE.RicciFlow.deTurckRicciRHS (I := 𝓘(ℝ, ℂ)) (euclideanMetric (E := ℂ))
        (metric f hf) z v w =
      deriv (deriv (deriv f)) z.im *
        (v.im * (w.re + deriv f z.im * w.im) + (v.re + deriv f z.im * v.im) * w.im) := by
  let W := deTurckVF (I := 𝓘(ℝ, ℂ)) (metric f hf) (euclideanMetric (E := ℂ))
  have hW : (fun u : ℂ => W u) = (fun u => ((deriv (deriv f) u.im : ℝ) : ℂ)) :=
    funext (shear_gauge_field hf)
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have hcov (u : ℂ) :
      (LeviCivita (I := 𝓘(ℝ, ℂ)) (metric f hf)).toFun (fun x => W x) z u =
        ((deriv (deriv (deriv f)) z.im * u.im : ℝ) : ℂ) := by
    rw [hW]
    exact horizontal_covariant hf hdd z u
  refine (DifferentialGeometry.PDE.RicciFlow.deTurckRicciRHS_apply
    (I := 𝓘(ℝ, ℂ)) (euclideanMetric (E := ℂ)) (metric f hf) z v w).trans ?_
  rw [shear_ricci f hf z v w, mul_zero, zero_add]
  refine (cartan_formula_for_lie_deriv_metric (I := 𝓘(ℝ, ℂ)) (metric f hf) W z v w).trans ?_
  change (metric f hf).inner z
      ((LeviCivita (I := 𝓘(ℝ, ℂ)) (metric f hf)).toFun (fun x => W x) z v) w
    + (metric f hf).inner z v
      ((LeviCivita (I := 𝓘(ℝ, ℂ)) (metric f hf)).toFun (fun x => W x) z w) = _
  rw [hcov v, hcov w, shear_inner hf ((hf.differentiable (by decide)) _).hasDerivAt,
    shear_inner hf ((hf.differentiable (by decide)) _).hasDerivAt]
  simp
  ring
-- END READER shear_rhs

/-- A shear with one Fourier frequency on each horizontal period. -/
def wave (b k t y : ℝ) : ℝ := b * Real.exp (-(k ^ 2) * t) * Real.sin (k * y)

-- BEGIN READER periodic_wave
theorem periodic_wave (b : ℝ) (k : ℕ) (t y : ℝ) :
    wave b k t (y + 2 * Real.pi) = wave b k t y := by
  unfold wave
  rw [mul_add, Real.sin_add_nat_mul_two_pi]
-- END READER periodic_wave

-- BEGIN READER shear_heat
theorem shear_heat (b k t y : ℝ) :
    HasDerivAt (fun s => wave b k s y) (-(k ^ 2) * wave b k t y) t ∧
    deriv (deriv (wave b k t)) y = -(k ^ 2) * wave b k t y := by
  have time := (((((hasDerivAt_id t).const_mul (-(k ^ 2))).exp).const_mul b).mul_const
    (Real.sin (k * y)))
  have first (v : ℝ) := ((((hasDerivAt_id v).const_mul k).sin).const_mul
    (b * Real.exp (-(k ^ 2) * t)))
  have second := ((((hasDerivAt_id y).const_mul k).cos).const_mul
    (b * Real.exp (-(k ^ 2) * t) * k))
  constructor
  · exact time.congr_deriv (by dsimp [wave]; ring)
  · have e : deriv (wave b k t) = fun v => b * Real.exp (-(k ^ 2) * t) * k * Real.cos (k * v) := by
      funext v
      rw [show deriv (wave b k t) v = _ from (first v).deriv]
      simp
      ring
    simp only [id_eq] at second
    rw [e, second.deriv]
    simp [wave]
    ring
-- END READER shear_heat


-- BEGIN READER metric_heat_equation
theorem metric_heat_equation {f : ℝ → ℝ → ℝ} (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (t : ℝ) (z v w : ℂ)
    (hslope : HasDerivAt (fun s => deriv (f s) z.im)
      (deriv (deriv (deriv (f t))) z.im) t) :
    HasDerivAt (fun s => (metric (f s) (hf s)).inner z v w)
      (DifferentialGeometry.PDE.RicciFlow.deTurckRicciRHS (I := 𝓘(ℝ, ℂ))
        (euclideanMetric (E := ℂ)) (metric (f t) (hf t)) z v w) t := by
  have e (s : ℝ) := shear_inner (hf s) (z := z)
    (((hf s).differentiable (by decide)) z.im).hasDerivAt v w
  simp_rw [e, shear_rhs]
  have left := (hslope.mul_const v.im).const_add v.re
  have right := (hslope.mul_const w.im).const_add w.re
  exact ((left.mul right).add_const (v.im * w.im)).congr_deriv (by ring)
-- END READER metric_heat_equation

/-- Every spatial slice of a shear wave is smooth. -/
theorem wave_smooth (b k t : ℝ) : ContDiff ℝ ∞ (wave b k t) := by
  unfold wave
  fun_prop

private theorem wave_space (b k t y : ℝ) :
    HasDerivAt (wave b k t) (b * Real.exp (-(k ^ 2) * t) * k * Real.cos (k * y)) y := by
  have h := ((((hasDerivAt_id y).const_mul k).sin).const_mul (b * Real.exp (-(k ^ 2) * t)))
  exact h.congr_deriv (by dsimp; ring)

-- BEGIN READER fourier_deturck_flow
theorem fourier_deturck_flow (b k t : ℝ) (z v w : ℂ) :
    HasDerivAt (fun s => (metric (wave b k s) (wave_smooth b k s)).inner z v w)
      (DifferentialGeometry.PDE.RicciFlow.deTurckRicciRHS (I := 𝓘(ℝ, ℂ))
        (euclideanMetric (E := ℂ)) (metric (wave b k t) (wave_smooth b k t)) z v w) t := by
  apply metric_heat_equation
  have hsecond : deriv (deriv (wave b k t)) = fun y => -(k ^ 2) * wave b k t y :=
    funext fun y => (shear_heat b k t y).2
  have hthird := (wave_space b k t z.im).const_mul (-(k ^ 2))
  rw [hsecond, hthird.deriv]
  simp_rw [(wave_space b k _ z.im).deriv]
  have h := ((((((hasDerivAt_id t).const_mul (-(k ^ 2))).exp).const_mul b).mul_const k).mul_const
    (Real.cos (k * z.im)))
  exact h.congr_deriv (by dsimp; ring)
-- END READER fourier_deturck_flow

-- BEGIN READER inverse_gauge_velocity
theorem inverse_gauge_velocity (b k t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => shear (wave b k 0 - wave b k s) z)
      (-((deTurckVF (I := 𝓘(ℝ, ℂ)) (metric (wave b k t) (wave_smooth b k t))
        (euclideanMetric (E := ℂ))) (shear (wave b k 0 - wave b k t) z) : ℂ)) t := by
  rw [shear_gauge_field]
  have hy : (shear (wave b k 0 - wave b k t) z).im = z.im := by simp [shear]
  rw [hy, (shear_heat b k t z.im).2]
  have hv := (shear_heat b k t z.im).1
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hv.const_sub (wave b k 0 z.im))
  exact (h.const_add z).congr_deriv (by
    change (↑(-(-k ^ 2 * wave b k t z.im)) : ℂ) = -↑(-k ^ 2 * wave b k t z.im)
    push_cast
    ring)
-- END READER inverse_gauge_velocity

end RicciFlow.Geometry.ShearGauge
