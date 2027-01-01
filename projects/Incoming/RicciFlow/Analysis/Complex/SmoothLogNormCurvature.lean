/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import DifferentialGeometry.Tensor.Exterior.Model

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth local logarithmic curvature

Real alternating differential forms with dᶜφ(v) = -Dφ(iv)/2. The local
Hermitian norm and its regularization use actual derivatives throughout.
-/
noncomputable section
open Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology
namespace DifferentialGeometry.ComplexDifferential

/-- The fixed finite-dimensional complex Euclidean model, with its native real restriction. -/
abbrev Model (n : ℕ) := EuclideanSpace ℂ (Fin n)
/-- Native real continuous alternating forms on the complex Euclidean model. -/
abbrev RealForm (n k : ℕ) := Model n [⋀^Fin k]→L[ℝ] ℝ

/-- Actual multiplication by i on the real scalar restriction. -/
def complexJ (n : ℕ) : Model n →L[ℝ] Model n :=
  (Complex.I • ContinuousLinearMap.id ℂ (Model n)).restrictScalars ℝ

/-- The fixed real-linear operation from a covector to its dᶜ 1-form. -/
def dCMap (n : ℕ) : (Model n →L[ℝ] ℝ) →L[ℝ] RealForm n 1 :=
  (- (1 / 2 : ℝ)) •
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap ∘L
      (ContinuousLinearMap.compL ℝ (Model n) (Model n) ℝ).flip (complexJ n))

/-- Real derivative, with the normalization of dᶜ fixed in dCMap. -/
def dC {n : ℕ} (φ : Model n → ℝ) (x : Model n) : RealForm n 1 :=
  dCMap n (fderiv ℝ φ x)

/-- Antisymmetrization of the actual second real derivative, not a supplied form. -/
def ddC {n : ℕ} (φ : Model n → ℝ) (x : Model n) : RealForm n 2 :=
  alternatizeUncurryFin (dCMap n ∘L fderiv ℝ (fderiv ℝ φ) x)

/-- The actual squared norm in a smooth local Hermitian weight. -/
def weightedNorm {n : ℕ} (f : Model n → ℂ) (ψ : Model n → ℝ) (x : Model n) : ℝ :=
  Real.exp (-ψ x) * Complex.normSq (f x)

/-- The genuine (1, 0) covariant coefficient of the local holomorphic section. -/
def covariantCoefficient {n : ℕ} (f : Model n → ℂ) (ψ : Model n → ℝ)
    (x v : Model n) : ℂ :=
  fderiv ℂ f x v - (f x / 2) *
    ((fderiv ℝ ψ x v : ℂ) - Complex.I * (fderiv ℝ ψ x (complexJ n v) : ℂ))

/-- The exact smooth regularized curvature expression. -/
def regularizedCurvature {n : ℕ} (f : Model n → ℂ) (ψ : Model n → ℝ)
    (ε : ℝ) (x : Model n) : RealForm n 2 :=
  ddC (fun y => Real.log (weightedNorm f ψ y + ε)) x +
    (weightedNorm f ψ x / (weightedNorm f ψ x + ε)) • ddC ψ x

/-- The real complex structure is literal multiplication by i. -/
@[simp] theorem complexJ_apply (n : ℕ) (v : Model n) :
    complexJ n v = Complex.I • v := rfl

/-- Applying the complex structure twice negates a tangent vector. -/
theorem complexJ_complexJ (n : ℕ) (v : Model n) :
    complexJ n (complexJ n v) = -v := by
  simp [smul_smul]

/-- The complex structure preserves the Euclidean norm. -/
theorem norm_complexJ (n : ℕ) (v : Model n) : ‖complexJ n v‖ = ‖v‖ := by
  simp [norm_smul]

private theorem dCMap_apply (n : ℕ) (L : Model n →L[ℝ] ℝ) (v : Fin 1 → Model n) :
    dCMap n L v = -L (complexJ n (v 0)) / 2 := by
  simp [dCMap, ofSubsingletonLIE, ContinuousLinearMap.compL, ContinuousLinearMap.flip]
  ring

/-- Evaluation of the native real one-form. -/
theorem dC_apply {n : ℕ} (φ : Model n → ℝ) (x v : Model n) :
    dC φ x ![v] = -fderiv ℝ φ x (complexJ n v) / 2 := by
  simp [dC, dCMap_apply]

/-- Evaluation of the actual alternating real Hessian. -/
theorem ddC_apply {n : ℕ} (φ : Model n → ℝ) (x v w : Model n) :
    ddC φ x ![v, w] =
      -((fderiv ℝ (fderiv ℝ φ) x v) (complexJ n w) -
        (fderiv ℝ (fderiv ℝ φ) x w) (complexJ n v)) / 2 := by
  simp [ddC, alternatizeUncurryFin_apply, Fin.sum_univ_two, dCMap_apply,
    Fin.removeNth]
  ring

/-- Locality of the real one-form, without representative regularity assumptions. -/
theorem dC_congr {n : ℕ} {φ ψ : Model n → ℝ} {x : Model n}
    (h : φ =ᶠ[𝓝 x] ψ) : dC φ x = dC ψ x := by
  rw [dC, dC, h.fderiv_eq]

/-- Locality of the alternating Hessian. -/
theorem ddC_congr {n : ℕ} {φ ψ : Model n → ℝ} {x : Model n}
    (h : φ =ᶠ[𝓝 x] ψ) : ddC φ x = ddC ψ x := by
  rw [ddC, ddC, h.fderiv.fderiv_eq]

/-- Smoothness of the native dᶜ one-form on an arbitrary open domain. -/
theorem contDiffOn_dC {n : ℕ} {Ω : Set (Model n)} {φ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) : ContDiffOn ℝ ∞ (dC φ) Ω :=
  (dCMap n).contDiff.comp_contDiffOn (hφ.fderiv_of_isOpen hΩ (by simp))

/-- Smoothness of the actual alternating Hessian on an open domain. -/
theorem contDiffOn_ddC {n : ℕ} {Ω : Set (Model n)} {φ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) : ContDiffOn ℝ ∞ (ddC φ) Ω := by
  have hH := (hφ.fderiv_of_isOpen hΩ (m := ∞) (by simp)).fderiv_of_isOpen hΩ
    (m := ∞) (by simp)
  change ContDiffOn ℝ ∞ (fun x => alternatizeUncurryFinCLM ℝ (Model n) ℝ
    (dCMap n ∘L fderiv ℝ (fderiv ℝ φ) x)) Ω
  exact (alternatizeUncurryFinCLM ℝ (Model n) ℝ).contDiff.comp_contDiffOn
    (contDiffOn_const.clm_comp hH)

/-- The Hessian construction is the genuine exterior derivative of dᶜ. -/
theorem ddC_eq_extDeriv {n : ℕ} {φ : Model n → ℝ} {x : Model n}
    (hφ : ContDiffAt ℝ ∞ φ x) : ddC φ x = _root_.extDeriv (dC φ) x := by
  unfold ddC _root_.extDeriv dC
  congr 1
  exact ((dCMap n).hasFDerivAt.comp x
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv.symm

/-- Closedness is inherited from the actual exterior derivative complex. -/
theorem extDeriv_ddC {n : ℕ} {Ω : Set (Model n)} {φ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) {x : Model n} (hx : x ∈ Ω) :
    _root_.extDeriv (ddC φ) x = 0 := by
  have hEq : ddC φ =ᶠ[𝓝 x] _root_.extDeriv (dC φ) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact ddC_eq_extDeriv (hφ.contDiffAt (hΩ.mem_nhds hy))
  rw [hEq.extDeriv_eq]
  exact extDeriv_extDeriv_apply
    ((contDiffOn_dC hΩ hφ).contDiffAt (hΩ.mem_nhds hx)) (by simp)

/-- Real Hessian symmetry makes ddᶜ a form of type (1, 1). -/
theorem ddC_complexJ {n : ℕ} {φ : Model n → ℝ} {x : Model n}
    (hφ : ContDiffAt ℝ ∞ φ x) (v w : Model n) :
    ddC φ x ![complexJ n v, complexJ n w] = ddC φ x ![v, w] := by
  have hs := hφ.isSymmSndFDerivAt (by simp)
  simp only [ddC_apply, complexJ_complexJ, map_neg]
  rw [hs (complexJ n v) w, hs (complexJ n w) v]
  ring

/-- The diagonal complex direction is half the two-direction real Hessian trace. -/
theorem ddC_complex_diagonal {n : ℕ} (φ : Model n → ℝ) (x v : Model n) :
    ddC φ x ![v, complexJ n v] =
      ((fderiv ℝ (fderiv ℝ φ) x v) v +
        (fderiv ℝ (fderiv ℝ φ) x (complexJ n v)) (complexJ n v)) / 2 := by
  simp only [ddC_apply, complexJ_complexJ, map_neg]
  ring

/-- Normalization: ddᶜ of the squared Euclidean norm evaluates to twice the squared norm. -/
theorem ddC_norm_sq {n : ℕ} (x v : Model n) :
    ddC (fun y : Model n => ‖y‖ ^ 2) x ![v, complexJ n v] = 2 * ‖v‖ ^ 2 := by
  rw [ddC_complex_diagonal, fderiv_norm_sq]
  have hH : fderiv ℝ (2 • ⇑(innerSL ℝ (E := Model n))) x =
      2 • innerSL ℝ := by
    change fderiv ℝ (⇑(2 • innerSL ℝ (E := Model n))) x = _
    exact (2 • innerSL ℝ (E := Model n)).fderiv
  rw [hH]
  simp only [two_smul, _root_.add_apply]
  change ((inner ℝ v v + inner ℝ v v) +
    (inner ℝ (complexJ n v) (complexJ n v) +
      inner ℝ (complexJ n v) (complexJ n v))) / 2 = _
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_complexJ]
  ring

/-- Real scalar linearity of dᶜ. -/
theorem dC_smul {n : ℕ} (c : ℝ) (φ : Model n → ℝ) (x : Model n) :
    dC (c • φ) x = c • dC φ x := by
  simp [dC, fderiv_const_smul_field]

/-- Real scalar linearity of ddᶜ. -/
theorem ddC_smul {n : ℕ} (c : ℝ) (φ : Model n → ℝ) (x : Model n) :
    ddC (c • φ) x = c • ddC φ x := by
  simp [ddC, fderiv_const_smul_field]

/-- Constants have zero dᶜ. -/
@[simp] theorem dC_const {n : ℕ} (c : ℝ) (x : Model n) :
    dC (fun _ : Model n => c) x = 0 := by
  simp [dC]

/-- Constants have zero ddᶜ. -/
@[simp] theorem ddC_const {n : ℕ} (c : ℝ) (x : Model n) :
    ddC (fun _ : Model n => c) x = 0 := by
  have hzero : alternatizeUncurryFin (0 : Model n →L[ℝ] RealForm n 1) = 0 :=
    (alternatizeUncurryFinCLM ℝ (Model n) ℝ).map_zero
  simpa [ddC] using hzero

/-- Additivity on differentiable functions. -/
theorem dC_add {n : ℕ} {φ ψ : Model n → ℝ} {x : Model n}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    dC (φ + ψ) x = dC φ x + dC ψ x := by
  simp [dC, fderiv_add hφ hψ]

/-- Local additivity of the actual exterior Hessian. -/
theorem ddC_add {n : ℕ} {Ω : Set (Model n)} {φ ψ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {x : Model n} (hx : x ∈ Ω) : ddC (φ + ψ) x = ddC φ x + ddC ψ x := by
  have hEq : dC (φ + ψ) =ᶠ[𝓝 x] dC φ + dC ψ := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact dC_add ((hφ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
      ((hψ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
  have hadd : ContDiffAt ℝ ∞ (φ + ψ) x :=
    (hφ.add hψ).contDiffAt (hΩ.mem_nhds hx)
  rw [ddC_eq_extDeriv hadd, hEq.extDeriv_eq,
    extDeriv_add
      (((contDiffOn_dC hΩ hφ).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
      (((contDiffOn_dC hΩ hψ).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)),
    ← ddC_eq_extDeriv (hφ.contDiffAt (hΩ.mem_nhds hx)),
    ← ddC_eq_extDeriv (hψ.contDiffAt (hΩ.mem_nhds hx))]

private theorem real_fderiv_complexJ {m n : ℕ} {F : Model m → Model n}
    {x : Model m} (hF : DifferentiableAt ℂ F x) (v : Model m) :
    fderiv ℝ F x (complexJ m v) = complexJ n (fderiv ℝ F x v) := by
  rw [hF.fderiv_restrictScalars ℝ]
  simp [complexJ_apply]

/-- Pullback of dᶜ by an actual complex differentiable map. -/
theorem dC_pullback {m n : ℕ} {F : Model m → Model n} {φ : Model n → ℝ}
    {x : Model m} (hF : DifferentiableAt ℂ F x) (hφ : DifferentiableAt ℝ φ (F x)) :
    dC (φ ∘ F) x = (dC φ (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
  ext v
  simp only [dC, dCMap_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_apply]
  rw [fderiv_comp x hφ (hF.restrictScalars ℝ)]
  simp only [ContinuousLinearMap.comp_apply, real_fderiv_complexJ hF]

/-- Holomorphic pullback of ddᶜ, through the native exterior derivative pullback theorem. -/
theorem ddC_pullback {m n : ℕ} {Ω : Set (Model m)} {Λ : Set (Model n)}
    {F : Model m → Model n} {φ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hΛ : IsOpen Λ) (hF : ContDiffOn ℂ ∞ F Ω)
    (hmap : MapsTo F Ω Λ) (hφ : ContDiffOn ℝ ∞ φ Λ)
    {x : Model m} (hx : x ∈ Ω) :
    ddC (φ ∘ F) x = (ddC φ (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
  have hFr : ContDiffOn ℝ ∞ F Ω := hF.restrict_scalars ℝ
  have hEq : dC (φ ∘ F) =ᶠ[𝓝 x]
      (fun y => (dC φ (F y)).compContinuousLinearMap (fderiv ℝ F y)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact dC_pullback ((hF.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
      ((hφ.contDiffAt (hΛ.mem_nhds (hmap hy))).differentiableAt (by simp))
  rw [ddC_eq_extDeriv ((hφ.comp hFr hmap).contDiffAt (hΩ.mem_nhds hx)),
    hEq.extDeriv_eq, extDeriv_pullback
      (((contDiffOn_dC hΛ hφ).contDiffAt (hΛ.mem_nhds (hmap hx))).differentiableAt
        (by simp))
      (hFr.contDiffAt (hΩ.mem_nhds hx)) (by simp),
    ← ddC_eq_extDeriv (hφ.contDiffAt (hΛ.mem_nhds (hmap hx)))]

private theorem hessian_eval {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Model n → F} {x : Model n}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v w : Model n) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  rw [fderiv_clm_apply hf (differentiableAt_const w)]
  simp

private theorem hasFDerivAt_direction {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Model n → F} {x : Model n}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (w : Model n) :
    HasFDerivAt (fun y => fderiv ℝ f y w) (fderiv ℝ (fderiv ℝ f) x |>.flip w) x := by
  simpa using hf.hasFDerivAt.clm_apply (hasFDerivAt_const w x)

private theorem hessian_mul {n : ℕ} {Ω : Set (Model n)} {f g : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    {x : Model n} (hx : x ∈ Ω) (v w : Model n) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x v w =
      f x * fderiv ℝ (fderiv ℝ g) x v w +
      g x * fderiv ℝ (fderiv ℝ f) x v w +
      fderiv ℝ f x v * fderiv ℝ g x w +
      fderiv ℝ g x v * fderiv ℝ f x w := by
  have hfx := hf.contDiffAt (hΩ.mem_nhds hx)
  have hgx := hg.contDiffAt (hΩ.mem_nhds hx)
  have hdf := (hfx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hdg := (hgx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hEq : (fun y => fderiv ℝ (fun z => f z * g z) y w) =ᶠ[𝓝 x]
      (fun y => f y * fderiv ℝ g y w + g y * fderiv ℝ f y w) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [fderiv_fun_mul
      ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))]
    simp
  rw [hessian_eval (((hfx.mul hgx).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)) v w, hEq.fderiv_eq]
  rw [(((hfx.differentiableAt (by simp)).hasFDerivAt.fun_mul
      (hasFDerivAt_direction hdg w)).fun_add
    ((hgx.differentiableAt (by simp)).hasFDerivAt.fun_mul
      (hasFDerivAt_direction hdf w))).fderiv]
  simp
  ring

private theorem hessian_exp {n : ℕ} {Ω : Set (Model n)} {f : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) {x : Model n} (hx : x ∈ Ω)
    (v w : Model n) :
    fderiv ℝ (fderiv ℝ (fun y => Real.exp (f y))) x v w =
      Real.exp (f x) * (fderiv ℝ (fderiv ℝ f) x v w +
        fderiv ℝ f x v * fderiv ℝ f x w) := by
  have hfx := hf.contDiffAt (hΩ.mem_nhds hx)
  have hdf := (hfx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hEq : (fun y => fderiv ℝ (fun z => Real.exp (f z)) y w) =ᶠ[𝓝 x]
      (fun y => Real.exp (f y) * fderiv ℝ f y w) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [fderiv_exp ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))]
    simp
  rw [hessian_eval ((hfx.exp.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)) v w, hEq.fderiv_eq,
    (((hfx.differentiableAt (by simp)).hasFDerivAt.exp).fun_mul
      (hasFDerivAt_direction hdf w)).fderiv]
  simp
  ring

private theorem hessian_norm_sq {n : ℕ} {Ω : Set (Model n)} {f : Model n → ℂ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) {x : Model n} (hx : x ∈ Ω)
    (v w : Model n) :
    fderiv ℝ (fderiv ℝ (fun y => ‖f y‖ ^ 2)) x v w =
      2 * inner ℝ (f x) (fderiv ℝ (fderiv ℝ f) x v w) +
      2 * inner ℝ (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  have hfx := hf.contDiffAt (hΩ.mem_nhds hx)
  have hdf := (hfx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hEq : (fun y => fderiv ℝ (fun z => ‖f z‖ ^ 2) y w) =ᶠ[𝓝 x]
      (fun y => 2 * inner ℝ (f y) (fderiv ℝ f y w)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.norm_sq.fderiv]
    simp [innerSL_apply_apply, mul_add]
  rw [hessian_eval (((hfx.norm_sq ℂ).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)) v w, hEq.fderiv_eq]
  have hd := ((hfx.differentiableAt (by simp)).hasFDerivAt.inner ℝ
    (hasFDerivAt_direction hdf w)).const_mul 2
  rw [hd.fderiv]
  simp [fderivInnerCLM_apply]
  ring

private theorem holomorphic_hessian_JJ {n : ℕ} {f : Model n → ℂ} {x : Model n}
    (hf : ContDiffAt ℂ ∞ f x) (v : Model n) :
    fderiv ℝ (fderiv ℝ f) x (complexJ n v) (complexJ n v) =
      -fderiv ℝ (fderiv ℝ f) x v v := by
  have hrestrict := (hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).restrictScalars_iteratedFDeriv
    (𝕜 := ℝ)
  have hv := congrArg (fun T => T ![v, v]) hrestrict
  have hJ := congrArg (fun T => T ![complexJ n v, complexJ n v]) hrestrict
  simp only [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv hJ
  rw [← hJ, ← hv]
  simp [complexJ_apply, ← mul_assoc]

private theorem hessian_log {n : ℕ} {Ω : Set (Model n)} {f : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hne : ∀ y ∈ Ω, f y ≠ 0)
    {x : Model n} (hx : x ∈ Ω) (v w : Model n) :
    fderiv ℝ (fderiv ℝ (fun y => Real.log (f y))) x v w =
      fderiv ℝ (fderiv ℝ f) x v w / f x -
      fderiv ℝ f x v * fderiv ℝ f x w / (f x) ^ 2 := by
  have hfx := hf.contDiffAt (hΩ.mem_nhds hx)
  have hdf := (hfx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hEq : (fun y => fderiv ℝ (fun z => Real.log (f z)) y w) =ᶠ[𝓝 x]
      (fun y => (f y)⁻¹ * fderiv ℝ f y w) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [fderiv.log ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)) (hne y hy)]
    simp
  rw [hessian_eval (((hfx.log (hne x hx)).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)) v w, hEq.fderiv_eq]
  have hi := (hasDerivAt_inv (hne x hx)).comp_hasFDerivAt x
    (hfx.differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (fun y => (f y)⁻¹) _ x at hi
  rw [(hi.fun_mul (hasFDerivAt_direction hdf w)).fderiv]
  simp [div_eq_mul_inv]
  ring

/-- Smoothness of the actual weighted squared norm. -/
theorem contDiffOn_weightedNorm {n : ℕ} {Ω : Set (Model n)}
    {f : Model n → ℂ} {ψ : Model n → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    ContDiffOn ℝ ∞ (weightedNorm f ψ) Ω := by
  change ContDiffOn ℝ ∞ (fun x => Real.exp (-ψ x) * Complex.normSq (f x)) Ω
  simpa only [Complex.normSq_eq_norm_sq] using
    hψ.neg.exp.mul ((hf.restrict_scalars ℝ).norm_sq ℂ)

/-- The local Hermitian norm is nonnegative without any curvature assumption. -/
theorem weightedNorm_nonneg {n : ℕ} (f : Model n → ℂ) (ψ : Model n → ℝ) (x : Model n) :
    0 ≤ weightedNorm f ψ x := mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)

/-- A positive smooth weight does not change the zero set of the section. -/
@[simp] theorem weightedNorm_eq_zero {n : ℕ} (f : Model n → ℂ) (ψ : Model n → ℝ)
    (x : Model n) : weightedNorm f ψ x = 0 ↔ f x = 0 := by
  simp [weightedNorm, Real.exp_ne_zero]

private theorem fderiv_weightedNorm_apply {n : ℕ} {f : Model n → ℂ}
    {ψ : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℂ f x) (hψ : DifferentiableAt ℝ ψ x) (v : Model n) :
    fderiv ℝ (weightedNorm f ψ) x v = Real.exp (-ψ x) *
      (2 * inner ℝ (f x) (fderiv ℂ f x v) - Complex.normSq (f x) * fderiv ℝ ψ x v) := by
  have hnorm := (hf.restrictScalars ℝ).hasFDerivAt.norm_sq
  have he := hψ.hasFDerivAt.neg.exp
  have hr := he.fun_mul hnorm
  change HasFDerivAt (fun y => Real.exp (-ψ y) * ‖f y‖ ^ 2) _ x at hr
  have heq : weightedNorm f ψ = fun y => Real.exp (-ψ y) * ‖f y‖ ^ 2 := by
    ext y
    simp [weightedNorm, Complex.normSq_eq_norm_sq]
  rw [heq, hr.fderiv, hf.fderiv_restrictScalars ℝ]
  simp [innerSL_apply_apply, Complex.normSq_eq_norm_sq]
  ring

private theorem ddC_mul_diagonal {n : ℕ} {Ω : Set (Model n)} {f g : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    {x : Model n} (hx : x ∈ Ω) (v : Model n) :
    ddC (fun y => f y * g y) x ![v, complexJ n v] =
      f x * ddC g x ![v, complexJ n v] + g x * ddC f x ![v, complexJ n v] +
      fderiv ℝ f x v * fderiv ℝ g x v +
      fderiv ℝ f x (complexJ n v) * fderiv ℝ g x (complexJ n v) := by
  simp only [ddC_complex_diagonal, hessian_mul hΩ hf hg hx]
  ring

private theorem ddC_exp_diagonal {n : ℕ} {Ω : Set (Model n)} {f : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) {x : Model n} (hx : x ∈ Ω)
    (v : Model n) :
    ddC (fun y => Real.exp (f y)) x ![v, complexJ n v] =
      Real.exp (f x) * (ddC f x ![v, complexJ n v] +
        (fderiv ℝ f x v ^ 2 + fderiv ℝ f x (complexJ n v) ^ 2) / 2) := by
  simp only [ddC_complex_diagonal, hessian_exp hΩ hf hx]
  ring

private theorem ddC_log_diagonal {n : ℕ} {Ω : Set (Model n)} {f : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hne : ∀ y ∈ Ω, f y ≠ 0)
    {x : Model n} (hx : x ∈ Ω) (v : Model n) :
    ddC (fun y => Real.log (f y)) x ![v, complexJ n v] =
      ddC f x ![v, complexJ n v] / f x -
        (fderiv ℝ f x v ^ 2 + fderiv ℝ f x (complexJ n v) ^ 2) / (2 * f x ^ 2) := by
  simp only [ddC_complex_diagonal, hessian_log hΩ hf hne hx]
  ring

private theorem ddC_holomorphic_norm_sq {n : ℕ} {Ω : Set (Model n)} {f : Model n → ℂ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℂ ∞ f Ω) {x : Model n} (hx : x ∈ Ω)
    (v : Model n) :
    ddC (fun y => ‖f y‖ ^ 2) x ![v, complexJ n v] = 2 * ‖fderiv ℂ f x v‖ ^ 2 := by
  have hfx := hf.contDiffAt (hΩ.mem_nhds hx)
  rw [ddC_complex_diagonal,
    hessian_norm_sq hΩ (hf.restrict_scalars ℝ) hx,
    hessian_norm_sq hΩ (hf.restrict_scalars ℝ) hx,
    holomorphic_hessian_JJ hfx v,
    (hfx.differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  simp [complexJ_apply]
  ring

private theorem hermitian_square_identity (f z : ℂ) (a b : ℝ) :
    2 * ‖z - (f / 2) * ((a : ℂ) - Complex.I * (b : ℂ))‖ ^ 2 =
      2 * ‖z‖ ^ 2 + Complex.normSq f * (a ^ 2 + b ^ 2) / 2 -
      2 * a * inner ℝ f z - 2 * b * inner ℝ f (Complex.I * z) := by
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.inner]
  ring

private theorem covector_square_identity (f z : ℂ) (a b : ℝ) :
    (2 * inner ℝ f z - Complex.normSq f * a) ^ 2 +
      (2 * inner ℝ f (Complex.I * z) - Complex.normSq f * b) ^ 2 =
      4 * Complex.normSq f * ‖z - (f / 2) * ((a : ℂ) - Complex.I * (b : ℂ))‖ ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.inner]
  ring

private theorem ddC_weightedNorm_diagonal {n : ℕ} {Ω : Set (Model n)}
    {f : Model n → ℂ} {ψ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {x : Model n} (hx : x ∈ Ω) (v : Model n) :
    ddC (weightedNorm f ψ) x ![v, complexJ n v] =
      2 * Real.exp (-ψ x) * ‖covariantCoefficient f ψ x v‖ ^ 2 -
      weightedNorm f ψ x * ddC ψ x ![v, complexJ n v] := by
  have hfx := (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hψx := (hψ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have heq : weightedNorm f ψ = fun y => Real.exp (-ψ y) * ‖f y‖ ^ 2 := by
    ext y
    simp [weightedNorm, Complex.normSq_eq_norm_sq]
  rw [heq, ddC_mul_diagonal hΩ hψ.neg.exp ((hf.restrict_scalars ℝ).norm_sq ℂ) hx,
    ddC_holomorphic_norm_sq hΩ hf hx,
    ddC_exp_diagonal hΩ hψ.neg hx]
  have hneg : ddC (fun y => -ψ y) x = -ddC ψ x := by
    have he : (-1 : ℝ) • ψ = (fun y => -ψ y) := by
      funext y
      simp
    have hh := ddC_smul (-1 : ℝ) ψ x
    rw [he] at hh
    simpa only [neg_one_smul] using hh
  have hψnegx : DifferentiableAt ℝ (fun y => -ψ y) x := hψx.neg
  rw [hneg]
  simp only [fderiv_exp hψnegx, fderiv_fun_neg, _root_.neg_apply,
    ContinuousAlternatingMap.neg_apply, _root_.smul_apply, smul_eq_mul]
  rw [(hfx.restrictScalars ℝ).hasFDerivAt.norm_sq.fderiv, hfx.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.comp_apply,
    two_smul, _root_.add_apply]
  rw [show 2 * Real.exp (-ψ x) * ‖covariantCoefficient f ψ x v‖ ^ 2 =
      Real.exp (-ψ x) * (2 * ‖covariantCoefficient f ψ x v‖ ^ 2) by ring]
  have hsq := hermitian_square_identity (f x) (fderiv ℂ f x v)
    (fderiv ℝ ψ x v) (fderiv ℝ ψ x (complexJ n v))
  change 2 * ‖covariantCoefficient f ψ x v‖ ^ 2 = _ at hsq
  rw [hsq]
  simp [complexJ_apply, Complex.normSq_eq_norm_sq, innerSL_apply_apply]
  ring

private theorem weightedNorm_differential_square {n : ℕ} {f : Model n → ℂ}
    {ψ : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℂ f x) (hψ : DifferentiableAt ℝ ψ x) (v : Model n) :
    fderiv ℝ (weightedNorm f ψ) x v ^ 2 +
      fderiv ℝ (weightedNorm f ψ) x (complexJ n v) ^ 2 =
      4 * weightedNorm f ψ x * Real.exp (-ψ x) * ‖covariantCoefficient f ψ x v‖ ^ 2 := by
  rw [fderiv_weightedNorm_apply hf hψ, fderiv_weightedNorm_apply hf hψ]
  simp only [complexJ_apply, map_smul, smul_eq_mul]
  have hsq := covector_square_identity (f x) (fderiv ℂ f x v)
    (fderiv ℝ ψ x v) (fderiv ℝ ψ x (complexJ n v))
  change _ = 4 * Complex.normSq (f x) * ‖covariantCoefficient f ψ x v‖ ^ 2 at hsq
  dsimp only [complexJ_apply] at hsq
  dsimp only [weightedNorm]
  linear_combination Real.exp (-ψ x) ^ 2 * hsq

private theorem ddC_add_const {n : ℕ} (φ : Model n → ℝ) (c : ℝ) (x : Model n) :
    ddC (fun y => φ y + c) x = ddC φ x := by
  have h : fderiv ℝ (fun y => φ y + c) = fderiv ℝ φ := by
    exact funext fun y => fderiv_add_const (𝕜 := ℝ) (f := φ) (x := y) c
  rw [ddC, h]
  rfl

/-- Exact weighted holomorphic log-norm curvature, with its coefficient fixed by actual ddᶜ. -/
theorem regularizedCurvature_diagonal {n : ℕ} {Ω : Set (Model n)}
    {f : Model n → ℂ} {ψ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {ε : ℝ} (hε : 0 < ε) {x : Model n} (hx : x ∈ Ω) (v : Model n) :
    regularizedCurvature f ψ ε x ![v, complexJ n v] =
      (2 * ε * Real.exp (-ψ x) / (weightedNorm f ψ x + ε) ^ 2) *
        ‖covariantCoefficient f ψ x v‖ ^ 2 := by
  have hr := contDiffOn_weightedNorm hf hψ
  have hne : ∀ y ∈ Ω, weightedNorm f ψ y + ε ≠ 0 := fun y _ =>
    (add_pos_of_nonneg_of_pos (weightedNorm_nonneg f ψ y) hε).ne'
  simp only [regularizedCurvature, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [ddC_log_diagonal hΩ (hr.add contDiffOn_const) hne hx,
    ddC_add_const, fderiv_add_const,
    weightedNorm_differential_square
      ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
      ((hψ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)),
    ddC_weightedNorm_diagonal hΩ hf hψ hx]
  field_simp [hne x hx]
  ring

/-- Positivity follows from the exact square identity, not a curvature assumption. -/
theorem regularizedCurvature_nonneg {n : ℕ} {Ω : Set (Model n)}
    {f : Model n → ℂ} {ψ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {ε : ℝ} (hε : 0 < ε) {x : Model n} (hx : x ∈ Ω) (v : Model n) :
    0 ≤ regularizedCurvature f ψ ε x ![v, complexJ n v] := by
  rw [regularizedCurvature_diagonal hΩ hf hψ hε hx]
  positivity

/-- Smoothness of the regularized logarithm on the entire open domain, including zeros of f. -/
theorem contDiffOn_log_weightedNorm_add {n : ℕ} {Ω : Set (Model n)}
    {f : Model n → ℂ} {ψ : Model n → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (fun x => Real.log (weightedNorm f ψ x + ε)) Ω :=
  ((contDiffOn_weightedNorm hf hψ).add contDiffOn_const).log fun x _ =>
    (add_pos_of_nonneg_of_pos (weightedNorm_nonneg f ψ x) hε).ne'

/-- Smoothness of the complete regularized real two-form. -/
theorem contDiffOn_regularizedCurvature {n : ℕ} {Ω : Set (Model n)}
    {f : Model n → ℂ} {ψ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {ε : ℝ} (hε : 0 < ε) : ContDiffOn ℝ ∞ (regularizedCurvature f ψ ε) Ω := by
  have hr := contDiffOn_weightedNorm hf hψ
  have hden : ContDiffOn ℝ ∞ (fun x => weightedNorm f ψ x + ε) Ω :=
    hr.add contDiffOn_const
  have hn : ∀ x ∈ Ω, weightedNorm f ψ x + ε ≠ 0 := fun x _ =>
    (add_pos_of_nonneg_of_pos (weightedNorm_nonneg f ψ x) hε).ne'
  exact (contDiffOn_ddC hΩ (contDiffOn_log_weightedNorm_add hf hψ hε)).add
    ((hr.div hden hn).smul (contDiffOn_ddC hΩ hψ))

/-- The whole regularized two-form is J-invariant. -/
theorem regularizedCurvature_complexJ {n : ℕ} {Ω : Set (Model n)}
    {f : Model n → ℂ} {ψ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {ε : ℝ} (hε : 0 < ε) {x : Model n} (hx : x ∈ Ω) (v w : Model n) :
    regularizedCurvature f ψ ε x ![complexJ n v, complexJ n w] =
      regularizedCurvature f ψ ε x ![v, w] := by
  simp only [regularizedCurvature, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ddC_complexJ
      ((contDiffOn_log_weightedNorm_add hf hψ hε).contDiffAt (hΩ.mem_nhds hx)),
    ddC_complexJ (hψ.contDiffAt (hΩ.mem_nhds hx))]

private theorem form2_swap {n : ℕ} (α : RealForm n 2) (v w : Model n) :
    α ![w, v] = -α ![v, w] := by
  simpa using α.toAlternatingMap.map_swap (v := ![v, w]) (i := (0 : Fin 2)) (j := 1)
    (by decide)

private theorem form2_add_left {n : ℕ} (α : RealForm n 2) (u v w : Model n) :
    α ![u + v, w] = α ![u, w] + α ![v, w] :=
  α.toAlternatingMap.map_vecCons_add ![w] u v

private theorem form2_neg_left {n : ℕ} (α : RealForm n 2) (v w : Model n) :
    α ![-v, w] = -α ![v, w] := by
  simpa using α.toAlternatingMap.map_vecCons_smul ![w] (-1 : ℝ) v

private theorem form2_add_right {n : ℕ} (α : RealForm n 2) (u v w : Model n) :
    α ![u, v + w] = α ![u, v] + α ![u, w] := by
  rw [form2_swap, form2_add_left, form2_swap α v u, form2_swap α w u]
  ring

private theorem form2_neg_right {n : ℕ} (α : RealForm n 2) (v w : Model n) :
    α ![v, -w] = -α ![v, w] := by
  rw [form2_swap, form2_neg_left, form2_swap]
  ring

/-- J-invariant real two-forms are determined by their complex diagonal. -/
theorem form_eq_zero_of_complex_diagonal {n : ℕ} (α : RealForm n 2)
    (hJ : ∀ v w, α ![complexJ n v, complexJ n w] = α ![v, w])
    (hdiag : ∀ v, α ![v, complexJ n v] = 0) : α = 0 := by
  have hpair (v w : Model n) : α ![v, w] = 0 := by
    have h := hdiag (v + complexJ n w)
    have hw := hdiag (complexJ n w)
    rw [complexJ_complexJ, form2_neg_right] at hw
    rw [map_add, complexJ_complexJ, form2_add_left, form2_add_right,
      form2_add_right, form2_neg_right, form2_neg_right, hdiag v, hJ w v,
      form2_swap α v w] at h
    linarith
  ext u
  have hu : u = ![u 0, u 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hu]
  exact hpair _ _

/-- Off the divisor, the full logarithmic two-form is the negative smooth curvature. -/
theorem ddC_log_weightedNorm {n : ℕ} {Ω : Set (Model n)}
    {f : Model n → ℂ} {ψ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℂ ∞ f Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {x : Model n} (hx : x ∈ Ω) (hfx : f x ≠ 0) :
    ddC (fun y => Real.log (weightedNorm f ψ y)) x = -ddC ψ x := by
  have hr := contDiffOn_weightedNorm hf hψ
  have hrne : weightedNorm f ψ x ≠ 0 := by simpa using hfx
  have hnear := (hr.contDiffAt (hΩ.mem_nhds hx)).continuousAt.eventually_ne hrne
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp (inter_mem (hΩ.mem_nhds hx) hnear)
  have hUΩ : U ⊆ Ω := fun _ hy => (hUsub hy).1
  have hUne : ∀ y ∈ U, weightedNorm f ψ y ≠ 0 := fun _ hy => (hUsub hy).2
  have hlog : ContDiffOn ℝ ∞ (fun y => Real.log (weightedNorm f ψ y)) U :=
    (hr.mono hUΩ).log hUne
  apply eq_neg_iff_add_eq_zero.mpr
  apply form_eq_zero_of_complex_diagonal
  · intro v w
    simp only [ContinuousAlternatingMap.add_apply,
      ddC_complexJ (hlog.contDiffAt (hU.mem_nhds hxU)),
      ddC_complexJ (hψ.contDiffAt (hΩ.mem_nhds hx))]
  · intro v
    rw [ContinuousAlternatingMap.add_apply,
      ddC_log_diagonal hU (hr.mono hUΩ) hUne hxU,
      weightedNorm_differential_square
        ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
        ((hψ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)),
      ddC_weightedNorm_diagonal hΩ hf hψ hx]
    field_simp [hrne]
    ring

/-- The actual weighted norm is unchanged by a nonzero frame multiplication. -/
theorem weightedNorm_frame {n : ℕ} (f a : Model n → ℂ) (ψ : Model n → ℝ)
    {x : Model n} (ha : a x ≠ 0) :
    weightedNorm (fun y => a y * f y)
      (fun y => ψ y + Real.log (Complex.normSq (a y))) x = weightedNorm f ψ x := by
  have hq : 0 < Complex.normSq (a x) := Complex.normSq_pos.mpr ha
  simp only [weightedNorm, Real.exp_neg, Real.exp_add, Real.exp_log hq,
    Complex.normSq_mul]
  field_simp [hq.ne']

private theorem contDiffOn_log_normSq {n : ℕ} {Ω : Set (Model n)} {a : Model n → ℂ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => Real.log (Complex.normSq (a x))) Ω := by
  have hq : ContDiffOn ℝ ∞ (fun x => Complex.normSq (a x)) Ω := by
    simpa only [Complex.normSq_eq_norm_sq] using (ha.restrict_scalars ℝ).norm_sq ℂ
  exact hq.log fun x hx => (Complex.normSq_pos.mpr (hne x hx)).ne'

/-- The logarithmic norm of a nowhere-zero holomorphic frame has zero ddᶜ. -/
theorem ddC_log_normSq {n : ℕ} {Ω : Set (Model n)} {a : Model n → ℂ}
    (hΩ : IsOpen Ω) (ha : ContDiffOn ℂ ∞ a Ω) {x : Model n} (hx : x ∈ Ω)
    (hne : a x ≠ 0) : ddC (fun y => Real.log (Complex.normSq (a y))) x = 0 := by
  have hh := ddC_log_weightedNorm hΩ ha (ψ := fun _ => 0) contDiffOn_const hx hne
  simpa [weightedNorm] using hh

/-- The smooth curvature of the weight is invariant under actual holomorphic frame change. -/
theorem ddC_frame_weight {n : ℕ} {Ω : Set (Model n)} {a : Model n → ℂ}
    {ψ : Model n → ℝ} (hΩ : IsOpen Ω) (ha : ContDiffOn ℂ ∞ a Ω)
    (hne : ∀ x ∈ Ω, a x ≠ 0) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {x : Model n} (hx : x ∈ Ω) :
    ddC (fun y => ψ y + Real.log (Complex.normSq (a y))) x = ddC ψ x := by
  calc
    _ = ddC ψ x + ddC (fun y => Real.log (Complex.normSq (a y))) x :=
      ddC_add hΩ hψ (contDiffOn_log_normSq ha hne) hx
    _ = _ := by rw [ddC_log_normSq hΩ ha hx (hne x hx), add_zero]

private theorem fderiv_log_normSq_apply {n : ℕ} {a : Model n → ℂ} {x : Model n}
    (ha : DifferentiableAt ℂ a x) (hne : a x ≠ 0) (v : Model n) :
    fderiv ℝ (fun y => Real.log (Complex.normSq (a y))) x v =
      2 * inner ℝ (a x) (fderiv ℂ a x v) / Complex.normSq (a x) := by
  simp_rw [Complex.normSq_eq_norm_sq]
  rw [fderiv.log ((ha.restrictScalars ℝ).norm_sq ℂ) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)),
    (ha.restrictScalars ℝ).hasFDerivAt.norm_sq.fderiv, ha.fderiv_restrictScalars ℝ]
  simp [div_eq_mul_inv, innerSL_apply_apply]
  ring

private theorem log_frame_coefficient (a z : ℂ) (hne : a ≠ 0) :
    (a / 2) * (((2 * inner ℝ a z / Complex.normSq a : ℝ) : ℂ) -
      Complex.I * ((2 * inner ℝ a (Complex.I * z) / Complex.normSq a : ℝ) : ℂ)) = z := by
  have hq : a.re ^ 2 + a.im ^ 2 ≠ 0 := by
    simpa [Complex.normSq_apply, pow_two] using (Complex.normSq_pos.mpr hne).ne'
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im, Complex.inner, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, mul_zero, zero_mul, one_mul, sub_zero, zero_add, zero_sub]
  all_goals field_simp [hq]
  all_goals ring

/-- The genuine (1,0) derivative transforms by the holomorphic frame factor. -/
theorem covariantCoefficient_frame {n : ℕ} {Ω : Set (Model n)}
    {f a : Model n → ℂ} {ψ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℂ ∞ f Ω) (ha : ContDiffOn ℂ ∞ a Ω)
    (hne : ∀ x ∈ Ω, a x ≠ 0) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {x : Model n} (hx : x ∈ Ω) (v : Model n) :
    covariantCoefficient (fun y => a y * f y)
      (fun y => ψ y + Real.log (Complex.normSq (a y))) x v =
      a x * covariantCoefficient f ψ x v := by
  have hax := (ha.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hfx := (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hψx := (hψ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hlogx := ((contDiffOn_log_normSq ha hne).contDiffAt
    (hΩ.mem_nhds hx)).differentiableAt (by simp)
  simp only [covariantCoefficient, fderiv_fun_mul hax hfx, fderiv_fun_add hψx hlogx,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    fderiv_log_normSq_apply hax (hne x hx)]
  simp only [complexJ_apply, map_smul, smul_eq_mul, Complex.ofReal_add]
  have hc := log_frame_coefficient (a x) (fderiv ℂ a x v) (hne x hx)
  linear_combination -(f x) * hc

/-- The entire regularized two-form is invariant under nonzero holomorphic frame change. -/
theorem regularizedCurvature_frame {n : ℕ} {Ω : Set (Model n)}
    {f a : Model n → ℂ} {ψ : Model n → ℝ}
    (hΩ : IsOpen Ω) (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) {x : Model n} (hx : x ∈ Ω) (ε : ℝ) :
    regularizedCurvature (fun y => a y * f y)
      (fun y => ψ y + Real.log (Complex.normSq (a y))) ε x =
      regularizedCurvature f ψ ε x := by
  have hr : weightedNorm (fun y => a y * f y)
      (fun y => ψ y + Real.log (Complex.normSq (a y))) =ᶠ[𝓝 x] weightedNorm f ψ := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact weightedNorm_frame f a ψ (hne y hy)
  have hl : (fun y => Real.log (weightedNorm (fun z => a z * f z)
      (fun z => ψ z + Real.log (Complex.normSq (a z))) y + ε)) =ᶠ[𝓝 x]
      (fun y => Real.log (weightedNorm f ψ y + ε)) := hr.fun_comp (fun t => Real.log (t + ε))
  simp only [regularizedCurvature, ddC_congr hl, hr.eq_of_nhds,
    ddC_frame_weight hΩ ha hne hψ hx]

/-- Pullback of the genuine covariant (1,0) coefficient. -/
theorem covariantCoefficient_pullback {m n : ℕ} {F : Model m → Model n}
    {f : Model n → ℂ} {ψ : Model n → ℝ} {x : Model m}
    (hF : DifferentiableAt ℂ F x) (hf : DifferentiableAt ℂ f (F x))
    (hψ : DifferentiableAt ℝ ψ (F x)) (v : Model m) :
    covariantCoefficient (f ∘ F) (ψ ∘ F) x v =
      covariantCoefficient f ψ (F x) (fderiv ℂ F x v) := by
  simp only [covariantCoefficient, Function.comp_apply,
    fderiv_comp x hf hF, fderiv_comp x hψ (hF.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply, hF.fderiv_restrictScalars ℝ]
  simp [complexJ_apply]

/-- The same actual regularized form pulls back under a holomorphic map. -/
theorem regularizedCurvature_pullback {m n : ℕ} {Ω : Set (Model m)} {Λ : Set (Model n)}
    {F : Model m → Model n} {f : Model n → ℂ} {ψ : Model n → ℝ}
    (hΩ : IsOpen Ω) (hΛ : IsOpen Λ) (hF : ContDiffOn ℂ ∞ F Ω)
    (hmap : MapsTo F Ω Λ) (hf : ContDiffOn ℂ ∞ f Λ) (hψ : ContDiffOn ℝ ∞ ψ Λ)
    {ε : ℝ} (hε : 0 < ε) {x : Model m} (hx : x ∈ Ω) :
    regularizedCurvature (f ∘ F) (ψ ∘ F) ε x =
      (regularizedCurvature f ψ ε (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
  have hlogeq : (fun y => Real.log (weightedNorm (f ∘ F) (ψ ∘ F) y + ε)) =
      (fun z => Real.log (weightedNorm f ψ z + ε)) ∘ F := rfl
  unfold regularizedCurvature
  rw [hlogeq, ddC_pullback hΩ hΛ hF hmap (contDiffOn_log_weightedNorm_add hf hψ hε) hx,
    ddC_pullback hΩ hΛ hF hmap hψ hx]
  ext u
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply, weightedNorm]

end DifferentialGeometry.ComplexDifferential
