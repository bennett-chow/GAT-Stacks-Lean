/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.SmoothLogNormCurvature
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Holomorphic map energy on the complex Euclidean model

Exact first- and second-jet identities, the sharp flat Kato inequality, and
logarithmic energy curvature with the native real derivative and ddᶜ normalization.
-/
noncomputable section
open Set Filter
open scoped ContDiff BigOperators Topology
namespace DifferentialGeometry.ComplexDifferential.HolomorphicMapEnergy

/-- The existing complex Euclidean basis; no new metric or frame is chosen. -/
def unit (n : ℕ) (i : Fin n) : Model n := EuclideanSpace.basisFun (Fin n) ℂ i

/-- Actual complex first derivative in the ith unit direction. -/
def first {n m : ℕ} (f : Model n → Model m) (i : Fin n) (x : Model n) : Model m :=
  fderiv ℂ f x (unit n i)

/-- Half the real differential energy in the native Euclidean metrics. -/
def energy {n m : ℕ} (f : Model n → Model m) (x : Model n) : ℝ :=
  ∑ i : Fin n, ‖first f i x‖ ^ 2

/-- Actual second complex derivative in two unit directions. -/
def second {n m : ℕ} (f : Model n → Model m) (i j : Fin n) (x : Model n) : Model m :=
  fderiv ℂ (first f i) x (unit n j)

/-- Squared complex Hilbert norm of the genuine second derivative. -/
def jetEnergy {n m : ℕ} (f : Model n → Model m) (x : Model n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖second f i j x‖ ^ 2

/-- The genuine second-jet pairing in one complex direction. -/
def pairing {n m : ℕ} (f : Model n → Model m) (x v : Model n) : ℂ :=
  ∑ i : Fin n, inner ℂ (first f i x) (fderiv ℂ (first f i) x v)

/-- The corresponding genuine second-jet squared norm. -/
def directionalJet {n m : ℕ} (f : Model n → Model m) (x v : Model n) : ℝ :=
  ∑ i : Fin n, ‖fderiv ℂ (first f i) x v‖ ^ 2

/-- Real trace of the actual real Hessian in the standard complex paired basis. -/
def flatLaplacian {n : ℕ} (u : Model n → ℝ) (x : Model n) : ℝ :=
  ∑ i : Fin n,
    ((fderiv ℝ (fderiv ℝ u) x (unit n i)) (unit n i) +
      (fderiv ℝ (fderiv ℝ u) x (complexJ n (unit n i))) (complexJ n (unit n i)))

/-- Actual real differential energy, preserving the factor two convention. -/
def realEnergy {n m : ℕ} (f : Model n → Model m) (x : Model n) : ℝ :=
  ∑ i : Fin n, (‖fderiv ℝ f x (unit n i)‖ ^ 2 +
    ‖fderiv ℝ f x (complexJ n (unit n i))‖ ^ 2)

/-- Entire first bounded producer. All gradient/jet/energy quantities are derived from f. -/
def EnergyContract : Prop :=
  ∀ (n m : ℕ) (Ω : Set (Model n)), IsOpen Ω →
  ∀ (f : Model n → Model m), ContDiffOn ℂ ∞ f Ω →
    ContDiffOn ℝ ∞ (energy f) Ω ∧
    ContDiffOn ℝ ∞ (fun x => Real.log (1 + energy f x)) Ω ∧
    ∀ x ∈ Ω,
      0 ≤ energy f x ∧ 0 ≤ jetEnergy f x ∧
      realEnergy f x = 2 * energy f x ∧
      (∀ v, fderiv ℝ (energy f) x v = 2 * (pairing f x v).re) ∧
      ‖gradient (energy f) x‖ ^ 2 =
        4 * ∑ j : Fin n, ‖pairing f x (unit n j)‖ ^ 2 ∧
      ‖gradient (energy f) x‖ ^ 2 ≤ 4 * energy f x * jetEnergy f x ∧
      flatLaplacian (energy f) x = 4 * jetEnergy f x ∧
      (∀ v, ddC (fun y => Real.log (1 + energy f y)) x ![v, complexJ n v] =
        2 * ((1 + energy f x) * directionalJet f x v - ‖pairing f x v‖ ^ 2) /
          (1 + energy f x) ^ 2) ∧
      (∀ v, 2 * directionalJet f x v / (1 + energy f x) ^ 2 ≤
        ddC (fun y => Real.log (1 + energy f y)) x ![v, complexJ n v]) ∧
      flatLaplacian (fun y => Real.log (1 + energy f y)) x =
        4 * jetEnergy f x / (1 + energy f x) -
          ‖gradient (energy f) x‖ ^ 2 / (1 + energy f x) ^ 2 ∧
      4 * jetEnergy f x / (1 + energy f x) ^ 2 ≤
        flatLaplacian (fun y => Real.log (1 + energy f y)) x ∧
      (energy f x = 0 → gradient (energy f) x = 0)

/-- A genuine holomorphic map with nonconstant energy and derivative rank loss. -/
def squareMap (x : Model 1) : Model 1 := EuclideanSpace.single 0 ((x 0) ^ 2)

/-- A genuinely two-variable map; the Kato inequality is strict at (1,0). -/
def crossingMap (x : Model 2) : Model 2 :=
  EuclideanSpace.single 0 ((x 0) ^ 2) + EuclideanSpace.single 1 (x 0 * x 1)

/-- Required nonconstant, sharp, rank-loss and zero-dimensional native consumers. -/
def ConsumerContract : Prop :=
  ContDiff ℂ ∞ squareMap ∧ ContDiff ℂ ∞ crossingMap ∧
  (let x : Model 1 := EuclideanSpace.single 0 1
   energy squareMap x = 4 ∧ jetEnergy squareMap x = 4 ∧
   ‖gradient (energy squareMap) x‖ ^ 2 = 64 ∧
   flatLaplacian (fun y => Real.log (1 + energy squareMap y)) x = 16 / 25) ∧
  (energy squareMap 0 = 0 ∧ gradient (energy squareMap) 0 = 0 ∧
   flatLaplacian (fun y => Real.log (1 + energy squareMap y)) 0 = 16) ∧
  (let x : Model 2 := EuclideanSpace.single 0 1
   energy crossingMap x = 5 ∧ jetEnergy crossingMap x = 6 ∧
   ‖gradient (energy crossingMap) x‖ ^ 2 = 100 ∧
   ‖gradient (energy crossingMap) x‖ ^ 2 <
     4 * energy crossingMap x * jetEnergy crossingMap x ∧
   flatLaplacian (fun y => Real.log (1 + energy crossingMap y)) x = 11 / 9) ∧
  (energy crossingMap 0 = 0 ∧ jetEnergy crossingMap 0 = 6 ∧
   flatLaplacian (fun y => Real.log (1 + energy crossingMap y)) 0 = 24) ∧
  (∀ (m : ℕ) (f : Model 0 → Model m) (x : Model 0),
    energy f x = 0 ∧ jetEnergy f x = 0 ∧ flatLaplacian (energy f) x = 0) ∧
  (∀ (n : ℕ) (f : Model n → Model 0) (x : Model n), energy f x = 0) ∧
  (∀ (n m : ℕ) (c : Model m) (x : Model n),
    energy (fun _ : Model n => c) x = 0 ∧ jetEnergy (fun _ : Model n => c) x = 0)

/-- The complete bounded candidate, separate from the unexpressible canonical C4 family. -/
def FullContract : Prop := EnergyContract ∧ ConsumerContract

/-- The energy is nonnegative for every map, including the zero model. -/
theorem energy_nonneg {n m : ℕ} (f : Model n → Model m) (x : Model n) :
    0 ≤ energy f x := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The squared second jet is nonnegative. -/
theorem jetEnergy_nonneg {n m : ℕ} (f : Model n → Model m) (x : Model n) :
    0 ≤ jetEnergy f x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem smooth_first {n m : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω) (i : Fin n) :
    ContDiffOn ℂ ∞ (first f i) Ω :=
  (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

/-- The actual energy of a holomorphic map is real smooth on its open domain. -/
theorem smooth_energy {n m : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω) :
    ContDiffOn ℝ ∞ (energy f) Ω := by
  exact ContDiffOn.sum fun i _ => ((smooth_first hΩ hf i).restrict_scalars ℝ).norm_sq ℂ

/-- Smoothness of the positive logarithmic regularization. -/
theorem smooth_log_energy {n m : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω) :
    ContDiffOn ℝ ∞ (fun x => Real.log (1 + energy f x)) Ω :=
  (contDiffOn_const.add (smooth_energy hΩ hf)).log
    (fun x _ => ne_of_gt (by linarith [energy_nonneg f x]))

private theorem real_inner_model {m : ℕ} (u v : Model m) :
    inner ℝ u v = (inner ℂ u v).re := by
  simp [PiLp.inner_apply, Complex.re_sum, real_inner_eq_re_inner]

private theorem real_fderiv_apply {n m : ℕ} {f : Model n → Model m} {x : Model n}
    (hf : DifferentiableAt ℂ f x) (v : Model n) :
    fderiv ℝ f x v = fderiv ℂ f x v := by
  rw [hf.fderiv_restrictScalars ℝ]
  rfl

/-- Complex and real differential energy differ by the dimension-independent factor two. -/
theorem realEnergy_eq {n m : ℕ} {f : Model n → Model m} {x : Model n}
    (hf : DifferentiableAt ℂ f x) : realEnergy f x = 2 * energy f x := by
  simp only [realEnergy, energy, first, real_fderiv_apply hf, complexJ_apply,
    map_smul, norm_smul, Complex.norm_I, one_mul, ← two_mul, Finset.mul_sum]

/-- The first real derivative is twice the real part of the native complex jet pairing. -/
theorem fderiv_energy {n m : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω)
    {x : Model n} (hx : x ∈ Ω) (v : Model n) :
    fderiv ℝ (energy f) x v = 2 * (pairing f x v).re := by
  have hi (i : Fin n) := ((smooth_first hΩ hf i).contDiffAt (hΩ.mem_nhds hx)).differentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hd := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((hi i).restrictScalars ℝ).hasFDerivAt.norm_sq)
  rw [show energy f = (fun y => ∑ i : Fin n, ‖first f i y‖ ^ 2) from rfl, hd.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  simp only [real_fderiv_apply (hi _), real_inner_model, pairing, Complex.re_sum,
    two_smul, two_mul, Finset.mul_sum]

private theorem paired_parseval {n : ℕ} (u : Model n → ℝ) (x : Model n) :
    ‖gradient u x‖ ^ 2 = ∑ j : Fin n,
      ((fderiv ℝ u x (unit n j)) ^ 2 +
        (fderiv ℝ u x (complexJ n (unit n j))) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [← inner_gradient_left, ← inner_gradient_left]
  have hc : inner ℂ (gradient u x) (unit n j) = (starRingEnd ℂ) ((gradient u x) j) := by
    rw [← inner_conj_symm, unit, EuclideanSpace.basisFun_inner]
  rw [real_inner_model, real_inner_model]
  simp only [complexJ_apply, inner_smul_right, hc, Complex.sq_norm, Complex.normSq_apply,
    Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.I_re, Complex.I_im]
  ring


private theorem pairing_J {n m : ℕ} (f : Model n → Model m) (x v : Model n) :
    pairing f x (complexJ n v) = Complex.I * pairing f x v := by
  simp [pairing, inner_smul_right, Finset.mul_sum]

/-- Exact paired-basis formula for the real gradient norm. -/
theorem gradient_energy_sq {n m : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω)
    {x : Model n} (hx : x ∈ Ω) :
    ‖gradient (energy f) x‖ ^ 2 = 4 * ∑ j : Fin n, ‖pairing f x (unit n j)‖ ^ 2 := by
  rw [paired_parseval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_energy hΩ hf hx, fderiv_energy hΩ hf hx, pairing_J]
  simp only [Complex.I_mul, Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem sum_inner_sq_le {n m : ℕ} (a b : Fin n → Model m) :
    ‖∑ i, inner ℂ (a i) (b i)‖ ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) := by
  let A : PiLp 2 (fun _ : Fin n => Model m) := WithLp.toLp 2 a
  let B : PiLp 2 (fun _ : Fin n => Model m) := WithLp.toLp 2 b
  have h := norm_inner_le_norm (𝕜 := ℂ) A B
  have h2 := sq_le_sq₀ (norm_nonneg (inner ℂ A B))
    (mul_nonneg (norm_nonneg A) (norm_nonneg B)) |>.2 h
  simpa [A, B, PiLp.inner_apply, mul_pow, PiLp.norm_sq_eq_of_L2] using h2

/-- Cauchy–Schwarz for the actual first and directional second jets. -/
theorem pairing_sq_le {n m : ℕ} (f : Model n → Model m) (x v : Model n) :
    ‖pairing f x v‖ ^ 2 ≤ energy f x * directionalJet f x v :=
  sum_inner_sq_le (fun i => first f i x) (fun i => fderiv ℂ (first f i) x v)

/-- The sharp complex-map Kato inequality, including the zero-energy locus. -/
theorem gradient_energy_le {n m : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω)
    {x : Model n} (hx : x ∈ Ω) :
    ‖gradient (energy f) x‖ ^ 2 ≤ 4 * energy f x * jetEnergy f x := by
  rw [gradient_energy_sq hΩ hf hx, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ j : Fin n, energy f x * directionalJet f x (unit n j) :=
      Finset.sum_le_sum fun j _ => pairing_sq_le f x (unit n j)
    _ = energy f x * jetEnergy f x := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

private theorem ddC_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {Ω : Set (Model n)} (hΩ : IsOpen Ω) (F : ι → Model n → ℝ)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) Ω) {x : Model n} (hx : x ∈ Ω) :
    ddC (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, ddC (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [show (fun y => F i y + ∑ j ∈ s, F j y) = F i + (fun y => ∑ j ∈ s, F j y) from rfl,
      ddC_add hΩ (hF i) (ContDiffOn.sum fun j _ => hF j) hx, ih]

private theorem ddC_vector_norm {n m : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {F : Model n → Model m} (hF : ContDiffOn ℂ ∞ F Ω) {x : Model n} (hx : x ∈ Ω)
    (v : Model n) :
    ddC (fun y => ‖F y‖ ^ 2) x ![v, complexJ n v] = 2 * ‖fderiv ℂ F x v‖ ^ 2 := by
  have hd := (hF.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hp := ddC_pullback hΩ isOpen_univ hF (mapsTo_univ F Ω)
    (contDiffOn_id.norm_sq ℂ) hx
  have he := congrArg (fun α => α ![v, complexJ n v]) hp
  simp only [Function.comp_def, ContinuousAlternatingMap.compContinuousLinearMap_apply] at he
  have hm : (fderiv ℝ F x) ∘ ![v, complexJ n v] =
      ![fderiv ℂ F x v, complexJ m (fderiv ℂ F x v)] := by
    ext i
    fin_cases i <;> simp [Function.comp_apply, real_fderiv_apply hd]
  change ddC (fun y => ‖F y‖ ^ 2) x ![v, complexJ n v] =
    ddC (fun y : Model m => ‖y‖ ^ 2) (F x) ((fderiv ℝ F x) ∘ ![v, complexJ n v]) at he
  rw [hm, ddC_norm_sq] at he
  exact he

/-- The complex directional Hessian of the energy is exactly twice its second jet. -/
theorem ddC_energy {n m : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω) {x : Model n} (hx : x ∈ Ω)
    (v : Model n) :
    ddC (energy f) x ![v, complexJ n v] = 2 * directionalJet f x v := by
  change ddC (fun y => ∑ i : Fin n, ‖first f i y‖ ^ 2) x ![v, complexJ n v] = _
  rw [ddC_sum Finset.univ hΩ _
    (fun i => ((smooth_first hΩ hf i).restrict_scalars ℝ).norm_sq ℂ) hx]
  simp only [ContinuousAlternatingMap.sum_apply, ddC_vector_norm hΩ (smooth_first hΩ hf _) hx,
    directionalJet, Finset.mul_sum]

/-- The real Hessian trace is four times the squared complex second jet. -/
theorem laplacian_energy {n m : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω) {x : Model n} (hx : x ∈ Ω) :
    flatLaplacian (energy f) x = 4 * jetEnergy f x := by
  have h (v : Model n) := ddC_energy hΩ hf hx v
  simp only [ddC_complex_diagonal] at h
  calc
    _ = ∑ j : Fin n, 4 * directionalJet f x (unit n j) := by
      apply Finset.sum_congr rfl
      intro j _
      linarith [h (unit n j)]
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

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

private theorem ddC_log_diagonal {n : ℕ} {Ω : Set (Model n)} {f : Model n → ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hne : ∀ y ∈ Ω, f y ≠ 0)
    {x : Model n} (hx : x ∈ Ω) (v : Model n) :
    ddC (fun y => Real.log (f y)) x ![v, complexJ n v] =
      ddC f x ![v, complexJ n v] / f x -
        (fderiv ℝ f x v ^ 2 + fderiv ℝ f x (complexJ n v) ^ 2) / (2 * f x ^ 2) := by
  simp only [ddC_complex_diagonal, hessian_log hΩ hf hne hx]
  ring

private theorem ddC_const_add {n : ℕ} (c : ℝ) (u : Model n → ℝ) (x : Model n) :
    ddC (fun y => c + u y) x = ddC u x := by
  unfold ddC
  rw [show fderiv ℝ (fun y => c + u y) = fderiv ℝ u from funext (fun _ => fderiv_const_add c)]

/-- Exact curvature of the positive regularized map energy. -/
theorem ddC_log_energy {n m : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω) {x : Model n} (hx : x ∈ Ω)
    (v : Model n) :
    ddC (fun y => Real.log (1 + energy f y)) x ![v, complexJ n v] =
      2 * ((1 + energy f x) * directionalJet f x v - ‖pairing f x v‖ ^ 2) /
        (1 + energy f x) ^ 2 := by
  have hn : ∀ y ∈ Ω, 1 + energy f y ≠ 0 := fun y _ => ne_of_gt (by linarith [energy_nonneg f y])
  rw [ddC_log_diagonal hΩ (contDiffOn_const.add (smooth_energy hΩ hf)) hn hx,
    ddC_const_add, ddC_energy hΩ hf hx, fderiv_const_add,
    fderiv_energy hΩ hf hx, fderiv_energy hΩ hf hx, pairing_J]
  simp only [Complex.I_mul, Complex.sq_norm, Complex.normSq_apply]
  field_simp

/-- Quantitative positivity follows from the actual complex jet Cauchy–Schwarz inequality. -/
theorem ddC_log_energy_lower {n m : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω) {x : Model n} (hx : x ∈ Ω)
    (v : Model n) :
    2 * directionalJet f x v / (1 + energy f x) ^ 2 ≤
      ddC (fun y => Real.log (1 + energy f y)) x ![v, complexJ n v] := by
  rw [ddC_log_energy hΩ hf hx]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [pairing_sq_le f x v]

/-- Exact real trace formula for the logarithmic map energy. -/
theorem laplacian_log_energy {n m : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω) {x : Model n} (hx : x ∈ Ω) :
    flatLaplacian (fun y => Real.log (1 + energy f y)) x =
      4 * jetEnergy f x / (1 + energy f x) -
        ‖gradient (energy f) x‖ ^ 2 / (1 + energy f x) ^ 2 := by
  have hn : 1 + energy f x ≠ 0 := ne_of_gt (by linarith [energy_nonneg f x])
  have h (v : Model n) := ddC_log_energy hΩ hf hx v
  simp only [ddC_complex_diagonal] at h
  calc
    _ = ∑ j : Fin n, (4 * directionalJet f x (unit n j) / (1 + energy f x) -
        4 * ‖pairing f x (unit n j)‖ ^ 2 / (1 + energy f x) ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      have hj := h (unit n j)
      field_simp at hj ⊢
      nlinarith
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
        ← Finset.mul_sum, ← Finset.mul_sum, gradient_energy_sq hΩ hf hx]
      have hD : (∑ j : Fin n, directionalJet f x (unit n j)) = jetEnergy f x :=
        Finset.sum_comm
      rw [hD]

/-- The quantitative positive lower bound for the real logarithmic trace. -/
theorem laplacian_log_energy_lower {n m : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω) {x : Model n} (hx : x ∈ Ω) :
    4 * jetEnergy f x / (1 + energy f x) ^ 2 ≤
      flatLaplacian (fun y => Real.log (1 + energy f y)) x := by
  rw [laplacian_log_energy hΩ hf hx]
  have hp : 0 < 1 + energy f x := by linarith [energy_nonneg f x]
  have he : 4 * jetEnergy f x / (1 + energy f x) =
      4 * jetEnergy f x * (1 + energy f x) / (1 + energy f x) ^ 2 := by
    field_simp
  rw [he, ← sub_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [gradient_energy_le hΩ hf hx]


/-- Zero complex differential energy forces the actual real gradient to vanish. -/
theorem gradient_energy_zero {n m : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {f : Model n → Model m} (hf : ContDiffOn ℂ ∞ f Ω) {x : Model n} (hx : x ∈ Ω)
    (he : energy f x = 0) : gradient (energy f) x = 0 := by
  have h := gradient_energy_le hΩ hf hx
  rw [he] at h
  have hn : ‖gradient (energy f) x‖ = 0 := by nlinarith [norm_nonneg (gradient (energy f) x)]
  exact norm_eq_zero.mp hn

/-- The complete energy family on every open domain, with all quantities produced from the map. -/
theorem energy_contract : EnergyContract := by
  intro n m Ω hΩ f hf
  refine ⟨smooth_energy hΩ hf, smooth_log_energy hΩ hf, ?_⟩
  intro x hx
  exact ⟨energy_nonneg f x, jetEnergy_nonneg f x,
    realEnergy_eq ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)),
    fderiv_energy hΩ hf hx, gradient_energy_sq hΩ hf hx, gradient_energy_le hΩ hf hx,
    laplacian_energy hΩ hf hx, ddC_log_energy hΩ hf hx, ddC_log_energy_lower hΩ hf hx,
    laplacian_log_energy hΩ hf hx, laplacian_log_energy_lower hΩ hf hx,
    gradient_energy_zero hΩ hf hx⟩

private theorem single_eq_smul_unit {n : ℕ} (i : Fin n) (z : ℂ) :
    EuclideanSpace.single i z = z • unit n i := by
  ext j
  simp [unit, PiLp.single_apply]

private theorem squareMap_eq (x : Model 1) : squareMap x = (x 0) ^ 2 • unit 1 0 :=
  single_eq_smul_unit 0 _

private theorem crossingMap_eq (x : Model 2) :
    crossingMap x = (x 0) ^ 2 • unit 2 0 + (x 0 * x 1) • unit 2 1 := by
  simp only [crossingMap, single_eq_smul_unit]

/-- The one-dimensional positive-energy and rank-loss example is genuinely holomorphic. -/
theorem smooth_squareMap : ContDiff ℂ ∞ squareMap := by
  have h := ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).contDiff (n := ∞) |>.pow 2).smul_const
    (unit 1 0)
  rw [show squareMap = (fun y : Model 1 => (y 0) ^ 2 • unit 1 0) from funext squareMap_eq]
  simpa only [EuclideanSpace.coe_proj] using h

/-- The two-variable strict-Kato example is genuinely holomorphic. -/
theorem smooth_crossingMap : ContDiff ℂ ∞ crossingMap := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).contDiff (n := ∞)
  have h1 := (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).contDiff (n := ∞)
  rw [show crossingMap = (fun y : Model 2 => (y 0) ^ 2 • unit 2 0 + (y 0 * y 1) • unit 2 1) from
    funext crossingMap_eq]
  simpa only [EuclideanSpace.coe_proj] using
    ((h0.pow 2).smul_const (unit 2 0)).add
      ((h0.mul h1).smul_const (unit 2 1))

private theorem square_fderiv (x v : Model 1) :
    fderiv ℂ squareMap x v = (2 * x 0 * v 0) • unit 1 0 := by
  have h := ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).hasFDerivAt (x := x)).pow 2
  have hs := h.smul_const (unit 1 0)
  simp only [EuclideanSpace.coe_proj] at hs
  rw [show squareMap = (fun y : Model 1 => (y 0) ^ 2 • unit 1 0) from funext squareMap_eq,
    hs.fderiv]
  simp

private theorem crossing_fderiv (x v : Model 2) :
    fderiv ℂ crossingMap x v =
      (2 * x 0 * v 0) • unit 2 0 + (x 0 * v 1 + v 0 * x 1) • unit 2 1 := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hs := ((h0.pow 2).smul_const (unit 2 0)).fun_add
    ((h0.fun_mul h1).smul_const (unit 2 1))
  simp only [EuclideanSpace.coe_proj] at hs
  rw [show crossingMap = (fun y : Model 2 =>
    (y 0) ^ 2 • unit 2 0 + (y 0 * y 1) • unit 2 1) from funext crossingMap_eq, hs.fderiv]
  simp [mul_comm]

private theorem square_first_fderiv (i : Fin 1) (x v : Model 1) :
    fderiv ℂ (first squareMap i) x v = (2 * v 0 * unit 1 i 0) • unit 1 0 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have h := ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).hasFDerivAt (x := x)).const_mul 2
  have hs := h.smul_const (unit 1 0)
  simp only [EuclideanSpace.coe_proj] at hs
  have he : first squareMap 0 = (fun y : Model 1 => (2 * y 0) • unit 1 0) := by
    funext y
    simp [first, square_fderiv, unit]
  rw [he, hs.fderiv]
  simp [unit]


private theorem crossing_first_fderiv (i : Fin 2) (x v : Model 2) :
    fderiv ℂ (first crossingMap i) x v =
      (2 * v 0 * unit 2 i 0) • unit 2 0 +
      (v 0 * unit 2 i 1 + unit 2 i 0 * v 1) • unit 2 1 := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hs := (((h0.const_mul 2).mul_const (unit 2 i 0)).smul_const (unit 2 0)).fun_add
    (((h0.mul_const (unit 2 i 1)).fun_add (h1.const_mul (unit 2 i 0))).smul_const (unit 2 1))
  simp only [EuclideanSpace.coe_proj] at hs
  rw [show first crossingMap i = (fun y : Model 2 =>
    (2 * y 0 * unit 2 i 0) • unit 2 0 +
    (y 0 * unit 2 i 1 + unit 2 i 0 * y 1) • unit 2 1) from
    funext fun y => crossing_fderiv y (unit 2 i), hs.fderiv]
  simp [mul_comm]

private theorem square_data_one :
    let x : Model 1 := EuclideanSpace.single 0 1
    energy squareMap x = 4 ∧ jetEnergy squareMap x = 4 ∧
      (∑ j : Fin 1, ‖pairing squareMap x (unit 1 j)‖ ^ 2) = 16 := by
  dsimp
  simp only [energy, jetEnergy, second, pairing, square_first_fderiv, first, square_fderiv]
  norm_num [Fin.sum_univ_one, unit, EuclideanSpace.norm_sq_eq, PiLp.inner_apply,
    Complex.sq_norm, Complex.normSq_apply]

private theorem square_data_zero :
    energy squareMap 0 = 0 ∧ jetEnergy squareMap 0 = 4 := by
  simp only [energy, jetEnergy, second, square_first_fderiv, first, square_fderiv]
  norm_num [Fin.sum_univ_one, unit, EuclideanSpace.norm_sq_eq,
    Complex.sq_norm, Complex.normSq_apply]

private theorem crossing_data_one :
    let x : Model 2 := EuclideanSpace.single 0 1
    energy crossingMap x = 5 ∧ jetEnergy crossingMap x = 6 ∧
      (∑ j : Fin 2, ‖pairing crossingMap x (unit 2 j)‖ ^ 2) = 25 := by
  dsimp
  simp only [energy, jetEnergy, second, pairing, crossing_first_fderiv, first, crossing_fderiv]
  norm_num [Fin.sum_univ_two, unit, EuclideanSpace.norm_sq_eq, PiLp.inner_apply,
    Complex.sq_norm, Complex.normSq_apply]

private theorem crossing_data_zero :
    energy crossingMap 0 = 0 ∧ jetEnergy crossingMap 0 = 6 := by
  simp only [energy, jetEnergy, second, crossing_first_fderiv, first, crossing_fderiv]
  norm_num [Fin.sum_univ_two, unit, EuclideanSpace.norm_sq_eq,
    Complex.sq_norm, Complex.normSq_apply]

/-- Nonconstant sharp and strict examples, actual rank loss, and degenerate native models. -/
theorem consumer_contract : ConsumerContract := by
  refine ⟨smooth_squareMap, smooth_crossingMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let x : Model 1 := EuclideanSpace.single 0 1
    obtain ⟨he, hj, hp⟩ := square_data_one
    have hg := gradient_energy_sq isOpen_univ smooth_squareMap.contDiffOn (mem_univ x)
    rw [hp] at hg
    norm_num at hg
    have hl := laplacian_log_energy isOpen_univ smooth_squareMap.contDiffOn (mem_univ x)
    rw [he, hj, hg] at hl
    norm_num at hl
    exact ⟨he, hj, hg, hl⟩
  · obtain ⟨he, hj⟩ := square_data_zero
    have hg := gradient_energy_zero isOpen_univ smooth_squareMap.contDiffOn (mem_univ 0) he
    have hl := laplacian_log_energy isOpen_univ smooth_squareMap.contDiffOn (mem_univ 0)
    rw [he, hj, hg] at hl
    norm_num at hl
    exact ⟨he, hg, hl⟩
  · let x : Model 2 := EuclideanSpace.single 0 1
    obtain ⟨he, hj, hp⟩ := crossing_data_one
    have hg := gradient_energy_sq isOpen_univ smooth_crossingMap.contDiffOn (mem_univ x)
    rw [hp] at hg
    norm_num at hg
    have hl := laplacian_log_energy isOpen_univ smooth_crossingMap.contDiffOn (mem_univ x)
    rw [he, hj, hg] at hl
    norm_num at hl
    exact ⟨he, hj, hg, by rw [hg, he, hj]; norm_num, hl⟩
  · obtain ⟨he, hj⟩ := crossing_data_zero
    have hg := gradient_energy_zero isOpen_univ smooth_crossingMap.contDiffOn (mem_univ 0) he
    have hl := laplacian_log_energy isOpen_univ smooth_crossingMap.contDiffOn (mem_univ 0)
    rw [he, hj, hg] at hl
    norm_num at hl
    exact ⟨he, hj, hl⟩
  · intro m f x
    simp [energy, jetEnergy, flatLaplacian]
  · intro n f x
    have hz : ∀ i, first f i x = 0 := fun _ => Subsingleton.elim _ _
    simp [energy, hz]
  · intro n m c x
    have hz (i : Fin n) : first (fun _ : Model n => c) i = (fun _ => 0) := by
      funext y
      simp [first]
    simp [energy, jetEnergy, hz, second]

/-- The entire approved bounded holomorphic-map energy and non-vacuity family. -/
theorem full_contract : FullContract := ⟨energy_contract, consumer_contract⟩

end DifferentialGeometry.ComplexDifferential.HolomorphicMapEnergy
