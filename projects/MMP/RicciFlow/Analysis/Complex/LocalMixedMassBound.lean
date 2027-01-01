/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CompactMixedWedgeMass
import RicciFlow.Analysis.Complex.SemipositiveDivisorCutoff
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
First local C0-uniform mixed-mass producer, in complex dimension two.
All derivatives on the right belong to fixed cutoffs, never to the potentials.
-/
noncomputable section
open Set MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Topology
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.MixedMass
namespace DifferentialGeometry.ComplexDifferential.LocalMixedMass

/-- The actual Euclidean fundamental two-form, with the existing ddC normalization. -/
def omega : RealForm 2 2 :=
  (1 / 2 : ℝ) • ddC (fun x : Model 2 => ‖x‖ ^ 2) 0

/-- Genuine pointwise semipositivity of a native real (1,1)-form. -/
def SemipositiveForm (α : RealForm 2 2) : Prop :=
  α.compContinuousLinearMap (complexJ 2) = α ∧
    ∀ w : Model 2, 0 ≤ α ![w, complexJ 2 w]

/-- The smooth-psh hypothesis is the actual diagonal ddC inequality. -/
def IsPSHOn (u : Model 2 → ℝ) (Ω : Set (Model 2)) : Prop :=
  ∀ x ∈ Ω, ∀ w : Model 2, 0 ≤ ddC u x ![w, complexJ 2 w]

/-- Actual first mixed density against the fixed Euclidean fundamental form. -/
def traceDensity (u : Model 2 → ℝ) (x : Model 2) : ℝ :=
  weightedTrace omega (ddC u x)

/-- Actual unnormalized top coefficient of the two distinct ddC factors. -/
def mixedDensity (u v : Model 2 → ℝ) (x : Model 2) : ℝ :=
  mixedMass ![ddC u, ddC v] x

/-- Inner fixed test: one on the inner closed ball, supported in the middle ball. -/
def innerCutoff (a : Model 2) (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    ContDiffBump a where
  rIn := r
  rOut := (r + R) / 2
  rIn_pos := hr
  rIn_lt_rOut := by linarith

/-- Outer fixed test: one on the support of the inner test. -/
def outerCutoff (a : Model 2) (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    ContDiffBump a where
  rIn := (r + R) / 2
  rOut := R
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

/-- Original Euclidean physical volume, not an assumed mass constant. -/
def outerVolume (a : Model 2) (R : ℝ) : ℝ :=
  (volume (Metric.closedBall a R)).toReal

/-- The pointwise cone and operator-norm comparison are conclusions. -/
def ConeContract : Prop :=
  SemipositiveForm omega ∧
  (∀ w : Model 2, omega ![w, complexJ 2 w] = ‖w‖ ^ 2) ∧
  weightedTrace omega omega = 2 ∧
  ∀ α : RealForm 2 2, SemipositiveForm α →
    PositiveWeight α ∧
    ∀ β : RealForm 2 2,
      β.compContinuousLinearMap (complexJ 2) = β →
      |weightedTrace α β| ≤ ‖β‖ * weightedTrace omega α

/-- Geometry-only cutoffs and constants precede every potential and C0 bound.
The two compact transfers and both intermediate estimates are produced, not inputs. -/
def LocalMassContract : Prop :=
  ∀ (a : Model 2) (r R : ℝ) (hr : 0 < r) (hR : r < R),
    let χ : Model 2 → ℝ := innerCutoff a r R hr hR
    let η : Model 2 → ℝ := outerCutoff a r R hr hR
    ∃ Mχ Mη : ℝ,
      0 < Mχ ∧ 0 < Mη ∧
      ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
      HasCompactSupport χ ∧ HasCompactSupport η ∧
      tsupport χ = Metric.closedBall a ((r + R) / 2) ∧
      tsupport η = Metric.closedBall a R ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1 ∧ 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall a r, χ x = 1) ∧
      (∀ x ∈ tsupport χ, η x = 1) ∧
      (∀ x, ‖ddC χ x‖ ≤ Mχ) ∧
      (∀ x, ‖ddC η x‖ ≤ Mη) ∧
      volume (Metric.closedBall a R) < ⊤ ∧ 0 < outerVolume a R ∧
      ∀ (Ω : Set (Model 2)), IsOpen Ω → Metric.closedBall a R ⊆ Ω →
      ∀ (u v : Model 2 → ℝ),
        ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ v Ω →
        IsPSHOn u Ω → IsPSHOn v Ω →
      ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B →
        (∀ x ∈ Metric.closedBall a R, |u x| ≤ A) →
        (∀ x ∈ Metric.closedBall a R, |v x| ≤ B) →
        (∀ x ∈ Ω, 0 ≤ traceDensity v x ∧ 0 ≤ mixedDensity u v x) ∧
        IntegrableOn (mixedDensity u v) (Metric.ball a r) volume ∧
        Integrable (fun x => χ x * mixedDensity u v x) volume ∧
        Integrable (fun x => u x * weightedTrace (ddC v x) (ddC χ x)) volume ∧
        Integrable (fun x => η x * traceDensity v x) volume ∧
        Integrable (fun x => v x * weightedTrace omega (ddC η x)) volume ∧
        (∫ x, χ x * mixedDensity u v x ∂volume) =
          ∫ x, u x * weightedTrace (ddC v x) (ddC χ x) ∂volume ∧
        (∫ x, η x * traceDensity v x ∂volume) =
          ∫ x, v x * weightedTrace omega (ddC η x) ∂volume ∧
        (∫ x in Metric.ball a r, mixedDensity u v x ∂volume) ≤
          ∫ x, χ x * mixedDensity u v x ∂volume ∧
        (∫ x, χ x * mixedDensity u v x ∂volume) ≤
          A * Mχ * ∫ x, η x * traceDensity v x ∂volume ∧
        (∫ x, η x * traceDensity v x ∂volume) ≤
          2 * B * Mη * outerVolume a R ∧
        (∫ x in Metric.ball a r, mixedDensity u v x ∂volume) ≤
          2 * A * B * Mχ * Mη * outerVolume a R

/-- Complete first complex-surface local CLN producer. -/
def FullContract : Prop := ConeContract ∧ LocalMassContract

end DifferentialGeometry.ComplexDifferential.LocalMixedMass

namespace DifferentialGeometry.ComplexDifferential.LocalMixedMass

private def formCurry (α : RealForm 2 2) : Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ :=
  let e := ofSubsingletonLIE (𝕜 := ℝ) (E := Model 2) (F := ℝ) (0 : Fin 1)
  e.symm.toLinearIsometry.toContinuousLinearMap.comp (curryFin α)

private theorem formCurry_apply (α : RealForm 2 2) (v w : Model 2) :
    formCurry α v w = α ![v,w] := by
  change α (Fin.cons v (fun _ : Fin 1 => w)) = α ![v,w]
  congr 1
  ext i; fin_cases i <;> rfl

private theorem form_swap (α : RealForm 2 2) (v w : Model 2) :
    α ![w,v] = -α ![v,w] := by
  have h := α.toAlternatingMap.map_swap ![v,w] (by decide : (0 : Fin 2) ≠ 1)
  have he : ![v,w] ∘ Equiv.swap 0 1 = ![w,v] := by ext i; fin_cases i <;> simp
  simpa only [he, coe_toAlternatingMap] using h

private theorem form_J {α : RealForm 2 2}
    (h : α.compContinuousLinearMap (complexJ 2) = α) (v w : Model 2) :
    α ![complexJ 2 v, complexJ 2 w] = α ![v,w] := by
  have hh := congrArg (fun β : RealForm 2 2 => β ![v,w]) h
  change α ((complexJ 2) ∘ ![v,w]) = α ![v,w] at hh
  have he : (complexJ 2) ∘ ![v,w] = ![complexJ 2 v, complexJ 2 w] := by
    ext i; fin_cases i <;> rfl
  rwa [he] at hh

private def formB (α : RealForm 2 2) : Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ :=
  (formCurry α).bilinearComp (ContinuousLinearMap.id ℝ (Model 2)) (complexJ 2)

private theorem formB_apply (α : RealForm 2 2) (v w : Model 2) :
    formB α v w = α ![v,complexJ 2 w] := by
  simp [formB, formCurry_apply]

private theorem formB_hermitian {α : RealForm 2 2}
    (h : α.compContinuousLinearMap (complexJ 2) = α) (v w : Model 2) :
    formB α (complexJ 2 v) (complexJ 2 w) = formB α v w := by
  simpa only [formB_apply] using form_J h v (complexJ 2 w)

private theorem formB_symm {α : RealForm 2 2}
    (h : α.compContinuousLinearMap (complexJ 2) = α) (v w : Model 2) :
    formB α v w = formB α w v := by
  have hh := form_J h v (complexJ 2 w)
  rw [complexJ_complexJ, ← formCurry_apply, map_neg, formCurry_apply] at hh
  rw [formB_apply, formB_apply, form_swap α (complexJ 2 v) w]
  exact hh.symm

private theorem fieldForm_formB {α : RealForm 2 2}
    (h : α.compContinuousLinearMap (complexJ 2) = α) (x : Model 2) :
    Semipositive.fieldForm (fun _ => formB α) x = α := by
  ext z
  have hz : z = ![z 0,z 1] := by ext i; fin_cases i <;> rfl
  rw [hz]
  simp only [Semipositive.fieldForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    alternatizeUncurryFinCLM_apply, alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_two]
  norm_num only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  change (1 / 2 : ℝ) * (formB α (complexJ 2 (z 0)) (z 1) -
    formB α (complexJ 2 (z 1)) (z 0)) = _
  rw [formB_apply, formB_apply, form_J h, form_J h, form_swap α (z 0) (z 1)]
  ring

private theorem sum_perm_succ (n : ℕ) (f : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, f σ = ∑ i : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (i, τ)) := by
  simpa only [Fintype.sum_prod_type] using
    (Equiv.sum_comp Equiv.Perm.decomposeFin.symm f).symm

private theorem wedge_unit (α : RealForm 2 2) (v : Fin 2 → Model 2) :
    (α ∧[ℝ] constOfIsEmpty ℝ (Model 2) (Fin 0) 1) v = α v := by
  classical
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  rw [sum_perm_succ 1]
  simp only [Fintype.sum_unique, MultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.coe_coe, tensorProductMap_apply, ContinuousLinearMap.mul_apply']
  norm_num [Fin.sum_univ_two, Equiv.Perm.decomposeFin.symm_sign, Equiv.swap_apply_def,
    constOfIsEmpty_apply]
  rw [Fin.sum_univ_two]
  norm_num
  have h0 : (fun i : Fin 2 =>
      ![v 0,v 1] (if i = 0 then 0 else if i = 0 then 0 else i)) = ![v 0,v 1] := by
    ext i; fin_cases i <;> simp
  have h1 : (fun i : Fin 2 =>
      ![v 0,v 1] (if i = 0 then 1 else if i = 1 then 0 else i)) = ![v 1,v 0] := by
    ext i; fin_cases i <;> simp
  rw [h0, h1, form_swap α (v 0) (v 1)]
  ring

private theorem wedgePower_one (α : RealForm 2 2) : Kahler.wedgePower α 1 = α := by
  ext v
  change (α ∧[ℝ] constOfIsEmpty ℝ (Model 2) (Fin 0) 1) v = α v
  exact wedge_unit α v

/-- A semipositive native two-form on the complex surface is its dual positive weight. -/
theorem positiveWeight_of_semipositive {α : RealForm 2 2} (hα : SemipositiveForm α) :
    PositiveWeight α := by
  have h := Semipositive.positiveWeight_field (n := 1) (B := fun _ => formB α) (x := 0)
    (formB_symm hα.1) (fun v => by rw [formB_apply]; exact hα.2 v)
    (formB_hermitian hα.1)
  simpa only [Semipositive.fieldWeight, fieldForm_formB hα.1, wedgePower_one] using h

end DifferentialGeometry.ComplexDifferential.LocalMixedMass

namespace DifferentialGeometry.ComplexDifferential.LocalMixedMass

private theorem tensor22_apply {n : ℕ} (α β : RealForm n 2) (v : Fin 4 → Model n) :
    (tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ)).toMultilinearMap v =
      α ![v 0, v 1] * β ![v 2, v 3] := by
  change tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) v = _
  rw [tensorProductMap_apply]
  have h0 : v ∘ Fin.castAdd 2 = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have h1 : v ∘ Fin.natAdd 2 = ![v 2, v 3] := by ext i; fin_cases i <;> rfl
  rw [h0, h1]
  rfl

private theorem decompose_apply_two {n : ℕ} (p : Fin (n + 3))
    (e : Equiv.Perm (Fin (n + 2))) :
    Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 1

private theorem decompose_apply_three {n : ℕ} (p : Fin (n + 4))
    (e : Equiv.Perm (Fin (n + 3))) :
    Equiv.Perm.decomposeFin.symm (p, e) 3 = Equiv.swap 0 p (e 2).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 2

private theorem wedge_two_apply (α β : RealForm 2 2) (a b c d : Model 2) :
    (α ∧[ℝ] β) ![a, b, c, d] =
      α ![a, b] * β ![c, d] - α ![a, c] * β ![b, d] +
      α ![a, d] * β ![b, c] + α ![c, d] * β ![a, b] -
      α ![b, d] * β ![a, c] + α ![b, c] * β ![a, d] := by
  classical
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  rw [sum_perm_succ 3]
  simp_rw [sum_perm_succ 2, sum_perm_succ 1]
  simp only [Fintype.sum_unique, MultilinearMap.domDomCongr_apply, tensor22_apply]
  simp only [Nat.reduceAdd, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num [Equiv.Perm.decomposeFin.symm_sign, decompose_apply_two, decompose_apply_three,
    Equiv.swap_apply_def]
  rw [form_swap α a b, form_swap α a c, form_swap α a d,
    form_swap α b c, form_swap α b d, form_swap α c d,
    form_swap β a b, form_swap β a c, form_swap β a d,
    form_swap β b c, form_swap β b d, form_swap β c d]
  ring



private theorem omega_apply (v w : Model 2) : omega ![v,w] =
    ((v 0).re * (w 0).im - (v 0).im * (w 0).re) +
    ((v 1).re * (w 1).im - (v 1).im * (w 1).re) := by
  unfold omega
  rw [ContinuousAlternatingMap.smul_apply, ddC_apply, fderiv_norm_sq]
  have hh : fderiv ℝ (2 • ⇑(innerSL ℝ (E := Model 2))) 0 = 2 • innerSL ℝ :=
    (2 • innerSL ℝ (E := Model 2)).fderiv
  rw [hh]
  simp only [two_smul, _root_.add_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * (-((inner ℝ v (complexJ 2 w) + inner ℝ v (complexJ 2 w)) -
    (inner ℝ w (complexJ 2 v) + inner ℝ w (complexJ 2 v))) / 2) = _
  simp [PiLp.inner_apply, Fin.sum_univ_two, Complex.inner,
    complexJ_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- The fixed reference form is normalized to the actual Euclidean squared norm. -/
theorem omega_diagonal (w : Model 2) : omega ![w,complexJ 2 w] = ‖w‖ ^ 2 := by
  rw [omega, ContinuousAlternatingMap.smul_apply, ddC_norm_sq]
  simp only [smul_eq_mul]
  ring

/-- The reference form retains the original complex structure. -/
theorem omega_comp_complexJ : omega.compContinuousLinearMap (complexJ 2) = omega := by
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  change omega ((complexJ 2) ∘ ![v 0,v 1]) = omega ![v 0,v 1]
  have he : (complexJ 2) ∘ ![v 0,v 1] =
      ![complexJ 2 (v 0),complexJ 2 (v 1)] := by ext i; fin_cases i <;> rfl
  rw [he]
  simp [omega_apply, complexJ_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- The unnormalized Euclidean top coefficient is two. -/
theorem omega_trace : weightedTrace omega omega = 2 := by
  have he : realFrame 1 4 (by decide) =
      ![basisVector 2 0, complexJ 2 (basisVector 2 0),
        basisVector 2 1, complexJ 2 (basisVector 2 1)] := by
    ext i : 1; fin_cases i <;> rfl
  change (omega ∧[ℝ] omega) (realFrame 1 4 _) = _
  rw [he, wedge_two_apply]
  norm_num [omega_apply, basisVector, complexJ_apply, Complex.mul_re, Complex.mul_im]

/-- Two real two-forms commute in the actual oriented top coefficient. -/
theorem weightedTrace_comm (α β : RealForm 2 2) : weightedTrace α β = weightedTrace β α := by
  have he : (α ∧[ℝ] β : RealForm 2 4) = (β ∧[ℝ] α : RealForm 2 4) := by
    ext v
    have hv : v = ![v 0,v 1,v 2,v 3] := by ext i; fin_cases i <;> rfl
    rw [hv, wedge_two_apply, wedge_two_apply]
    ring
  change topCoeff (n := 1) rfl (β ∧[ℝ] α) = topCoeff rfl (α ∧[ℝ] β)
  rw [he]

private theorem diagonal_abs_le (β : RealForm 2 2) (w : Model 2) :
    |β ![w,complexJ 2 w]| ≤ ‖β‖ * ‖w‖ ^ 2 := by
  have h := β.le_opNorm ![w,complexJ 2 w]
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, norm_complexJ, Real.norm_eq_abs, pow_two, mul_assoc] using h

/-- A genuine semipositive weight controls an arbitrary (1,1)-form by its native norm. -/
theorem abs_weightedTrace_le {α β : RealForm 2 2} (hα : SemipositiveForm α)
    (hβ : β.compContinuousLinearMap (complexJ 2) = β) :
    |weightedTrace α β| ≤ ‖β‖ * weightedTrace omega α := by
  have hp := positiveWeight_of_semipositive hα
  have hplus : 0 ≤ weightedTrace α (‖β‖ • omega + β) := by
    apply hp.2
    · simp [compContinuousLinearMap_add, compContinuousLinearMap_smul,
        omega_comp_complexJ, hβ]
    · intro w
      change 0 ≤ (‖β‖ • omega + β) ![w,complexJ 2 w]
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, omega_diagonal]
      have h := (abs_le.mp (diagonal_abs_le β w)).1
      linarith
  have hminus : 0 ≤ weightedTrace α (‖β‖ • omega + (-1 : ℝ) • β) := by
    apply hp.2
    · rw [compContinuousLinearMap_add, compContinuousLinearMap_smul,
        compContinuousLinearMap_smul, omega_comp_complexJ, hβ]
    · intro w
      change 0 ≤ (‖β‖ • omega + (-1 : ℝ) • β) ![w,complexJ 2 w]
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, omega_diagonal]
      have h := (abs_le.mp (diagonal_abs_le β w)).2
      linarith
  rw [weightedTrace_add, weightedTrace_smul, weightedTrace_comm α omega] at hplus
  rw [weightedTrace_add, weightedTrace_smul, weightedTrace_smul,
    weightedTrace_comm α omega] at hminus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The entire pointwise cone and reference normalization contract. -/
theorem cone_contract : ConeContract := by
  have hω : SemipositiveForm omega := ⟨omega_comp_complexJ, fun w => by
    rw [omega_diagonal]; positivity⟩
  exact ⟨hω, omega_diagonal, omega_trace,
    fun _ hα => ⟨positiveWeight_of_semipositive hα, fun _ hβ => abs_weightedTrace_le hα hβ⟩⟩

end DifferentialGeometry.ComplexDifferential.LocalMixedMass

namespace DifferentialGeometry.ComplexDifferential.LocalMixedMass

private theorem ddC_zero_off_support {χ : Model 2 → ℝ} {x : Model 2}
    (hx : x ∉ tsupport χ) : ddC χ x = 0 := by
  rw [ddC_congr (notMem_tsupport_iff_eventuallyEq.mp hx)]
  simpa [ddC] using (alternatizeUncurryFinCLM (n := 1) ℝ (Model 2) ℝ).map_zero

private theorem trace_zero (T : RealForm 2 2) : weightedTrace T 0 = 0 := by
  simp [weightedTrace, topCoeff, ← wedge_productL_apply]

/-- Smooth compact tests have a strictly positive uniform bound on their actual ddC. -/
theorem exists_ddC_bound {χ : Model 2 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : ∃ M : ℝ, 0 < M ∧ ∀ x, ‖ddC χ x‖ ≤ M := by
  have hsub : tsupport (ddC χ) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra h
    exact hx (ddC_zero_off_support h)
  have hcompact := hc.of_isClosed_subset (isClosed_tsupport (ddC χ)) hsub
  have hd : ContDiff ℝ ∞ (ddC χ) := contDiffOn_univ.mp
    (contDiffOn_ddC isOpen_univ hχ.contDiffOn)
  obtain ⟨C,hC⟩ := hd.continuous.bounded_above_of_compact_support hcompact
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x => (hC x).trans (le_max_left _ _)⟩

/-- Smooth ddC is J-invariant as an equality of native forms. -/
theorem ddC_comp_complexJ {u : Model 2 → ℝ} {x : Model 2}
    (hu : ContDiffAt ℝ ∞ u x) :
    (ddC u x).compContinuousLinearMap (complexJ 2) = ddC u x := by
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  change ddC u x ((complexJ 2) ∘ ![v 0,v 1]) = ddC u x ![v 0,v 1]
  have he : (complexJ 2) ∘ ![v 0,v 1] =
      ![complexJ 2 (v 0),complexJ 2 (v 1)] := by ext i; fin_cases i <;> rfl
  rw [he, ddC_complexJ hu]

/-- The ordered two-factor wedge is the actual weighted trace. -/
theorem mixedDensity_eq_trace (u v : Model 2 → ℝ) (x : Model 2) :
    mixedDensity u v x = weightedTrace (ddC v x) (ddC u x) := by
  have he : mixedWedge 1 (fun _ : Fin 1 => ddC v x) = ddC v x := by
    ext z
    change (ddC v x ∧[ℝ] constOfIsEmpty ℝ (Model 2) (Fin 0) 1) z = _
    exact wedge_unit _ _
  change topCoeff (n := 1) rfl
    (mixedWedge 2 (fun i => ![ddC u,ddC v] i x)) = _
  simp only [mixedWedge, Matrix.cons_val_zero]
  change topCoeff (n := 1) rfl
    (ddC u x ∧[ℝ] mixedWedge 1 (fun _ => ddC v x)) = _
  rw [he]
  rfl

private theorem contDiffOn_trace {Ω : Set (Model 2)}
    {T α : Model 2 → RealForm 2 2}
    (hT : ContDiffOn ℝ ∞ T Ω) (hα : ContDiffOn ℝ ∞ α Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedTrace (T x) (α x)) Ω := by
  have hw : ContDiffOn ℝ ∞ (fun x => α x ∧[ℝ] T x) Ω :=
    (isBoundedBilinearMap_wedgeProduct (ContinuousLinearMap.mul ℝ ℝ)).contDiff
      |>.comp₂_contDiffOn hα hT
  exact (ContinuousAlternatingMap.apply ℝ (Model 2) ℝ
    (realFrame 1 4 (by decide))).contDiff.comp_contDiffOn hw

/-- Pointwise positivity uses only the smooth psh diagonals. -/
theorem densities_nonneg {Ω : Set (Model 2)} (hΩ : IsOpen Ω)
    {u v : Model 2 → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (hpu : IsPSHOn u Ω) (hpv : IsPSHOn v Ω) {x : Model 2} (hx : x ∈ Ω) :
    0 ≤ traceDensity v x ∧ 0 ≤ mixedDensity u v x := by
  have hJu := ddC_comp_complexJ (hu.contDiffAt (hΩ.mem_nhds hx))
  have hJv := ddC_comp_complexJ (hv.contDiffAt (hΩ.mem_nhds hx))
  constructor
  · exact (positiveWeight_of_semipositive cone_contract.1).2 (ddC v x) hJv (hpv x hx)
  · rw [mixedDensity_eq_trace]
    exact (positiveWeight_of_semipositive ⟨hJv,hpv x hx⟩).2 (ddC u x) hJu (hpu x hx)

end DifferentialGeometry.ComplexDifferential.LocalMixedMass

namespace DifferentialGeometry.ComplexDifferential.LocalMixedMass

/-- Fixed nested cutoffs produce the full C0-uniform local two-factor mass estimate. -/
theorem local_mass_contract : LocalMassContract := by
  intro a r R hr hR
  let χb := innerCutoff a r R hr hR
  let ηb := outerCutoff a r R hr hR
  let χ : Model 2 → ℝ := χb
  let η : Model 2 → ℝ := ηb
  have hχ : ContDiff ℝ ∞ χ := χb.contDiff
  have hη : ContDiff ℝ ∞ η := ηb.contDiff
  have hcχ : HasCompactSupport χ := χb.hasCompactSupport
  have hcη : HasCompactSupport η := ηb.hasCompactSupport
  obtain ⟨Mχ,hMχ,hddχ⟩ := exists_ddC_bound hχ hcχ
  obtain ⟨Mη,hMη,hddη⟩ := exists_ddC_bound hη hcη
  have hsχ : tsupport χ = Metric.closedBall a ((r + R) / 2) := χb.tsupport_eq
  have hsη : tsupport η = Metric.closedBall a R := ηb.tsupport_eq
  have hsmall : tsupport χ ⊆ Metric.closedBall a R := by
    rw [hsχ]
    exact Metric.closedBall_subset_closedBall (by linarith)
  have hχ1 (x) (hx : x ∈ Metric.closedBall a r) : χ x = 1 :=
    χb.one_of_mem_closedBall hx
  have hη1 (x) (hx : x ∈ tsupport χ) : η x = 1 :=
    ηb.one_of_mem_closedBall (hsχ ▸ hx)
  have hfin : volume (Metric.closedBall a R) < ⊤ := (isCompact_closedBall a R).measure_lt_top
  have hvol : 0 < outerVolume a R := by
    apply ENNReal.toReal_pos (ne_of_gt ?_) hfin.ne
    exact (Metric.isOpen_ball.measure_pos volume
      ⟨a, Metric.mem_ball_self (hr.trans hR)⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall)
  refine ⟨Mχ,Mη,hMχ,hMη,hχ,hη,hcχ,hcη,hsχ,hsη,
    fun x => ⟨χb.nonneg,χb.le_one,ηb.nonneg,ηb.le_one⟩,
    hχ1,hη1,hddχ,hddη,hfin,hvol,?_⟩
  intro Ω hΩ hs u v hu hv hpu hpv A B hA hB huA hvB
  have hsχΩ : tsupport χ ⊆ Ω := hsmall.trans hs
  have hsηΩ : tsupport η ⊆ Ω := hsη ▸ hs
  have hJv (x) (hx : x ∈ Ω) := ddC_comp_complexJ (hv.contDiffAt (hΩ.mem_nhds hx))
  have first := local_ddC_transfer (n := 1) hΩ (contDiffOn_ddC hΩ hv)
    (fun _ hx => extDeriv_ddC hΩ hv hx) hJv hu hχ hcχ hsχΩ
  have second := local_ddC_transfer (n := 1) hΩ
    (T := fun _ => omega) contDiffOn_const
    (fun x _ => by
      simpa [_root_.extDeriv] using
        (alternatizeUncurryFinCLM (n := 2) ℝ (Model 2) ℝ).map_zero)
    (fun _ _ => omega_comp_complexJ)
    hv hη hcη hsηΩ
  have hiχ : Integrable (fun x => χ x * mixedDensity u v x) := by
    simpa only [mixedDensity_eq_trace] using first.1
  have hiη : Integrable (fun x => η x * traceDensity v x) := second.1
  have hidχ := first.2.2.1
  have hidη := second.2.2.1
  have heχ : (∫ x, χ x * mixedDensity u v x) =
      ∫ x, u x * weightedTrace (ddC v x) (ddC χ x) := by
    simpa only [mixedDensity_eq_trace] using first.2.2.2.2.2
  have heη : (∫ x, η x * traceDensity v x) =
      ∫ x, v x * weightedTrace omega (ddC η x) := second.2.2.2.2.2
  have hpos (x) (hx : x ∈ Ω) := densities_nonneg hΩ hu hv hpu hpv hx
  have hpχ (x) : 0 ≤ χ x * mixedDensity u v x := by
    by_cases hx : x ∈ tsupport χ
    · exact mul_nonneg χb.nonneg (hpos x (hsχΩ hx)).2
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hpη (x) : 0 ≤ η x * traceDensity v x := by
    by_cases hx : x ∈ tsupport η
    · exact mul_nonneg ηb.nonneg (hpos x (hsηΩ hx)).1
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hball (x) (hx : x ∈ Metric.ball a r) :
      χ x * mixedDensity u v x = mixedDensity u v x := by
    rw [hχ1 x (Metric.ball_subset_closedBall hx), one_mul]
  have hiBall : IntegrableOn (mixedDensity u v) (Metric.ball a r) volume :=
    hiχ.integrableOn.congr (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hball)
  have hsmallint : (∫ x in Metric.ball a r, mixedDensity u v x) ≤
      ∫ x, χ x * mixedDensity u v x := by
    calc
      _ = ∫ x in Metric.ball a r, χ x * mixedDensity u v x := by
        apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
        intro x hx
        exact (hball x hx).symm
      _ ≤ _ := setIntegral_le_integral hiχ (Filter.Eventually.of_forall hpχ)
  have hpoint (x) : u x * weightedTrace (ddC v x) (ddC χ x) ≤
      (A * Mχ) * (η x * traceDensity v x) := by
    by_cases hx : x ∈ tsupport χ
    · have hxΩ := hsχΩ hx
      have htrace := abs_weightedTrace_le
        (α := ddC v x) (β := ddC χ x) ⟨hJv x hxΩ,hpv x hxΩ⟩
        (ddC_comp_complexJ hχ.contDiffAt)
      have htrace' : |weightedTrace (ddC v x) (ddC χ x)| ≤ Mχ * traceDensity v x :=
        htrace.trans (mul_le_mul_of_nonneg_right (hddχ x) (hpos x hxΩ).1)
      rw [hη1 x hx, one_mul]
      calc
        _ ≤ |u x * weightedTrace (ddC v x) (ddC χ x)| := le_abs_self _
        _ = |u x| * |weightedTrace (ddC v x) (ddC χ x)| := abs_mul _ _
        _ ≤ A * |weightedTrace (ddC v x) (ddC χ x)| :=
          mul_le_mul_of_nonneg_right (huA x (hsmall hx)) (abs_nonneg _)
        _ ≤ A * (Mχ * traceDensity v x) := mul_le_mul_of_nonneg_left htrace' hA
        _ = _ := by ring
    · rw [ddC_zero_off_support hx, trace_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hA hMχ.le) (hpη x)
  have hfirst : (∫ x, χ x * mixedDensity u v x) ≤
      A * Mχ * ∫ x, η x * traceDensity v x := by
    rw [heχ, ← integral_const_mul]
    exact integral_mono hidχ (hiη.const_mul (A * Mχ)) hpoint
  have hzero (x) (hx : x ∉ Metric.closedBall a R) :
      v x * weightedTrace omega (ddC η x) = 0 := by
    rw [ddC_zero_off_support (by rwa [hsη]), trace_zero, mul_zero]
  have hnorm (x) (hx : x ∈ Metric.closedBall a R) :
      ‖v x * weightedTrace omega (ddC η x)‖ ≤ 2 * B * Mη := by
    have ht := abs_weightedTrace_le (β := ddC η x) cone_contract.1
      (ddC_comp_complexJ hη.contDiffAt)
    rw [omega_trace] at ht
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ B * |weightedTrace omega (ddC η x)| :=
        mul_le_mul_of_nonneg_right (hvB x hx) (abs_nonneg _)
      _ ≤ B * (‖ddC η x‖ * 2) := mul_le_mul_of_nonneg_left ht hB
      _ ≤ B * (Mη * 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hddη x) (by norm_num)) hB
      _ = _ := by ring
  have hsecond : (∫ x, η x * traceDensity v x) ≤ 2 * B * Mη * outerVolume a R := by
    rw [heη, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, outerVolume, measureReal_def] using
        norm_setIntegral_le_of_norm_le_const hfin hnorm)
  refine ⟨hpos,hiBall,hiχ,hidχ,hiη,hidη,heχ,heη,hsmallint,hfirst,hsecond,?_⟩
  calc
    _ ≤ A * Mχ * ∫ x, η x * traceDensity v x := hsmallint.trans hfirst
    _ ≤ A * Mχ * (2 * B * Mη * outerVolume a R) :=
      mul_le_mul_of_nonneg_left hsecond (mul_nonneg hA hMχ.le)
    _ = _ := by ring

/-- The complete native cone and local mixed-mass family. -/
theorem full_contract : FullContract := ⟨cone_contract,local_mass_contract⟩

end DifferentialGeometry.ComplexDifferential.LocalMixedMass
