/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.EntropyRigidityWeight
import RicciFlow.Geometry.Operator.Hessian.GramErrorGradient
import RicciFlow.Geometry.Operator.Gradient.SqrtBound

/-! # Localized gradient estimate for the actual entropy weight

One universal scalar-cutoff constant controls the actual product weight.
The potential-gradient term is restricted to the closed transition band;
the Hessian term is restricted to the closed outer potential sublevel.
This is the pointwise input for arXiv:2009.03243v2, `eq_nab_w_bound`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators Topology

namespace RicciFlow.Bamler.Structure

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem sqrt_normGradSq_mul_le (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hh : MDifferentiableAt I 𝓘(ℝ) h x) :
    Real.sqrt (normGradSqFun g (fun q => f q * h q) x) ≤
      |f x| * Real.sqrt (normGradSqFun g h x) +
        |h x| * Real.sqrt (normGradSqFun g f x) := by
  change Real.sqrt (g.inner x (gradientFun g (fun q => f q * h q) x)
    (gradientFun g (fun q => f q * h q) x)) ≤
      |f x| * Real.sqrt (g.inner x (gradientFun g h x) (gradientFun g h x)) +
        |h x| * Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
  rw [gradientFun_mul g hf hh]
  simpa only [Geometry.Riemannian.sqrt_inner_smul] using
    g.gNorm_add_le x (f x • gradientFun g h x) (h x • gradientFun g f x)

variable [T2Space M] [I.Boundaryless]

private theorem weight_gradient_bound_of_cutoff_bound
    {C : ℝ} (hC : 0 ≤ C)
    (hder : ∀ a b : ℝ, a < b → ∀ z : ℝ, |deriv (Real.smoothCutoff a b) z| ≤ C / (b - a))
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (y : Fin (Module.finrank ℝ E) → M → ℝ) (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i))
    (Z : ℝ) {α : ℝ}
    (hα : α ∈ Ioc (0 : ℝ) ((1 / 2 : ℝ) ^ 2 / (2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)))
    (x : M) :
    Real.sqrt (normGradSqFun g (entropyRigidityWeight g f y Z α) x) ≤
      (if f x ∈ Icc (Z + 1) (Z + 2) then C * Real.sqrt (normGradSqFun g f x) else 0) +
      (if f x ≤ Z + 2 then (4 * C / α) *
        ∑ i, Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x)) else 0) := by
  classical
  have ha : 0 < α := hα.1
  by_cases hx : x ∈ tsupport (entropyRigidityWeight g f y Z α)
  · let D := fun q => ∑ i, ∑ j,
      (g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
        (if i = j then 1 else 0)) ^ 2
    let η₁ := fun q => Real.smoothCutoff (Z + 1) (Z + 2) (f q)
    let η₂ := fun q => Real.smoothCutoff α (2 * α) (D q)
    have hD : ContMDiff I 𝓘(ℝ) ∞ D := by
      apply contMDiff_finsetSum
      intro i _
      apply contMDiff_finsetSum
      intro j _
      let V (a : Fin (Module.finrank ℝ E)) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
        ⟨gradientFun g (y a), gradientFun_smooth g (hy a)⟩
      exact ((contMDiff_g_inner_of_smooth_sections g (V i) (V j)).sub contMDiff_const).pow 2
    have h₁ : ContMDiff I 𝓘(ℝ) ∞ η₁ :=
      (Real.contDiff_smoothCutoff (Z + 1) (Z + 2)).contMDiff.comp hf
    have h₂ : ContMDiff I 𝓘(ℝ) ∞ η₂ :=
      (Real.contDiff_smoothCutoff α (2 * α)).contMDiff.comp hD
    have hfZ : f x ≤ Z + 2 := ((entropyRigidityWeight_spec g hf y hy Z hα.1).2.2.2 hx).1
    have hg := ((entropyRigidityWeight_regular g hf y hy Z (by norm_num) hα x hx).1)
    have hGD : Real.sqrt (normGradSqFun g D x) ≤
        4 * ∑ i, Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x)) :=
      sqrt_normGradSq_squared_gram_error_le g y hy x hg
    have hη₂ : Real.sqrt (normGradSqFun g η₂ x) ≤
        (4 * C / α) * ∑ i, Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x)) := by
      rw [sqrt_normGradSqFun_comp g (hD.mdifferentiable (by simp) x)
        ((Real.contDiff_smoothCutoff α (2 * α)).differentiable (by simp) (D x))]
      have hd : |deriv (Real.smoothCutoff α (2 * α)) (D x)| ≤ C / α := by
        simpa only [show 2 * α - α = α by ring] using hder α (2 * α) (by linarith [hα.1]) (D x)
      calc
        _ ≤ (C / α) * Real.sqrt (normGradSqFun g D x) :=
          mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
        _ ≤ (C / α) * (4 * ∑ i, Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x))) :=
          mul_le_mul_of_nonneg_left hGD (div_nonneg hC hα.1.le)
        _ = _ := by ring
    have hη₁ : Real.sqrt (normGradSqFun g η₁ x) ≤
        if f x ∈ Icc (Z + 1) (Z + 2) then C * Real.sqrt (normGradSqFun g f x) else 0 := by
      rw [sqrt_normGradSqFun_comp g (hf.mdifferentiable (by simp) x)
        ((Real.contDiff_smoothCutoff (Z + 1) (Z + 2)).differentiable (by simp) (f x))]
      by_cases hb : f x ∈ Icc (Z + 1) (Z + 2)
      · rw [ite_eq_left hb]
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        simpa only [show (Z + 2) - (Z + 1) = 1 by ring, div_one] using
          hder (Z + 1) (Z + 2) (by linarith) (f x)
      · rw [ite_eq_right hb]
        have hlow : f x < Z + 1 := lt_of_not_ge fun hl => hb ⟨hl, hfZ⟩
        have heq : Real.smoothCutoff (Z + 1) (Z + 2) =ᶠ[𝓝 (f x)] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hlow] with z hz
          exact Real.smoothCutoff_eq_one (by linarith) hz.le
        rw [heq.deriv_eq, deriv_const, abs_zero, zero_mul]
    have hr₁ := Real.smoothCutoff_mem_Icc (Z + 1) (Z + 2) (f x)
    have hr₂ := Real.smoothCutoff_mem_Icc α (2 * α) (D x)
    have hp := sqrt_normGradSq_mul_le g (h₁.mdifferentiable (by simp) x)
      (h₂.mdifferentiable (by simp) x)
    change Real.sqrt (normGradSqFun g (entropyRigidityWeight g f y Z α) x) ≤
      |η₁ x| * Real.sqrt (normGradSqFun g η₂ x) +
        |η₂ x| * Real.sqrt (normGradSqFun g η₁ x) at hp
    rw [abs_of_nonneg hr₁.1, abs_of_nonneg hr₂.1] at hp
    have hb₁ := mul_le_mul_of_nonneg_right hr₁.2 (Real.sqrt_nonneg (normGradSqFun g η₂ x))
    have hb₂ := mul_le_mul_of_nonneg_right hr₂.2 (Real.sqrt_nonneg (normGradSqFun g η₁ x))
    simp only [one_mul] at hb₁ hb₂
    rw [ite_eq_left hfZ]
    exact (hp.trans (add_le_add hb₁ hb₂)).trans ((add_le_add hη₂ hη₁).trans_eq (add_comm _ _))
  · have hz : gradFun g (entropyRigidityWeight g f y Z α) x = 0 :=
      gradFun_eq_zero_of_eventuallyEq_zero g (notMem_tsupport_iff_eventuallyEq.mp hx)
    rw [normGradSqFun, hz]
    simp only [map_zero, Real.sqrt_zero]
    split_ifs <;> positivity
end

universe u v w

/-- A single positive constant, chosen before the model, manifold and all geometric
data, controls the actual weight gradient on the stated closed potential regions. -/
theorem exists_pos_entropyRigidityWeight_gradient_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Type u) (H : Type v) (M : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [I.Boundaryless]
      (g : SmoothRiemannianMetric I M) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ (y : Fin (Module.finrank ℝ E) → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) →
      ∀ (Z α : ℝ),
      α ∈ Ioc (0 : ℝ) ((1 / 2 : ℝ) ^ 2 / (2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) →
      ∀ x : M, Real.sqrt (normGradSqFun g (entropyRigidityWeight g f y Z α) x) ≤
        (if f x ∈ Icc (Z + 1) (Z + 2) then C * Real.sqrt (normGradSqFun g f x) else 0) +
        (if f x ≤ Z + 2 then (4 * C / α) *
          ∑ i, Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x)) else 0) := by
  obtain ⟨C, hC, hder⟩ := Real.exists_pos_deriv_smoothCutoff_bound
  refine ⟨C, hC, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ g f hf y hy Z α hα x
  exact weight_gradient_bound_of_cutoff_bound hC.le hder g hf y hy Z hα x

end RicciFlow.Bamler.Structure
