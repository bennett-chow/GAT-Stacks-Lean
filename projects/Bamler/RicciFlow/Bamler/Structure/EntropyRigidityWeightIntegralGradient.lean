/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.EntropyRigidityWeightGradient
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.PotentialSublevelMeasure
import RicciFlow.Geometry.Operator.Hessian.GradientNorm
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Integrated gradient of the actual entropy-rigidity weight

The intrinsic-volume estimate in Bamler III, arXiv:2009.03243v2,
`eq_nab_eta1`, `eq_nab_eta2` and `eq_nab_w_bound`. Both Cauchy--Schwarz
factors use the SAME coordinate sublevel; the density conversion uses Z+2.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
  DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff BigOperators ENNReal

namespace RicciFlow.Bamler.Structure

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

private theorem integral_weight_gradient_of_pointwise
    {C : ℝ} (hC : 0 ≤ C) (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (y : Fin (Module.finrank ℝ E) → M → ℝ) (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i))
    {Z α W A δ : ℝ} (hα : 0 < α) (hW : W ≤ 0)
    (hpoint : ∀ x, Real.sqrt (normGradSqFun g (entropyRigidityWeight g f y Z α) x) ≤
      (if f x ∈ Icc (Z + 1) (Z + 2) then C * Real.sqrt (normGradSqFun g f x) else 0) +
      (if f x ≤ Z + 2 then (4 * C / α) *
        ∑ i, Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x)) else 0))
    (hA : (∫ x, normGradSqFun g f x ∂perelmanWeightedMeasure
      (riemannianVolumeMeasure I M g) (Module.finrank ℝ E) 1 f) ≤ A)
    (hδ : (∫ x, |f x - (∑ i, y i x ^ 2) / 4 - W| ∂perelmanWeightedMeasure
      (riemannianVolumeMeasure I M g) (Module.finrank ℝ E) 1 f) ≤ δ)
    (hH : (∫ x, ∑ i, Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x))
      ∂perelmanWeightedMeasure (riemannianVolumeMeasure I M g) (Module.finrank ℝ E) 1 f) ≤ δ) :
    (∫ x in {x | (∑ i, y i x ^ 2) / 4 ≤ Z},
      Real.sqrt (normGradSqFun g (entropyRigidityWeight g f y Z α) x)
      ∂riemannianVolumeMeasure I M g) ≤
        C * (Real.exp (Z + 2) / perelmanDensityPrefactor (Module.finrank ℝ E) 1) *
          (Real.sqrt A * Real.sqrt δ + 4 * δ / α) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let ν := perelmanWeightedMeasure μ (Module.finrank ℝ E) 1 f
  let ρ := perelmanDensity (Module.finrank ℝ E) 1 f
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hρ : Continuous ρ := continuous_const.mul hf.continuous.neg.rexp
  have hρI : Integrable ρ μ := hρ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hρI.2
  have intμ {F : M → ℝ} (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have intν {F : M → ℝ} (hF : Continuous F) : Integrable F ν :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Q := fun x => (∑ i, y i x ^ 2) / 4
  let D := fun x => |f x - Q x - W|
  let V := normGradSqFun g f
  let Hs := fun x => ∑ i, Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x))
  let S := {x | Q x ≤ Z}
  let B₁ := {x | f x ∈ Icc (Z + 1) (Z + 2)}
  let B₂ := {x | f x ≤ Z + 2}
  let K := Real.exp (Z + 2) / perelmanDensityPrefactor (Module.finrank ℝ E) 1
  have hK : 0 ≤ K := div_nonneg (Real.exp_pos _).le (prefactor_pos _ (by norm_num)).le
  have hQ : Continuous Q :=
    (continuous_finsetSum _ fun i _ => (hy i).continuous.pow 2).div_const 4
  have hD : Continuous D := ((hf.continuous.sub hQ).sub continuous_const).abs
  have hV : Continuous V := normGradSqFun_continuous g hf
  have hV0 (x : M) : 0 ≤ V x := normGradSqFun_nonneg g f x
  have hHs : Continuous Hs := continuous_finsetSum _ fun i _ =>
    (normSq_hessTensorAt_contMDiff g (hy i)).continuous.sqrt
  have hHs0 (x : M) : 0 ≤ Hs x := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hS : MeasurableSet S := measurableSet_le hQ.measurable measurable_const
  have hB₁ : MeasurableSet B₁ := measurableSet_Icc.preimage hf.continuous.measurable
  have hB₂ : MeasurableSet B₂ := measurableSet_le hf.continuous.measurable measurable_const
  have hmass : (∫ _x in S ∩ B₁, (1 : ℝ) ∂ν) ≤ δ := by
    calc
      _ ≤ ∫ x in S ∩ B₁, D x ∂ν := by
        apply setIntegral_mono_on (integrable_const 1).integrableOn (intν hD).integrableOn
          (hS.inter hB₁)
        intro x hx
        have hlow : Z + 1 ≤ f x := hx.2.1
        have hq : Q x ≤ Z := hx.1
        exact (show (1 : ℝ) ≤ f x - Q x - W by linarith).trans (le_abs_self _)
      _ ≤ ∫ x, D x ∂ν :=
        setIntegral_le_integral (intν hD) (Eventually.of_forall fun _ => abs_nonneg _)
      _ ≤ δ := hδ
  have henergy : (∫ x in S ∩ B₁, V x ∂ν) ≤ A :=
    (setIntegral_le_integral (intν hV) (Eventually.of_forall hV0)).trans hA
  have hsqrt : (∫ x in S ∩ B₁, Real.sqrt (V x) ∂ν) ≤ Real.sqrt A * Real.sqrt δ := by
    have hc := integral_sqrt_mul_sqrt_le (intν hV).integrableOn
      ((integrable_const 1 : Integrable (fun _ : M => (1 : ℝ)) ν).integrableOn)
      hV0 (fun _ => zero_le_one) (μ := ν.restrict (S ∩ B₁))
    simp only [Real.sqrt_one, mul_one] at hc
    exact hc.trans (mul_le_mul (Real.sqrt_le_sqrt henergy) (Real.sqrt_le_sqrt hmass)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hfirst : (∫ x in S ∩ B₁, Real.sqrt (V x) ∂μ) ≤ K * (Real.sqrt A * Real.sqrt δ) := by
    have hc := integrableOn_and_setIntegral_le_perelmanWeightedMeasure μ
      (Module.finrank ℝ E) (by norm_num : (0 : ℝ) < 1) hf.continuous.measurable
      (hS.inter hB₁) (B := Z + 2) (fun _ hx => hx.2.2)
      (fun x => Real.sqrt_nonneg (V x)) (intν hV.sqrt).integrableOn
    exact hc.2.trans (mul_le_mul_of_nonneg_left hsqrt hK)
  have hsecond : (∫ x in S ∩ B₂, Hs x ∂μ) ≤ K * δ := by
    have hc := integrableOn_and_setIntegral_le_perelmanWeightedMeasure μ
      (Module.finrank ℝ E) (by norm_num : (0 : ℝ) < 1) hf.continuous.measurable
      (hS.inter hB₂) (B := Z + 2) (fun _ hx => hx.2) hHs0 (intν hHs).integrableOn
    exact hc.2.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral (intν hHs) (Eventually.of_forall hHs0)).trans hH) hK)
  let F₁ := B₁.indicator (fun x => C * Real.sqrt (V x))
  let F₂ := B₂.indicator (fun x => (4 * C / α) * Hs x)
  have hI₁ : Integrable F₁ μ := ((intμ hV.sqrt).const_mul C).indicator hB₁
  have hI₂ : Integrable F₂ μ := ((intμ hHs).const_mul (4 * C / α)).indicator hB₂
  have hw := (entropyRigidityWeight_spec g hf y hy Z hα).1
  have hIw := intμ (normGradSqFun_continuous g hw).sqrt
  calc
    _ ≤ ∫ x in S, (F₁ x + F₂ x) ∂μ := by
      apply setIntegral_mono_on hIw.integrableOn (hI₁.add hI₂).integrableOn hS
      intro x _
      simpa only [F₁, F₂, Pi.add_apply, Set.indicator, B₁, B₂, mem_ofPred_eq, V, Hs]
        using hpoint x
    _ = C * (∫ x in S ∩ B₁, Real.sqrt (V x) ∂μ) +
        (4 * C / α) * ∫ x in S ∩ B₂, Hs x ∂μ := by
      rw [integral_add hI₁.integrableOn hI₂.integrableOn]
      simp only [F₁, F₂, setIntegral_indicator hB₁, setIntegral_indicator hB₂,
        integral_const_mul]
    _ ≤ C * (K * (Real.sqrt A * Real.sqrt δ)) + (4 * C / α) * (K * δ) :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst hC)
        (mul_le_mul_of_nonneg_left hsecond (div_nonneg (mul_nonneg (by norm_num) hC) hα.le))
    _ = _ := by ring
end

universe u v w

/-- One universal constant bounds the actual integrated weight gradient using
only the potential defect, summed Hessian and potential energy budgets. -/
theorem exists_pos_entropyRigidityWeight_integral_gradient_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Type u) (H : Type v) (M : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [I.Boundaryless]
      (g : SmoothRiemannianMetric I M) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ (y : Fin (Module.finrank ℝ E) → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) →
      ∀ (Z α W A δ : ℝ),
      α ∈ Ioc (0 : ℝ) ((1 / 2 : ℝ) ^ 2 / (2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) →
      W ≤ 0 →
      let μ := riemannianVolumeMeasure I M g
      let ν := perelmanWeightedMeasure μ (Module.finrank ℝ E) 1 f
      (∫ x, normGradSqFun g f x ∂ν) ≤ A →
      (∫ x, |f x - (∑ i, y i x ^ 2) / 4 - W| ∂ν) ≤ δ →
      (∫ x, ∑ i, Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x)) ∂ν) ≤ δ →
      (∫ x in {x | (∑ i, y i x ^ 2) / 4 ≤ Z},
        Real.sqrt (normGradSqFun g (entropyRigidityWeight g f y Z α) x) ∂μ) ≤
          C * (Real.exp (Z + 2) / perelmanDensityPrefactor (Module.finrank ℝ E) 1) *
            (Real.sqrt A * Real.sqrt δ + 4 * δ / α) := by
  obtain ⟨C, hC, hb⟩ := exists_pos_entropyRigidityWeight_gradient_bound.{u,v,w}
  refine ⟨C, hC, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ g f hf y hy Z α W A δ hα hW μ ν hA hδ hH
  exact integral_weight_gradient_of_pointwise hC.le g hf y hy hα.1 hW
    (hb E H M I g f hf y hy Z α hα) hA hδ hH

end RicciFlow.Bamler.Structure
