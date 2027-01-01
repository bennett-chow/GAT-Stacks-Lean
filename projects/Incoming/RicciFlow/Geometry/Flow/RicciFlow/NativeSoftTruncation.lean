/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenHessian
import RicciFlow.Analysis.Metric.ScalarDifferenceBudget
import DifferentialGeometry.Geometry.Operator.HessianComposition

/-! # Exponential truncation and the signed scalar difference -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric I M
local notation "Vec" => Cₛ^∞⟮I; E, (fun p : M => TangentSpace I p)⟯

/-- The truncation is smooth on the entire line. The two energy bounds
use only the logarithmic energy of the unbounded family. -/
def nativeSoftTruncationContract (g : Met) : Prop :=
  ∀ (P : Sc) (K : ℝ), (∀ x, 1 ≤ P x) → 0 < K →
    ∃ θ τ : Sc, (∀ x, θ x = Real.exp (-(P x) / (2 * K)) ∧ τ x = 2 * K * (1 - θ x) ∧
      θ x ∈ Icc 0 1 ∧ τ x ∈ Icc 0 (min (P x) (2 * K)) ∧ 1 - θ x ≤ P x / (2 * K)) ∧
    (∀ x, ∀ u : TangentSpace I x,
      let c := -(θ x) / (2 * K)
      c ∈ Icc (-(3 / (4 * K))) 0 ∧
      mvfderiv I θ x u = c * mvfderiv I P x u ∧
      hessFun g τ x u u = θ x * hessFun g P x u u + c * (mvfderiv I P x u) ^ 2) ∧
    ∀ ν : Measure M, let F := normGradSqFun g (fun x => Real.log (P x))
      Integrable F ν →
      Integrable (normGradSqFun g θ) ν ∧ Integrable (normGradSqFun g τ) ν ∧
      (∫ x, normGradSqFun g θ x ∂ν) ≤ (∫ x, F x ∂ν) ∧
      (∫ x, normGradSqFun g τ x ∂ν) ≤ (2 * K) ^ 2 * (∫ x, F x ∂ν)

open private differential_scalar_comp from DifferentialGeometry.Geometry.Operator.HessianComposition

private def weight (K t : ℝ) := Real.exp (-t / (2 * K))
private def trunc (K t : ℝ) := 2 * K * (1 - weight K t)

private lemma weight_deriv (K t : ℝ) :
    deriv (weight K) t = -weight K t / (2 * K) := by
  have h := (((hasDerivAt_id' t).neg).div_const (2 * K)).exp
  refine h.deriv.trans ?_
  change weight K t * (-1 / (2 * K)) = _
  ring

private lemma trunc_deriv {K : ℝ} (hK : 0 < K) : deriv (trunc K) = weight K := by
  funext t
  have hs : ContDiff ℝ ∞ (weight K) := by unfold weight; fun_prop
  have h := ((hs.differentiable (by simp) t).hasDerivAt.const_sub 1).const_mul (2 * K)
  refine h.deriv.trans ?_
  rw [weight_deriv]
  field_simp

private lemma weight_bounds {K t : ℝ} (hK : 0 < K) (ht : 1 ≤ t) :
    weight K t ∈ Icc 0 1 ∧ trunc K t ∈ Icc 0 (min t (2 * K)) ∧
      1 - weight K t ≤ t / (2 * K) ∧
      -weight K t / (2 * K) ∈ Icc (-(3 / (4 * K))) 0 ∧
      |deriv (weight K) t * t| ≤ 1 ∧ |deriv (trunc K) t * t| ≤ 2 * K := by
  have hk : 0 < 2 * K := by positivity
  have ht' := zero_le_one.trans ht
  have hw : 0 ≤ weight K t := (Real.exp_pos _).le
  have hw' : weight K t ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht') hk.le)
  have hgap : 1 - weight K t ≤ t / (2 * K) := by
    unfold weight
    rw [neg_div]
    linarith only [Real.add_one_le_exp (-(t / (2 * K)))]
  have hcost : weight K t * t ≤ 2 * K := by
    unfold weight
    rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀ hk).mp (by linarith only [Real.add_one_le_exp (t / (2 * K))])
  refine ⟨⟨hw, hw'⟩, ⟨mul_nonneg hk.le (sub_nonneg.mpr hw'), le_min
    ((le_div_iff₀' hk).mp hgap) (mul_le_of_le_one_right hk.le (by linarith))⟩, hgap,
    ⟨?_, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) hk.le⟩, ?_, ?_⟩
  · field_simp
    linarith
  · rw [weight_deriv, neg_div, neg_mul, abs_neg, div_mul_eq_mul_div,
      abs_of_nonneg (div_nonneg (mul_nonneg hw ht') hk.le)]
    exact (div_le_iff₀ hk).mpr (by simpa)
  · rw [trunc_deriv hK, abs_of_nonneg (mul_nonneg hw ht')]
    exact hcost

omit [T2Space M] in
private lemma composition_energy (g : Met) (P : Sc) (hP : ∀ x, 1 ≤ P x)
    (ν : Measure M) (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (A : ℝ)
    (ha : ∀ x, |deriv u (P x) * P x| ≤ A)
    (hi : Integrable (normGradSqFun g (fun x => Real.log (P x))) ν) :
    Integrable (normGradSqFun g (fun x => u (P x))) ν ∧
    (∫ x, normGradSqFun g (fun y => u (P y)) x ∂ν) ≤
      A ^ 2 * (∫ x, normGradSqFun g (fun y => Real.log (P y)) x ∂ν) := by
  let L := fun x => Real.log (P x)
  let V := fun x => u (P x)
  have hle (x : M) : normGradSqFun g V x ≤ A ^ 2 * normGradSqFun g L x := by
    have hp : 0 < P x := zero_lt_one.trans_le (hP x)
    have hlog := Real.hasDerivAt_log hp.ne'
    have hP' : gradFun g P x = P x • gradFun g L x := by
      unfold L
      rw [gradFun_comp g hlog.differentiableAt (P.contMDiff.mdifferentiable (by simp) x),
        hlog.deriv, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    have he : normGradSqFun g V x = (deriv u (P x) * P x) ^ 2 * normGradSqFun g L x := by
      unfold V
      rw [normGradSqFun_def, gradFun_comp g (hu.differentiable (by simp) _)
        (P.contMDiff.mdifferentiable (by simp) x), hP', normGradSqFun_def]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha x) 2)
      (normGradSqFun_nonneg g L x)
  have hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ V := hu.contMDiff.comp P.contMDiff
  have hb := hi.const_mul (A ^ 2)
  have hj : Integrable (normGradSqFun g V) ν := hb.mono'
    (normGradSqFun_continuous g hv).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (normGradSqFun_nonneg g V x)).trans_le (hle x))
  refine ⟨hj, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hj hb hle

/-- A globally smooth concave function suffices. The loss in the cutoff
is bounded by P/(2K), and the gradient costs use the same row. -/
theorem native_soft_truncation (g : Met) : nativeSoftTruncationContract g := by
  intro P K hp hk
  have hw : ContDiff ℝ ∞ (weight K) := by unfold weight; fun_prop
  have ht : ContDiff ℝ ∞ (trunc K) := by unfold trunc; fun_prop
  let θ : Sc := ⟨fun x => weight K (P x), hw.contMDiff.comp P.contMDiff⟩
  let τ : Sc := ⟨fun x => trunc K (P x), ht.contMDiff.comp P.contMDiff⟩
  have h (x : M) := weight_bounds hk (hp x)
  refine ⟨θ, τ, fun x => ⟨rfl, rfl, (h x).1, (h x).2.1, (h x).2.2.1⟩, ?_, ?_⟩
  · intro x u c
    refine ⟨(h x).2.2.2.1, ?_, ?_⟩
    · have he := differential_scalar_comp (I := I) x (hw.differentiable (by simp) _)
        (P.contMDiff.mdifferentiable (by simp) x) u
      rw [weight_deriv] at he
      exact he
    change hessFun g (fun y => trunc K (P y)) x u u =
      weight K (P x) * hessFun g P x u u + (-weight K (P x) / (2 * K)) *
        (mvfderiv I P x u) ^ 2
    rw [hessFun_comp g ht P.contMDiff, trunc_deriv hk, weight_deriv]
    ring
  intro ν F hi
  obtain ⟨h₁, h₂⟩ := composition_energy g P hp ν _ hw 1 (fun x => (h x).2.2.2.2.1) hi
  obtain ⟨h₃, h₄⟩ := composition_energy g P hp ν _ ht (2 * K) (fun x => (h x).2.2.2.2.2) hi
  rw [one_pow, one_mul] at h₂
  exact ⟨h₁, h₃, h₂, h₄⟩

end DifferentialGeometry.PDE.RicciFlow
end
