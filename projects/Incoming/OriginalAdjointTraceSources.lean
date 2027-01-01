/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGradientTrace

/-! # The same initial clocks work for every adjoint density -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection


/-- Simultaneous testing at one time, without differentiating the value trace estimate. -/
def nativeAdjointTraceContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ s b K V N : ℝ, s < b → 0 ≤ K → 0 ≤ V → 0 ≤ N → Ioc s b ⊆ D.regular →
    (∀ t ∈ Ioc s b, ∀ x, -K ≤ metricScalarAt (S.family.metric t) x) →
    (∀ d : ℝ, 0 < d → s + 2 * d ≤ b →
      slabVolumeBound S (s + d) d V ∧
      ∃ L : C^∞⟮I, M; ℝ⟯, exceptionalSlabBounds S (s + d) d L) →
    ∀ (h : C^∞⟮I, M; ℝ⟯) (u : ℝ → C^∞⟮I, M; ℝ⟯),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ Ioc s b, ∀ x, HasDerivAt (fun τ => u τ x)
      (ΔG (S.family.metric t) (u t) x) t) →
    (∀ t ∈ Ioc s b, ∀ x, |ΔG (S.family.metric t) h x| ≤ N) →
    (∀ t ∈ Ioc s b, ∀ x, |u t x - h x| ≤ N * (t - s)) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → s + 2 * d ≤ b →
      ∃ t ∈ Icc (s + d) (s + 2 * d),
        ∀ W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
        let m := fun x => (g t).inner x (W x) (W x)
        let p := fun x => (g t).inner x (W x) (gradFun (g t) (u t) x) -
          (g t).inner x (W x) (gradFun (g t) h x)
        Integrable m (μ t) →
          Integrable p (μ t) ∧ (∫ x, p x ∂μ t) ^ 2 ≤ C * d * ∫ x, m x ∂μ t

open private pointwise_quadratic from RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit

private lemma test_bound (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    let μ := riemannianVolumeMeasure I M g
    let q := normGradSqFun g f
    let p := fun x => g.inner x (W x) (gradFun g f x)
    let m := fun x => g.inner x (W x) (W x)
    Integrable q μ → Integrable m μ → Integrable p μ ∧
      (∫ x, p x ∂μ) ^ 2 ≤ (∫ x, q x ∂μ) * ∫ x, m x ∂μ := by
  intro μ q p m hq hm
  have h (r : ℝ) (x : M) : 0 ≤ m x * (r * r) + p x * (2 * r) + q x := by
    simpa only [one_mul, m, p, q, normGradSqFun_def] using
      pointwise_quadratic g x (W x) (gradFun g f x) 1 r one_pos
  have hp : Continuous p := (contMDiff_g_inner_of_smooth_sections g W (gradG g f)).continuous
  have hi : Integrable p μ := by
    refine (hm.add hq).mono' hp.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
    constructor <;> linarith only [h 1 x, h (-1) x]
  have hq' (r : ℝ) : 0 ≤ (∫ x, m x ∂μ) * (r * r) + (2 * ∫ x, p x ∂μ) * r +
      ∫ x, q x ∂μ := by
    have h₁ := hm.mul_const (r * r)
    have h₂ := hi.mul_const (2 * r)
    have he := integral_nonneg_of_ae (μ := μ) (Eventually.of_forall (h r))
    have h₃ : Integrable (fun x => m x * (r * r) + p x * (2 * r)) μ := h₁.add h₂
    rw [integral_add h₃ hq, integral_add h₁ h₂, integral_mul_const, integral_mul_const] at he
    linarith only [he]
  have he := discrim_le_zero hq'
  unfold discrim at he
  exact ⟨hi, by linarith only [he]⟩

/-- The clock is independent of the smooth adjoint density used to test the error. -/
theorem native_adjoint_trace {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeAdjointTraceContract S := by
  intro hS s b K V N hsb hk hv hn hreg hl hvol h u hu hd hN hf g μ
  obtain ⟨C, hc, hclock⟩ :=
    native_gradient_trace S hS s b K V N hsb hk hv hn hreg hl hvol h u hu hd hN hf
  refine ⟨C, hc, ?_⟩
  intro d he hb
  obtain ⟨t, ht, hi, hq⟩ := hclock d he hb
  refine ⟨t, ht, ?_⟩
  intro W m p hm
  let f := u t + (-1 : ℝ) • h
  have hgrad (x : M) : gradFun (g t) f x = gradFun (g t) (u t) x +
      (-1 : ℝ) • gradFun (g t) h x := by
    have hh : gradFun (g t) ⇑((-1 : ℝ) • h : C^∞⟮I, M; ℝ⟯) x =
        (-1 : ℝ) • gradFun (g t) h x :=
      Geometry.Operator.gradFun_const_smul (g t) (-1) (h.contMDiff.mdifferentiable (by simp) x)
    rw [← hh]
    exact Geometry.Operator.gradFun_add (g t) ((u t).contMDiff.mdifferentiable (by simp) x)
      (((-1 : ℝ) • h).contMDiff.mdifferentiable (by simp) x)
  have hfunc : p = fun x => (g t).inner x (W x) (gradFun (g t) f x) := by
    funext x
    rw [hgrad, map_add, map_smul, smul_eq_mul, neg_one_mul]
    rfl
  rw [hfunc]
  obtain ⟨hp, hh⟩ := test_bound (g t) f W hi hm
  exact ⟨hp, hh.trans (mul_le_mul_of_nonneg_right hq
    (integral_nonneg fun x => metric_inner_self_nonneg (g t) x (W x)))⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_adjoint_trace))

end DifferentialGeometry.PDE.RicciFlow
end
