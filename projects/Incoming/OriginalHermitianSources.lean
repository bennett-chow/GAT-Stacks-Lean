/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianGradient

/-! # Compact Green transfer of the logarithmic estimate -/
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


/-- Compact spatial transfer. The error is the actual first-order cutoff energy. -/
def nativeLogGradientGreenContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (u χ : C^∞⟮I, M; ℝ⟯), HasCompactSupport χ →
    ∀ (J : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x),
    (∀ x v, J x (J x v) = -v) →
    (∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w) →
    ∀ N : ℝ, 0 < N →
    let μ := riemannianVolumeMeasure I M g
    let Q : C^∞⟮I, M; ℝ⟯ := ⟨_, normGradSqFun_contMDiff g u.contMDiff⟩
    let A := frobeniusSqGradVector g (fun y => gradFun g u y)
    let B := fun x => rowHermitianSquare g u x (J x)
    let y := fun x => 1 + Q x / N
    let l := fun x => Real.log (y x)
    let F := fun x => (1 + l x) / y x
    let R := fun x => χ x ^ 2 * (F x * (ΔG g Q x - 2 * A x) + A x / y x)
    let C := fun x => 128 * χ x ^ 2 * B x + 8 * N * (1 + l x) ^ 2 * normGradSqFun g χ x
    Continuous A → Integrable C μ → Integrable R μ ∧ (∫ x, R x ∂μ) ≤ ∫ x, C x ∂μ

open DifferentialGeometry.Analysis
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private compact_weight from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation

private def multiplier (N z : ℝ) := (1 + Real.log (1 + z / N)) / (1 + z / N)

private lemma multiplier_deriv {N z : ℝ} (hn : 0 < N) (hz : 0 ≤ z) :
    HasDerivAt (multiplier N) (-(Real.log (1 + z / N) / (N * (1 + z / N) ^ 2))) z := by
  have h : HasDerivAt (fun w : ℝ => 1 + w / N) (1 / N) z :=
    ((hasDerivAt_id' z).div_const N).const_add 1
  have hp : 0 < 1 + z / N := by positivity
  convert ((h.log hp.ne').const_add 1).div h hp.ne' using 1
  · rfl
  rw [div_mul_cancel₀ _ hp.ne']
  field_simp
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma multiplier_smooth (Q : C^∞⟮I, M; ℝ⟯) {N : ℝ} (hn : 0 < N)
    (hq : ∀ x, 0 ≤ Q x) : ContMDiff I 𝓘(ℝ) ∞ (fun x => multiplier N (Q x)) := by
  intro x
  have hp : 0 < 1 + Q x / N := by have := hq x; positivity
  have hy : ContDiffAt ℝ ∞ (fun z : ℝ => 1 + z / N) (Q x) := by fun_prop
  have hl : ContDiffAt ℝ ∞ (fun z : ℝ => Real.log (1 + z / N)) (Q x) :=
    hy.log hp.ne'
  have h : ContDiffAt ℝ ∞ (multiplier N) (Q x) :=
    (contDiffAt_const.add hl).div hy hp.ne'
  exact h.contMDiffAt.comp x (Q.contMDiff x)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma transfer (g : SmoothRiemannianMetric I M) (Q χ : C^∞⟮I, M; ℝ⟯)
    {N : ℝ} (hn : 0 < N) (hq : ∀ x, 0 ≤ Q x) (x : M) :
    let y := 1 + Q x / N
    let l := Real.log y
    g.inner x (gradFun g Q x)
      (gradFun g (fun z => χ z * χ z * multiplier N (Q z)) x) =
      2 * χ x * ((1 + l) / y) * g.inner x (gradFun g Q x) (gradFun g χ x) -
        χ x ^ 2 * (l / (N * y ^ 2)) * normGradSqFun g Q x := by
  intro y l
  have hc := χ.contMDiff.mdifferentiable (by simp) x
  have hχ : MDifferentiableAt I 𝓘(ℝ) (fun z => χ z * χ z) x := hc.mul hc
  have hm := (multiplier_smooth Q hn hq).mdifferentiable (by simp) x
  have hd := multiplier_deriv hn (hq x)
  rw [Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hχ hm,
    Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hc hc,
    gradFun_comp g hd.differentiableAt (Q.contMDiff.mdifferentiable (by simp) x), hd.deriv]
  simp only [map_add, map_smul, smul_eq_mul, normGradSqFun_def, multiplier, l, y]
  ring

/-- Spatial inequality for the time derivative of the full logarithmic primitive. -/
theorem native_log_gradient_green (g : SmoothRiemannianMetric I M) :
    nativeLogGradientGreenContract g := by
  intro u χ hs J hj hi N hn μ Q A B y l F R C ha hc
  have hq : ∀ x, 0 ≤ Q x := fun x => metric_inner_self_nonneg g x _
  have hy : ∀ x, 0 < y x := by
    intro x
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (hq x) hn.le)
  have hf : ContMDiff I 𝓘(ℝ) ∞ F := multiplier_smooth Q hn hq
  have hr : Integrable R μ := by
    have hcy : Continuous y := continuous_const.add (Q.contMDiff.continuous.div_const N)
    exact compact_weight g χ hs
      ((hf.continuous.mul ((Δ_g_contMDiff g Q).continuous.sub (continuous_const.mul ha))).add
        (ha.div hcy fun x => (hy x).ne'))
  let h : C^∞⟮I, M; ℝ⟯ := ⟨fun x => χ x * χ x * F x,
    (χ.contMDiff.mul χ.contMDiff).mul hf⟩
  have hh : HasCompactSupport h := (hs.mul_right (f' := (χ : M → ℝ))).mul_right
  let p := fun x => g.inner x (gradFun g Q x) (gradFun g h x)
  let b := fun x => h x * ΔG g Q x
  obtain ⟨hp, hb, hg⟩ : Integrable p μ ∧ Integrable b μ ∧
      (∫ x, p x ∂μ) = -(∫ x, b x ∂μ) := compact_scalar_green g (gradG g Q) h hh
  have hm : (∫ x, R x - (p x + b x) ∂μ) ≤ ∫ x, C x ∂μ := by
    refine integral_mono (hr.sub (hp.add hb)) hc ?_
    intro x
    change R x - (p x + b x) ≤ C x
    have he : p x = 2 * χ x * F x * g.inner x (gradFun g Q x) (gradFun g χ x) -
        χ x ^ 2 * (l x / (N * y x ^ 2)) * normGradSqFun g Q x :=
      transfer g Q χ hn hq x
    have ht : χ x ^ 2 * (-2 * F x * A x + l x / (N * y x ^ 2) * normGradSqFun g Q x +
        A x / y x) - 2 * χ x * F x * g.inner x (gradFun g Q x) (gradFun g χ x) ≤ C x :=
      native_log_gradient_budget g u χ x (J x) (hj x) (hi x) N hn
    have hb' : b x = χ x * χ x * F x * ΔG g Q x := rfl
    rw [he, hb']
    dsimp only [R]
    linarith only [ht]
  have hpb : Integrable (fun x => p x + b x) μ := hp.add hb
  rw [integral_sub hr hpb, integral_add hp hb, hg, neg_add_cancel, sub_zero] at hm
  exact ⟨hr, hm⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_log_gradient_green))

end DifferentialGeometry.PDE.RicciFlow
end
