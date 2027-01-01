/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFisherVariation

/-! # Cutoff logarithms recover the sharp Fisher bound -/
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
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

/-- The density has a finite upper bound. The core need only have
cutoffs tending to one almost everywhere, with vanishing capacity. -/
def nativeLogFisherTestContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (ρ : Sc) (K B : ℝ) (U : Set M), (∀ x, 0 < ρ x) → (∀ x, ρ x ≤ K) →
    nativeFisherTestBound g ρ U B →
    ∀ (χ : ℕ → Sc) (a : ℕ → ℝ),
    (∀ j, HasCompactSupport (χ j) ∧ tsupport (⇑(χ j)) ⊆ U ∧ ∀ x, χ j x ∈ Icc 0 1) →
    (∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1)) → Tendsto a atTop (𝓝 0) →
    (∀ j, Integrable (normGradSqFun g (χ j)) μ ∧
      (∫ x, normGradSqFun g (χ j) x ∂μ) ≤ a j) →
    Integrable (rowFisherDensity g ρ) μ ∧ (∫ x, rowFisherDensity g ρ x ∂μ) ≤ B

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
open DifferentialGeometry.Analysis
open private log_bound fisher_spatial from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher
open private fisher_log_grad from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction
open private mass_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma log_test_square (g : SmoothRiemannianMetric I M) (x : M)
    (a d : TangentSpace I x) (c l r C : ℝ) (hc : c ∈ Icc (0 : ℝ) 1)
    (hr : 0 < r) (hC : r * l ^ 2 ≤ C) :
    let w := (c * c) • a + l • (c • d + c • d)
    c ^ 2 * (r * g.inner x a a) ≤
      2 * g.inner x (r • a) w - r * g.inner x w w + 4 * C * g.inner x d d := by
  intro w
  let z := c • a + (2 * l) • d
  have he : 2 * g.inner x (r • a) w - r * g.inner x w w =
      c ^ 2 * (r * g.inner x a a) - 4 * (r * l ^ 2) * g.inner x d d +
        r * (1 - c ^ 2) * g.inner x z z := by
    simp only [w, z, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [g.symm x d a]
    ring
  have hq : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hp := mul_nonneg (mul_nonneg hr.le hq) (metric_inner_self_nonneg g x z)
  have hd := mul_le_mul_of_nonneg_right hC (metric_inner_self_nonneg g x d)
  linarith only [he, hp, hd]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma log_test_point (g : SmoothRiemannianMetric I M) (ρ χ : Sc)
    (hr : ∀ x, 0 < ρ x) (hl : ContMDiff I 𝓘(ℝ) ∞ (fun y => Real.log (ρ y)))
    (x : M) (hc : χ x ∈ Icc (0 : ℝ) 1) (C : ℝ) (hC : ρ x * Real.log (ρ x) ^ 2 ≤ C) :
    let w := fun y => χ y * χ y * Real.log (ρ y)
    χ x ^ 2 * rowFisherDensity g ρ x ≤
      2 * g.inner x (gradFun g ρ x) (gradFun g w x) - ρ x * normGradSqFun g w x +
        4 * C * normGradSqFun g χ x := by
  have hχ := χ.contMDiff.mdifferentiable (by simp) x
  have hχ2 : MDifferentiableAt I 𝓘(ℝ) (fun y => χ y * χ y) x := hχ.mul hχ
  have hlog := Real.hasDerivAt_log (hr x).ne'
  have he : gradFun g ρ x = ρ x • gradFun g (fun y => Real.log (ρ y)) x := by
    rw [gradFun_comp g hlog.differentiableAt (ρ.contMDiff.mdifferentiable (by simp) x),
      hlog.deriv, smul_smul, mul_inv_cancel₀ (hr x).ne', one_smul]
  dsimp only
  rw [← congrFun (fisher_log_grad g ρ hr) x]
  simp only [normGradSqFun_def]
  rw [Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hχ2 (hl.mdifferentiable (by simp) x),
    Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hχ hχ, he]
  exact log_test_square g x _ _ _ _ _ C hc (hr x) hC

omit [I.Boundaryless] in
private lemma log_test_integral (g : SmoothRiemannianMetric I M) (ρ χ : Sc)
    (hr : ∀ x, 0 < ρ x) (B C a : ℝ) (hC : 0 ≤ C) (hc : ∀ x, ρ x * Real.log (ρ x) ^ 2 ≤ C)
    (U : Set M) (hb : nativeFisherTestBound g ρ U B) (hs : HasCompactSupport χ)
    (hu : tsupport (⇑χ) ⊆ U) (ht : ∀ x, χ x ∈ Icc 0 1) :
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => χ x ^ 2 * rowFisherDensity g ρ x) μ →
    Integrable (normGradSqFun g χ) μ → (∫ x, normGradSqFun g χ x ∂μ) ≤ a →
    (∫ x, χ x ^ 2 * rowFisherDensity g ρ x ∂μ) ≤ B + 4 * C * a := by
  intro μ hi he ha
  have hl : ContMDiff I 𝓘(ℝ) ∞ (fun y => Real.log (ρ y)) :=
    fun y => (Real.contDiffAt_log.mpr (hr y).ne').contMDiffAt.comp y (ρ.contMDiff y)
  let w : Sc := ⟨fun x => χ x * χ x * Real.log (ρ x), (χ.contMDiff.mul χ.contMDiff).mul hl⟩
  have hw : HasCompactSupport w := (hs.mul_right (f' := (χ : M → ℝ))).mul_right
  have hsub : tsupport (⇑w) ⊆ tsupport (⇑χ) := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport χ
    intro hz
    exact hx (by change χ x * χ x * Real.log (ρ x) = 0; rw [hz, zero_mul, zero_mul])
  obtain ⟨hp, hd, h⟩ := hb w hw (hsub.trans hu)
  have hI := (hp.const_mul 2).sub hd
  have hle := integral_mono hi (hI.add (he.const_mul (4 * C)))
    (fun x => log_test_point g ρ χ hr hl x (ht x) C (hc x))
  rw [integral_add' hI (he.const_mul (4 * C)), integral_sub' (hp.const_mul 2) hd,
    integral_const_mul, integral_const_mul] at hle
  exact hle.trans (add_le_add h (mul_le_mul_of_nonneg_left ha (by positivity)))

/-- Compact variational testing followed by Fatou. In particular
integrability of the full Fisher density is an output. -/
theorem native_log_fisher_test (g : SmoothRiemannianMetric I M) :
    nativeLogFisherTestContract g := by
  unfold nativeLogFisherTestContract
  intro μ ρ K B U hr hK hb χ a hs ht ha he
  obtain ⟨C, hC, hc⟩ := log_bound K
  obtain ⟨_, hn, hi⟩ := fisher_spatial g ρ hr χ (fun j => (hs j).1)
  let F := fun j x => χ j x ^ 2 * rowFisherDensity g ρ x
  let u := fun j => B + 4 * C * a j
  have hbound (j : ℕ) : Integrable (F j) μ ∧ (∀ᵐ x ∂μ, 0 ≤ F j x) ∧
      (∫ x, F j x ∂μ) ≤ u j := by
    obtain ⟨hsj, hu, hv⟩ := hs j
    exact ⟨hi j, ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hn x),
      log_test_integral g ρ (χ j) hr B C (a j) hC (fun x => hc _ ⟨hr x, hK x⟩)
        U hb hsj hu hv (hi j) (he j).1 (he j).2⟩
  have hlimit : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (rowFisherDensity g ρ x)) := by
    filter_upwards [ht] with x hx
    simpa only [one_pow, one_mul] using (hx.pow 2).mul_const (rowFisherDensity g ρ x)
  have hu : Tendsto u atTop (𝓝 B) := by
    simpa only [mul_zero, add_zero] using (ha.const_mul (4 * C)).const_add B
  have hB : 0 ≤ B := ge_of_tendsto' hu fun j =>
    (integral_nonneg_of_ae (hbound j).2.1).trans (hbound j).2.2
  have hl := (ENNReal.tendsto_ofReal hu).liminf_eq
  obtain ⟨hf, _, h⟩ := mass_limit μ F _ u hbound hlimit (hl.trans_lt ENNReal.ofReal_lt_top)
  rw [hl, ENNReal.toReal_ofReal hB] at h
  exact ⟨hf, h⟩

end DifferentialGeometry.PDE.RicciFlow
end
