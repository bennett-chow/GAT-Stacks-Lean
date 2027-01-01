/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenHeatPair
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardHeatMass

/-! # Uniform control of the whole square by one compact test -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- The cutoff precedes the time and the bounded measurable difference. -/
def nativeUniformHeatTestContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s c K B : ℝ, s < c → Ico s c ⊆ D.regular → 0 ≤ K →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    (∀ r ∈ Ioo s c, ∀ x, -K ≤ metricScalarAt (g r) x) →
    slabLogLaplacian S s (c - s) → IsFiniteMeasure (μ s) →
    ∀ ε : ℝ, 0 < ε → ∃ (χ : C^∞⟮II, M; ℝ⟯) (A : ℝ), 0 ≤ A ∧
      HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ r ∈ Ioo s c, (∫ x, |ΔG (g r) χ x| ∂μ r) ≤ A) ∧
      ∀ t ∈ Ico s c, ∀ d : M → ℝ, Measurable d → (∀ x, |d x| ≤ 2 * B) →
        Real.exp (-K * (t - s)) * (∫ x, χ x * d x ^ 2 ∂μ t) ≤ (t - s) * ((2 * B) ^ 2 * A) →
        (∫ x, d x ^ 2 ∂μ t) < ε

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ConvexLogCutoff
open private lap_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets

private lemma split_square {X : Type*} [MeasurableSpace X] {μ Ω : Measure X}
    [IsFiniteMeasure Ω] (hμ : μ ≤ Ω) {d χ : X → ℝ} {b : ℝ}
    (hd : Measurable d) (hb : ∀ x, |d x| ≤ b) (hc : Measurable χ)
    (hp : ∀ x, χ x ∈ Icc 0 1) :
    (∫ x, d x ^ 2 ∂μ) ≤ (∫ x, χ x * d x ^ 2 ∂μ) + ∫ x, (1 - χ x) * b ^ 2 ∂Ω := by
  have hsq (x : X) : d x ^ 2 ≤ b ^ 2 :=
    sq_le_sq.mpr ((hb x).trans (le_abs_self _))
  have hi : Integrable (fun x => χ x * d x ^ 2) Ω := by
    refine (integrable_const (b ^ 2)).mono'
      (hc.mul (hd.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp x).1 (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (hp x).2).trans (hsq x)
  have hj : Integrable (fun x => (1 - χ x) * b ^ 2) Ω := by
    refine (integrable_const (b ^ 2)).mono'
      ((measurable_const.sub hc).mul measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hp x).2) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (hp x).1)
  refine le_trans ?_ (add_le_add le_rfl (integral_mono_measure hμ
    (ae_of_all _ fun x => mul_nonneg (sub_nonneg.mpr (hp x).2) (sq_nonneg _)) hj))
  rw [← integral_add (hi.mono_measure hμ) (hj.mono_measure hμ)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    ((hi.mono_measure hμ).add (hj.mono_measure hμ)) (ae_of_all _ fun x => ?_)
  have h := mul_le_mul_of_nonneg_left (hsq x) (sub_nonneg.mpr (hp x).2)
  change d x ^ 2 ≤ χ x * d x ^ 2 + (1 - χ x) * b ^ 2
  linarith only [h]

private lemma small_tail {X : Type*} [MeasurableSpace X] (Ω : Measure X)
    [IsFiniteMeasure Ω] (b : ℝ) (χ : ℕ → X → ℝ) (hc : ∀ j, Measurable (χ j))
    (hp : ∀ j x, χ j x ∈ Icc 0 1) (hl : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) :
    Tendsto (fun j => ∫ x, (1 - χ j x) * b ^ 2 ∂Ω) atTop (𝓝 0) := by
  rw [← integral_zero X ℝ (μ := Ω)]
  refine tendsto_integral_of_dominated_convergence (fun _ => b ^ 2)
    (fun j => ((measurable_const.sub (hc j)).mul measurable_const).aestronglyMeasurable)
    (integrable_const _) (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · have h := hp j x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ h.1)
  simpa only [sub_self, zero_mul] using ((hl x).const_sub 1).mul_const (b ^ 2)

/-- Simultaneous smallness of the weighted interior cost and the full complement. -/
theorem native_uniform_heat_test {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeUniformHeatTestContract S := by
  intro hS s c K B h hr hk g μ hK hl hμ ε hε
  let Ω := ENNReal.ofReal (Real.exp (K * (c - s))) • μ s
  have hΩ : IsFiniteMeasure Ω := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hd (t : ℝ) (ht : t ∈ Ico s c) : μ t ≤ Ω := by
    rcases ht.1.eq_or_lt with e | he
    · subst t
      intro A
      unfold Ω
      rw [Measure.smul_apply, smul_eq_mul]
      apply le_mul_of_one_le_left zero_le
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        (Real.one_le_exp (mul_nonneg hk (sub_nonneg.mpr h.le)))
    exact regular_volume_bound S hS hk hr hK ⟨he, ht.2⟩
  obtain ⟨L, C, hL, hc, hf⟩ := hl
  let χ := logCut L
  have hs := logCut_support L hc
  have hp (j : ℕ) (x : M) : χ j x ∈ Icc 0 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  have hw (x : M) : Tendsto (fun j => χ j x) atTop (𝓝 1) := tendsto_cutoff (-L x)
  have ht := small_tail Ω (2 * B) (fun j => χ j)
    (fun j => (χ j).contMDiff.continuous.measurable) hp hw
  let A := fun j : ℕ => 2 * |C| / ((j : ℝ) + 1)
  have hA : Tendsto A atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have hsum := (((hA.const_mul ((2 * B) ^ 2)).const_mul (c - s)).const_mul
    (Real.exp (K * (c - s)))).add ht
  rw [mul_zero, mul_zero, mul_zero, add_zero] at hsum
  obtain ⟨j, hj⟩ := (hsum.eventually (gt_mem_nhds hε)).exists
  have ha : 0 ≤ A j := by unfold A; positivity
  refine ⟨χ j, A j, ha, hs j, hp j, ?_, ?_⟩
  · intro r hrc
    have hf' := hf (r - s) ⟨sub_nonneg.mpr hrc.1.le, sub_le_sub hrc.2.le le_rfl⟩
    rw [show s + (r - s) = r by ring] at hf'
    obtain ⟨_, hh⟩ := lap_cost (g r) L j (hs j) C hf'
    exact hh.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) (by positivity))
  intro t htc d hm hb hcost
  refine lt_of_le_of_lt (split_square (hd t htc) hm hb
    (χ j).contMDiff.continuous.measurable (hp j)) (lt_of_le_of_lt (add_le_add ?_ le_rfl) hj)
  rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hcost
  have hts := sub_nonneg.mpr htc.1
  have hle := sub_le_sub htc.2.le (le_refl s)
  exact hcost.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hk))
    (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity) (Real.exp_pos _).le)

end DifferentialGeometry.PDE.RicciFlow
end
