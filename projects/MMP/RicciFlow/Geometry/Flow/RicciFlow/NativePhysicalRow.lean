/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntrinsicHeat
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Probability rows in the physical source space -/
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
variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U]

/-- The scalar heat assumptions on bounded continuous tests at a fixed gap.
Only nonnegative tests enter the integral bound. -/
def nativeHeatFunctional (μ : Measure U) (K : ℝ) (L : (U →ᵇ ℝ) →ₗ[ℝ] ℝ) : Prop :=
  L 1 = 1 ∧ ∀ f : U →ᵇ ℝ, (∀ x, 0 ≤ f x) →
    0 ≤ L f ∧ L f ≤ K * ∫ x, f x ∂μ

/-- The row represents this very functional on the original measure. -/
def nativePhysicalProbability (μ : Measure U) (K : ℝ) (L : (U →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (k : Lp ℝ 2 μ) : Prop :=
  (∀ᵐ x ∂μ, 0 ≤ k x ∧ k x ≤ K) ∧ (∫ x, k x ∂μ) = 1 ∧ ‖k‖ ^ 2 ≤ K ∧
    ∀ f : U →ᵇ ℝ, (∫ x, k x * f x ∂μ) = L f

/-- Riesz representation with mass, order bounds and a unique physical class. -/
def nativePhysicalRowContract (μ : Measure U) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∀ L : (U →ᵇ ℝ) →ₗ[ℝ] ℝ, nativeHeatFunctional μ K L →
    ∃! k : Lp ℝ 2 μ, nativePhysicalProbability μ K L k

variable [BorelSpace U] {μ : Measure U} [IsFiniteMeasure μ]
variable {K : ℝ} {L : (U →ᵇ ℝ) →ₗ[ℝ] ℝ}

private abbrev testMap (μ : Measure U) [IsFiniteMeasure μ] :
    (U →ᵇ ℝ) →L[ℝ] Lp ℝ 2 μ := BoundedContinuousFunction.toLp 2 μ ℝ

private lemma test_inner (k : Lp ℝ 2 μ) (f : U →ᵇ ℝ) :
    ⟪k, testMap μ f⟫_ℝ = ∫ x, k x * f x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f] with x hx
  rw [Real.inner_apply]
  exact congrArg (k x * ·) hx

private lemma test_square (f : U →ᵇ ℝ) :
    ‖testMap μ f‖ ^ 2 = ∫ x, f x * f x ∂μ := by
  rw [← real_inner_self_eq_norm_sq, test_inner]
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f] with x hx
  exact congrArg (· * f x) hx

private lemma test_estimate (hK : 0 ≤ K) (h : nativeHeatFunctional μ K L)
    (f : U →ᵇ ℝ) : ‖L f‖ ≤ Real.sqrt K * ‖testMap μ f‖ := by
  have h0 := (h.2 (f * f - (2 * L f) • f + (L f ^ 2) • 1) (by
    intro x
    change 0 ≤ f x * f x - (2 * L f) * f x + L f ^ 2 * 1
    nlinarith only [sq_nonneg (f x - L f)])).1
  rw [map_add, map_sub, map_smul, map_smul, h.1, smul_eq_mul, smul_eq_mul] at h0
  have h1 := (h.2 (f * f) fun x => mul_self_nonneg (f x)).2
  have h2 : (L f) ^ 2 ≤ K * ‖testMap μ f‖ ^ 2 := by
    rw [test_square]
    exact le_trans (by linarith only [h0] : (L f) ^ 2 ≤ L (f * f)) h1
  have ha := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg _)] at ha
  exact ha

variable [NormalSpace U] [μ.WeaklyRegular]

private lemma test_dense (μ : Measure U) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    DenseRange (testMap μ) :=
  BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (by norm_num)

omit [NormalSpace U] [μ.WeaklyRegular] in
private lemma test_posPart (f : U →ᵇ ℝ) :
    Lp.posPart (testMap μ f) = testMap μ (f ⊔ 0) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart (testMap μ f), BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f,
    BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (f ⊔ 0)] with x hx hf hg
  exact hx.trans ((congrArg (max · (0 : ℝ)) hf).trans hg.symm)

private lemma test_positive (k : Lp ℝ 2 μ)
    (h : ∀ f : U →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ ⟪k, testMap μ f⟫_ℝ) :
    ∀ᵐ x ∂μ, 0 ≤ k x := by
  have hclosed : ∀ v : Lp ℝ 2 μ, 0 ≤ ⟪k, Lp.posPart v⟫_ℝ := by
    intro v
    refine (test_dense μ).induction_on v
      (isClosed_le continuous_const (continuous_const.inner Lp.continuous_posPart)) ?_
    intro f
    rw [test_posPart]
    exact h _ (fun x => le_max_right (f x) 0)
  let n := Lp.negPart k
  have hneg : ⟪k, n⟫_ℝ = -(‖n‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
      ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_negPart_eq_max k] with x hx
    change ⟪k x, Lp.negPart k x⟫_ℝ = -⟪Lp.negPart k x, Lp.negPart k x⟫_ℝ
    rw [Real.inner_apply, Real.inner_apply, hx]
    rcases le_total (-k x) 0 with hx' | hx'
    · rw [max_eq_right hx']
      ring
    rw [max_eq_left hx']
    ring
  have hn : 0 ≤ -(‖n‖ ^ 2) := (hclosed (-k)).trans_eq hneg
  have he : n = 0 := norm_eq_zero.mp (by nlinarith only [hn])
  have ha : ⇑n =ᵐ[μ] (fun _ => 0) := he ▸ Lp.coeFn_zero _ _ _
  filter_upwards [ha, Lp.coeFn_negPart_eq_max k] with x hx hx'
  have h0 : max (-k x) 0 = 0 := hx'.symm.trans hx
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq h0)

private lemma test_cap (k : Lp ℝ 2 μ) (h : nativeHeatFunctional μ K L)
    (hk : ∀ f : U →ᵇ ℝ, ⟪k, testMap μ f⟫_ℝ = L f) :
    ∀ᵐ x ∂μ, 0 ≤ k x ∧ k x ≤ K := by
  have hl := test_positive k fun f hf => (h.2 f hf).1.trans_eq (hk f).symm
  have hu : ∀ᵐ x ∂μ, 0 ≤ (K • testMap μ 1 - k : Lp ℝ 2 μ) x := by
    apply test_positive
    intro f hf
    have h1 : ⟪testMap μ 1, testMap μ f⟫_ℝ = ∫ x, f x ∂μ := by
      rw [test_inner]
      apply integral_congr_ae
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (1 : U →ᵇ ℝ)] with x hx
      change testMap μ 1 x = 1 at hx
      rw [hx, one_mul]
    rw [inner_sub_left, real_inner_smul_left, h1, hk]
    exact sub_nonneg.mpr (h.2 f hf).2
  filter_upwards [hl, hu, Lp.coeFn_sub (K • testMap μ 1) k, Lp.coeFn_smul K (testMap μ 1),
    BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (1 : U →ᵇ ℝ)] with x hx hv hs hm h1
  change testMap μ 1 x = 1 at h1
  rw [hs, Pi.sub_apply, hm, Pi.smul_apply, smul_eq_mul, h1, mul_one] at hv
  exact ⟨hx, sub_nonneg.mp hv⟩

/-- Extend using the physical test norm. Duality fixes a single class
before choosing any future sequence of tests. -/
theorem native_physical_row (μ : Measure U) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    nativePhysicalRowContract μ := by
  intro K hK L h
  let e := (testMap μ).toLinearMap
  have hd : DenseRange e := test_dense μ
  have hb : ∀ f, ‖L f‖ ≤ Real.sqrt K * ‖e f‖ := test_estimate hK h
  let A := L.extendOfNorm e
  let k := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm A
  have hk (f : U →ᵇ ℝ) : ⟪k, testMap μ f⟫_ℝ = L f :=
    InnerProductSpace.toDual_symm_apply.trans (LinearMap.extendOfNorm_eq hd ⟨_, hb⟩ f)
  have hn : ‖k‖ ≤ Real.sqrt K := by
    unfold k
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hd (Real.sqrt_nonneg _) hb
  refine ⟨k, ⟨test_cap k h hk, ?_, ?_, ?_⟩, ?_⟩
  · have h1 := (hk 1).trans h.1
    rw [test_inner] at h1
    simpa using h1
  · exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hK)
  · exact fun f => (test_inner k f).symm.trans (hk f)
  intro w hw
  apply ext_inner_right ℝ
  intro v
  refine (test_dense μ).induction_on v (isClosed_eq
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro f
  exact (test_inner w f).trans ((hw.2.2.2 f).trans (hk f).symm)

end DifferentialGeometry.PDE.RicciFlow
end
