/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CanonicalTerminalPairing
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Physical pairings of finite transposes along the full exhaustion -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open DifferentialGeometry.Geometry.Operator
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- A weighted compact test is bounded in the original ambient energy. -/
def weightedCarrierPairingContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (V : TopologicalSpace.Opens M) [SigmaCompactSpace V],
    let gV := g.restrictOpen V
    let μ := riemannianVolumeMeasure I M g
    let μV := riemannianVolumeMeasure I V gV
    ∀ (k : M → ℝ), Continuous k → (∀ x, 0 < k x) →
    ∀ U : compactlySupportedSmoothTangentSections (I := I) (M := V),
    let b := fun x : V => k x * gV.inner x (U.val x) (U.val x)
    Integrable b μV ∧ ∀ X : ∀ x : M, TangentSpace I x,
      let m := fun x => k x * g.inner x (X x) (X x)
      let f := fun x : V => k x * gV.inner x (X x) (U.val x)
      Integrable m μ → Integrable f μV →
        (∫ x, f x ∂μV) ^ 2 ≤ (∫ x, m x ∂μ) * (∫ x, b x ∂μV)

/-- Transpose the actual finite-domain reverse operators in physical metrics and
pass their matrix elements to the limit from strong convergence on the test carrier. -/
def carrierTransposeLimitContract (q g : SmoothRiemannianMetric I M) : Prop :=
  ∀ {C : ℝ} (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    {A : ℕ → Type*} [∀ n, NormedAddCommGroup (A n)] [∀ n, InnerProductSpace ℝ (A n)]
    [∀ n, CompleteSpace (A n)] (P : ∀ n, A n →L[ℝ] TensorL2 1 0 q),
    let L := vectorL2MetricEquiv q g hb
    let H := fun n => ((L.toContinuousLinearMap).comp (P n)).adjoint
    (∀ n (a : A n) (b : TensorL2 1 0 g), ⟪a, H n b⟫_ℝ = ⟪L (P n a), b⟫_ℝ) ∧
    ∀ (a : ∀ n, A n) (u : TensorL2 1 0 q) (Y : ∀ x : M, TangentSpace I x),
      Tendsto (fun n => P n (a n)) atTop (𝓝 u) → compactVectorRealization q u Y →
      ∀ U : compactlySupportedSmoothTangentSections (I := I) (M := M),
        Tendsto (fun n => ⟪a n, H n (compactVectorToL2 g U)⟫_ℝ) atTop
          (𝓝 (∫ x, g.inner x (Y x) (U.val x) ∂riemannianVolumeMeasure I M g))

open private row_restrict from RicciFlow.Geometry.Flow.RicciFlow.NativeOpenUnitQuotientAction

private lemma integral_pairing_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a b f : Ω → ℝ) (ha : Integrable a μ) (hb : Integrable b μ) (hf : Integrable f μ)
    (h : ∀ r x, 0 ≤ a x * (r * r) + f x * (2 * r) + b x) :
    (∫ x, f x ∂μ) ^ 2 ≤ (∫ x, a x ∂μ) * (∫ x, b x ∂μ) := by
  have hp (r : ℝ) : 0 ≤ (∫ x, a x ∂μ) * (r * r) + (2 * ∫ x, f x ∂μ) * r +
      ∫ x, b x ∂μ := by
    have hu : 0 ≤ ∫ x, a x * (r * r) + f x * (2 * r) + b x ∂μ :=
      integral_nonneg (h r)
    have hsum : Integrable (fun x => a x * (r * r) + f x * (2 * r)) μ :=
      (ha.mul_const (r * r)).add (hf.mul_const (2 * r))
    rw [integral_add hsum hb,
      integral_add (ha.mul_const (r * r)) (hf.mul_const (2 * r)), integral_mul_const,
      integral_mul_const] at hu
    linarith only [hu]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [T2Space M] in
private lemma pointwise_quadratic (g : SmoothRiemannianMetric I M) (x : M)
    (v u : TangentSpace I x) (k r : ℝ) (hk : 0 < k) :
    0 ≤ k * g.inner x v v * (r * r) + k * g.inner x v u * (2 * r) + k * g.inner x u u := by
  have h := mul_nonneg hk.le (metric_inner_self_nonneg g x (r • v + u))
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, g.symm x u v] at h
  linarith only [h]

/-- Bound the compact pairing by the global mass and the actual local test energy. -/
theorem weighted_carrier_pairing (g : SmoothRiemannianMetric I M) :
    weightedCarrierPairingContract g := by
  intro V inst gV μ μV k hk hp U b
  let : IsFiniteMeasureOnCompacts μV := riemannianVolumeMeasure_isFiniteMeasureOnCompacts gV
  have hb : Integrable b μV := by
    have hc : Continuous b := (hk.comp continuous_subtype_val).mul
      (contMDiff_g_inner_of_smooth_sections gV U.val U.val).continuous
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (compactlySupportedSmoothTangentSections_support U)
    intro x hx
    by_contra h
    have h0 : U.val x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport h
    exact hx (by simp only [b, h0, map_zero, mul_zero])
  refine ⟨hb, ?_⟩
  intro X m f hm hf
  have hm0 (x : M) : 0 ≤ m x := mul_nonneg (hp x).le (metric_inner_self_nonneg g x (X x))
  have hloc := row_restrict g m hm0 hm V
  have hb0 : 0 ≤ ∫ x, b x ∂μV := integral_nonneg fun x =>
    mul_nonneg (hp x).le (metric_inner_self_nonneg gV x (U.val x))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hloc.2 hb0)
  exact integral_pairing_bound _ b f hloc.1 hb hf
    (fun r x => pointwise_quadratic gV x (X x) (U.val x) (k x) r (hp x))

omit [I.Boundaryless] in
/-- The finite transposes converge on matrix elements with the prescribed local density. -/
theorem carrier_transpose_limit (q g : SmoothRiemannianMetric I M) :
    carrierTransposeLimitContract q g := by
  intro C hb A _ _ _ P L H
  have h n (a : A n) (b : TensorL2 1 0 g) : ⟪a, H n b⟫_ℝ = ⟪L (P n a), b⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right (L.toContinuousLinearMap.comp (P n)) a b
  refine ⟨h, ?_⟩
  intro a u Y ht hy U
  have hi := (moving_compact_pairing q g hb u Y hy U).2
  have hu : L (compactVectorToL2 q U) = compactVectorToL2 g U :=
    vectorL2MetricEquiv_tangent q g hb U
  change ⟪L u, L (compactVectorToL2 q U)⟫_ℝ = _ at hi
  rw [hu] at hi
  rw [← hi]
  refine ((L.continuous.continuousAt.tendsto.comp ht).inner
    (tendsto_const_nhds (x := compactVectorToL2 g U))).congr' ?_
  exact Eventually.of_forall fun n => (h n (a n) _).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
