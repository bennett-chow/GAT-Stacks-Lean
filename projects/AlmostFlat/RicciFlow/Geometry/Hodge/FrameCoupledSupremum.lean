/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoupledPowerEnergy
import RicciFlow.Analysis.Moser.ScalarPowerGain
/-!
# Pointwise control of the actual coupled two-form and scalar system

The actual weighted energy, scalar power estimates and Moser iteration give
a uniform bound on the original normalized form norm from the actual source
`d R, delta R + d s`, its actual L2 norm, and the scalar metric Sobolev constant.
The source summands delta R and d s are never bounded separately.

The regularized estimate has its first moment expanded into the exact
Riemannian volume and L2 pairings. Passing through positive regularizations
removes epsilon and includes zero source. The common measure scaling is any
positive real number; normalized volume is an intended specialization.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Integral.DivergenceTheorem Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι σ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype σ]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hD : ∀ i x, D (X i) x = 0)
include hframe horth hD in
/-- The actual coupled first-order system has a regularized pointwise L2 bound. -/
theorem sqrt_coupled_norm_sq_add_le
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) (b : ℝ) (hb : 0 < b)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ 1)
    (hF : ∀ x, (∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (R a) x) + (normalizedMetric g 1).inner x
        ((codifferential g (R a) + exteriorDerivative (s a)) x)
        ((codifferential g (R a) + exteriorDerivative (s a)) x))) ≤ ε)
    {S κ : ℝ} (hS : 0 ≤ S) (hκ : 1 < κ)
    (hsob : ∀ f : C^∞⟮I, M; ℝ⟯,
      (∫ x, ‖f x‖ ^ (2 * κ) ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) ^ κ⁻¹ ≤
      S * ((∫ x, ‖f x‖ ^ 2 ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) +
        ∫ x, normGradSqFun g f x ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g)) :
    let n := (Fintype.card ι : ℝ)
    let A := (8 / 3 : ℝ) * (1926 * n ^ 6 + 315 * n ^ 5 + 80 * n + 41)
    let C := max 1 (S * (1 + A))
    ∀ x, Real.sqrt (ε + ∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
      (normalizedMetric g 0).inner x (s a x) (s a x))) ≤
      Real.exp (Real.log C / (2 * (1 - κ⁻¹)) + 2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2)) *
        Real.sqrt (b * (ε * (riemannianVolumeMeasure I M g Set.univ).toReal +
          ∑ a, (l2Pairing g 2 (R a) (R a) + l2Pairing g 0 (s a) (s a)))) := by
  intro n A C
  let ν := riemannianVolumeMeasure I M g
  let μ := (ENNReal.ofReal b) • ν
  let r := regularizedCoupledFormPower X R s ε hε 1
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : μ.IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν (ENNReal.ofReal_ne_zero_iff.mpr hb)
  let : IsFiniteMeasure μ := ν.smul_finite ENNReal.ofReal_ne_top
  have hrval (x : M) : r x = ε + ∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
      (normalizedMetric g 0).inner x (s a x) (s a x)) := by
    rw [regularizedCoupledFormPower_apply g X hframe horth, Real.rpow_one]
  have hr (x : M) : 0 < r x := by
    rw [hrval]
    exact add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun a _ => add_nonneg
      (normalizedMetric_inner_self_nonneg g 2 x _) (normalizedMetric_inner_self_nonneg g 0 x _))
  have hgrad (m : ℝ) (hm : 1 ≤ m) :
      (∫ x, normGradSqFun g (fun y => r y ^ (m / 2)) x ∂μ) ≤
        A * m ^ 4 * (∫ x, r x ^ m ∂μ) :=
    integral_coupled_power_gradient_le g D X hframe horth hD R s ε hε b hb.le hT hF hm
  have h := Analysis.Moser.sqrt_le_of_power_gradient_bound g r hr (μ := μ) hS hκ hsob hgrad
  have he : (∫ x, r x ∂μ) = b * (ε * (ν Set.univ).toReal +
      ∑ a, (l2Pairing g 2 (R a) (R a) + l2Pairing g 0 (s a) (s a))) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hb.le, smul_eq_mul]
    congr 1
    simp_rw [hrval]
    have hi (a : σ) := (integrable_normalizedMetric_inner g (R a) (R a)).add
      (integrable_normalizedMetric_inner g (s a) (s a))
    have hadd := integral_add (integrable_const ε) (integrable_finsetSum Finset.univ
      fun a _ => hi a)
    have hsum := integral_finsetSum Finset.univ (fun a _ => hi a)
    simp only [Pi.add_apply] at hadd hsum
    rw [hadd, integral_const, hsum]
    simp only [smul_eq_mul]
    congr 1
    · change (ν Set.univ).toReal * ε = _
      ring
    · apply Finset.sum_congr rfl
      intro a _
      exact integral_add (integrable_normalizedMetric_inner g _ _)
        (integrable_normalizedMetric_inner g _ _)
  rw [he] at h
  intro x
  rw [← hrval]
  exact h x

include hframe horth hD in
/-- The actual coupled norm has a pointwise bound including the zero-source case. -/
theorem sqrt_coupled_norm_sq_le_of_source_bound
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (hb : 0 < b)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ 1)
    (hF : ∀ x, (∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (R a) x) + (normalizedMetric g 1).inner x
        ((codifferential g (R a) + exteriorDerivative (s a)) x)
        ((codifferential g (R a) + exteriorDerivative (s a)) x))) ≤ a)
    {S κ : ℝ} (hS : 0 ≤ S) (hκ : 1 < κ)
    (hsob : ∀ f : C^∞⟮I, M; ℝ⟯,
      (∫ x, ‖f x‖ ^ (2 * κ) ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) ^ κ⁻¹ ≤
      S * ((∫ x, ‖f x‖ ^ 2 ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) +
        ∫ x, normGradSqFun g f x ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g)) :
    let n := (Fintype.card ι : ℝ)
    let A := (8 / 3 : ℝ) * (1926 * n ^ 6 + 315 * n ^ 5 + 80 * n + 41)
    let C := max 1 (S * (1 + A))
    ∀ x, Real.sqrt (∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
      (normalizedMetric g 0).inner x (s a x) (s a x))) ≤
      Real.exp (Real.log C / (2 * (1 - κ⁻¹)) + 2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2)) *
        Real.sqrt (b * (a * (riemannianVolumeMeasure I M g Set.univ).toReal +
          ∑ a, (l2Pairing g 2 (R a) (R a) + l2Pairing g 0 (s a) (s a)))) := by
  intro n A C x
  let V := (riemannianVolumeMeasure I M g Set.univ).toReal
  let E₀ := ∑ a, (l2Pairing g 2 (R a) (R a) + l2Pairing g 0 (s a) (s a))
  let K := Real.exp (Real.log C / (2 * (1 - κ⁻¹)) +
    2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2))
  have hc : Continuous (fun δ : ℝ => K * Real.sqrt (b * ((a + δ) * V + E₀))) := by
    fun_prop
  have hlim : Filter.Tendsto (fun δ : ℝ => K * Real.sqrt (b * ((a + δ) * V + E₀)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (K * Real.sqrt (b * (a * V + E₀)))) := by
    simpa only [add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hε : 0 < a + δ := add_pos_of_nonneg_of_pos ha hδ
  have h := sqrt_coupled_norm_sq_add_le g D X hframe horth hD R s (a + δ) hε b hb hT
    (fun y => (hF y).trans (le_add_of_nonneg_right hδ.le)) hS hκ hsob x
  apply (Real.sqrt_le_sqrt (show (∑ j, ((normalizedMetric g 2).inner x (R j x) (R j x) +
      (normalizedMetric g 0).inner x (s j x) (s j x))) ≤
      a + δ + ∑ j, ((normalizedMetric g 2).inner x (R j x) (R j x) +
        (normalizedMetric g 0).inner x (s j x) (s j x)) from
          le_add_of_nonneg_left hε.le)).trans h
end DifferentialGeometry.Geometry.Hodge.Frame
