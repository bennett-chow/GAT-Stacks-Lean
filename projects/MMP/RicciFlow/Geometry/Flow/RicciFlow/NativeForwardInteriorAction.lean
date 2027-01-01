/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardWeightedAction

/-! # Unweighted interior Laplacian action -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis
open scoped ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Physical space and time integrability of the Laplacian square on
proper intervals, with both actual gradient endpoints. -/
def nativeForwardInteriorEstimate {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (_hT : 0 < T)
    (f : ℝ → M → ℝ) : Prop :=
  let g := fun t => S.family.metric (c - T + t)
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let G := fun t => ∫ x, normGradSqFun (g t) (f t) x ∂μ t
  let W := fun t => ∫ x, (2 * ricciTensor (g t) x (gradFun (g t) (f t) x)
    (gradFun (g t) (f t) x) - metricScalarAt (g t) x * normGradSqFun (g t) (f t) x) ∂μ t
  let Z := fun t x => (laplacian (LeviCivita (g t)) (g t) (f t) x) ^ 2
  IntegrableOn W (Icc 0 T) ∧
    ∃ A ⊆ Ioo (0 : ℝ) T, (∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ A) ∧
    ∀ a ∈ A, ∀ b ∈ A, a < b →
      (∀ᵐ t ∂volume.restrict (Icc a b), Integrable (Z t) (μ t)) ∧
      IntegrableOn (fun t => ∫ x, Z t x ∂μ t) (Icc a b) ∧
      G b + (∫ t in a..b, (2 * (∫ x, Z t x ∂μ t) - W t)) ≤ G a

/-- The weight and its derivative cancel using the estimate for all
earlier endpoints in the common full-measure set. -/
def nativeForwardInteriorActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (c T : ℝ) (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT) (V u f),
    nativeForwardPhysicalBalance S hT F V u f →
    nativeForwardWeightedEstimate S hT F f → nativeForwardInteriorEstimate S hT (c := c) f

private lemma remove_weight {a b K : ℝ} (hab : a < b) (hk : 0 ≤ K)
    (G X : ℝ → ℝ) (hg : IntegrableOn G (Icc a b)) (hx : IntegrableOn X (Icc a b)) :
    let w := fun t => Real.exp (-K * t)
    let Y := fun t => w t * (X t + K * G t)
    w b * G b + (∫ t in a..b, Y t) ≤ w a * G a →
    (∀ᵐ r ∂volume.restrict (Ioo a b),
      w b * G b + (∫ t in r..b, Y t) ≤ w r * G r) →
    G b + (∫ t in a..b, X t) ≤ G a := by
  intro w Y h₀ h
  let v := fun t => Real.exp (K * t)
  let L := fun t => w b * G b - ∫ r in b..t, Y r
  let P := fun t => v t * L t
  have hw : Continuous w := by unfold w; fun_prop
  have hv : ContDiff ℝ 1 v := by unfold v; fun_prop
  have h₁ (t) : v t * w t = 1 := by
    rw [show v t = Real.exp (K * t) from rfl, show w t = Real.exp (-K * t) from rfl,
      ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hy : IntervalIntegrable Y volume a b := by
    rw [intervalIntegrable_iff', uIcc_of_le hab.le]
    exact IntegrableOn.continuousOn_mul hw.continuousOn (hx.add (hg.const_mul K)) isCompact_Icc
  have hx' : IntervalIntegrable X volume a b := by
    rwa [intervalIntegrable_iff', uIcc_of_le hab.le]
  have hb : b ∈ uIcc a b := by simp
  have hl : AbsolutelyContinuousOnInterval L a b :=
    (LipschitzWith.const (w b * G b)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (hy.absolutelyContinuousOnInterval_intervalIntegral hb)
  have hp : AbsolutelyContinuousOnInterval P a b :=
    hv.contDiffOn.absolutelyContinuousOnInterval.fun_mul hl
  have hbound (r) (hr : w b * G b + (∫ t in r..b, Y t) ≤ w r * G r) : P r ≤ G r := by
    have hr' : L r ≤ w r * G r := by
      unfold L
      rw [intervalIntegral.integral_symm, sub_neg_eq_add]
      exact hr
    exact (mul_le_mul_of_nonneg_left hr' (show 0 ≤ v r from (Real.exp_pos _).le)).trans_eq
      (by rw [← mul_assoc, h₁, one_mul])
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), deriv P t ≤ -X t := by
    rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    rw [ae_restrict_iff' measurableSet_Ioo] at h
    filter_upwards [hy.ae_hasDerivAt_integral, h] with t ht hle hmem
    have hi := ht (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hmem) b hb
    have hl' : HasDerivAt L (-Y t) t := hi.const_sub _
    have hv' : HasDerivAt v (v t * K) t := by
      simpa only [v, mul_one] using ((hasDerivAt_id' t).const_mul K).exp
    change deriv (v * L) t ≤ -X t
    rw [(hv'.mul hl').deriv]
    have hu := mul_le_mul_of_nonneg_left (hbound t (hle hmem)) hk
    dsimp only [Y, P] at hu ⊢
    rw [mul_neg, ← mul_assoc (v t) (w t), h₁, one_mul]
    linarith only [hu]
  have he := intervalIntegral.integral_mono_ae_restrict hab.le hp.intervalIntegrable_deriv
    hx'.neg hd
  have hend : P b = G b := by simp only [P, L, intervalIntegral.integral_same, sub_zero,
    ← mul_assoc, h₁, one_mul]
  simp only [Pi.neg_apply] at he
  rw [hp.integral_deriv_eq_sub, hend, intervalIntegral.integral_neg] at he
  linarith only [he, hbound a h₀]

private lemma express_bound {a b K : ℝ} (hab : a < b) (G Z W : ℝ → ℝ)
    (hg : IntegrableOn G (Icc a b)) (hz : IntegrableOn Z (Icc a b))
    (hw : IntegrableOn W (Icc a b)) :
    let w := fun t => Real.exp (-K * t)
    (∫ t in a..b, w t * Z t) ≤
      (w a * G a - w b * G b + ∫ t in a..b, w t * (W t - K * G t)) / 2 →
    w b * G b + (∫ t in a..b, w t * (2 * Z t - W t + K * G t)) ≤ w a * G a := by
  intro w hi
  have hc : Continuous w := by unfold w; fun_prop
  have h₁ : IntervalIntegrable (fun t => w t * Z t) volume a b := by
    rw [intervalIntegrable_iff', uIcc_of_le hab.le]
    exact IntegrableOn.continuousOn_mul hc.continuousOn hz isCompact_Icc
  have h₂ : IntervalIntegrable (fun t => w t * (W t - K * G t)) volume a b := by
    rw [intervalIntegrable_iff', uIcc_of_le hab.le]
    exact IntegrableOn.continuousOn_mul hc.continuousOn (hw.sub (hg.const_mul K)) isCompact_Icc
  have he : (fun t => w t * (2 * Z t - W t + K * G t)) =
      fun t => 2 * (w t * Z t) - w t * (W t - K * G t) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_sub (h₁.const_mul 2) h₂,
    intervalIntegral.integral_const_mul]
  linarith only [hi]

/-- All admissible earlier times give the physical gradient inequality
without a slab-dependent multiplier. The same good set still works. -/
theorem native_forward_interior_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardInteriorActionContract S := by
  intro c T hT F V u f hp hw
  unfold nativeForwardInteriorEstimate
  intro g μ G W Z
  obtain ⟨hi, U, hU, hu, hpair⟩ := hw
  refine ⟨hi, U, hU, hu, ?_⟩
  let K := F.curvatureConstant
  let w := fun t => Real.exp (-K * t)
  let z := fun t => ∫ x, Z t x ∂μ t
  have hg : IntegrableOn G (Icc 0 T) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact hp.2.2.2.1
  have hs (x y : ℝ) (hx : x ∈ U) (hy : y ∈ U) : Icc x y ⊆ Icc 0 T :=
    Icc_subset_Icc (hU hx).1.le (hU hy).2.le
  have hl (x y : ℝ) (hx : x ∈ U) (hy : y ∈ U) (hxy : x < y) :
      w y * G y + (∫ t in x..y, w t * (2 * z t - W t + K * G t)) ≤ w x * G x := by
    obtain ⟨_, hz, he⟩ := hpair x hx y hy hxy
    exact express_bound (K := K) hxy G z W (hg.mono_set (hs x y hx hy)) hz
      (hi.mono_set (hs x y hx hy)) he
  intro a ha b hb hab
  obtain ⟨hz, ht, _⟩ := hpair a ha b hb hab
  refine ⟨hz, ht, ?_⟩
  have hsub := hs a b ha hb
  refine remove_weight hab (zero_le_one.trans F.curvatureConstant_ge_one) G
    (fun t => 2 * z t - W t) (hg.mono_set hsub)
    ((ht.const_mul 2).sub (hi.mono_set hsub)) (hl a b ha hb hab) ?_
  have ho : Ioo a b ⊆ Ioo (0 : ℝ) T :=
    Ioo_subset_Ioo (hU ha).1.le (hU hb).2.le
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset ho hu] with r hr hrU
  exact hl r b hrU hb hr.2

end DifferentialGeometry.PDE.RicciFlow
end
