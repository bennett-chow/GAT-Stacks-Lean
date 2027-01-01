/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfocus
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTensorLimit

/-! # Quantitative terminal distances on a compact complex manifold -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- A single linear rate for all pairs, in the original physical distances. -/
def nativeDiscPointLength {Y : Type*} (d : ℝ → Y → Y → ℝ) (dT : Y → Y → ℝ) (T : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝[<] T, ∀ x y, |d t x y - dT x y| ≤ B * (T - t)

/-- Use the chart estimates on the compact manifold itself. The terminal
metric need not have any Kähler certificate for this comparison. -/
def nativeDiscMarkingPointlengthContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (σ T : ℝ), σ < T →
    let g := S.family.metric
    let d := fun t x y => (riemannianEDistOf (g t) x y).toReal
    let dT := fun x y => (riemannianEDistOf h x y).toReal
    (∀ᶠ t in 𝓝[<] T, CanonicalKahlerPotential.IsKahler (g t)) →
    (∀ x : Y, let q := chartAt F x
      ∀ V : Set F, IsCompact V → V ⊆ q.target →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V,
          ‖pullbackMetricCoefficients h q.symm z -
            pullbackMetricCoefficients (g t) q.symm z‖ ≤ B * (T - t)) →
    nativeBumpGeometry S T univ ∧ nativeDiscPointLength d dT T ∧
    TendstoUniformly (fun t (p : Y × Y) => d t p.1 p.2) (fun p => dT p.1 p.2) (𝓝[<] T)

open private fixed_form_bound fixed_laplacian_bound from
  RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerBumps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "II" => 𝓘(ℝ, E)

private lemma length_bump [CompactSpace M] [T2Space M] {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (T : ℝ) (h : SmoothRiemannianMetric II M)
    (hg : ∀ᶠ t in 𝓝[<] T, CanonicalKahlerPotential.IsKahler (S.family.metric t))
    (hm : ∀ᶠ t in 𝓝[<] T, ∀ x ∈ (univ : Set M),
      metricTensorErrorNorm (I := II)
        (Tensor0SBundle.metricTensorField (S.family.metric t)) h x ≤ 1 / 2) :
    nativeBumpGeometry S T univ := by
  intro φ _ _
  obtain ⟨a, ha, ht⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hg.and hm)
  obtain ⟨b, hb⟩ := exists_between (show a < T from ha)
  let g := S.family.metric
  have hi (r) (hr : r ∈ Ioo a T) (x : M) :=
    inner_bounds_of_metricTensorErrorNorm_le (g r) h (ht hr).2 x (mem_univ x)
  obtain ⟨C, hC, hA⟩ := fixed_form_bound (g b) (ht hb).1
    (DifferentialForm.exteriorDerivative (canonicalDC φ)) isCompact_univ
  refine ⟨(Module.finrank ℝ E : ℝ) * (C * 3), a, by positivity, ha, fun r hr x => ?_⟩
  apply (abs_le.mp (fixed_laplacian_bound (g r) (ht hr).1 φ x (C * 3) ?_)).1
  intro v
  rw [mul_assoc]
  refine (hA x (mem_univ x) v).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  linarith only [(hi b hb x v).2, (hi r hr x v).1]

private lemma length_error [PreconnectedSpace M] (h g : SmoothRiemannianMetric II M)
    (a : ℝ) (ha : 0 ≤ a) (hb : a < 1)
    (he : ∀ x ∈ (univ : Set M),
      metricTensorErrorNorm (I := II) (Tensor0SBundle.metricTensorField g) h x ≤ a)
    (x y : M) :
    |(riemannianEDistOf g x y).toReal - (riemannianEDistOf h x y).toReal| ≤
      a * (riemannianEDistOf h x y).toReal := by
  have hl : 0 < 1 - a := sub_pos.mpr hb
  have hu : 0 < 1 + a := by positivity
  have hc (z : M) := inner_bounds_of_metricTensorErrorNorm_le g h he z (mem_univ z)
  have hd := ENNReal.toReal_mono (riemannianEDistOf_ne_top g x y)
    (le_edistOf_of_quad h g hl (fun z v => (hc z v).1) x y)
  have hf := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top h x y))
    (edistOf_le_of_quad h g hu (fun z v => (hc z v).2) x y)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hd hf
  have hl' : 1 - a ≤ Real.sqrt (1 - a) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hu' : Real.sqrt (1 + a) ≤ 1 + a := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hn := ENNReal.toReal_nonneg (a := riemannianEDistOf h x y)
  exact abs_le.mpr ⟨by linarith only [(mul_le_mul_of_nonneg_right hl' hn).trans hd],
    by linarith only [hf.trans (mul_le_mul_of_nonneg_right hu' hn)]⟩

/-- In the terminal metric the intrinsic distance error is bounded by
the relative tensor error times the diameter. Use one proper Kähler clock
for the fixed form comparison, independently of the diameter bound. -/
theorem native_disc_marking_pointlength : nativeDiscMarkingPointlengthContract := by
  intro F _ _ _ Y _ _ _ _ _ _ D S h σ T hσ g d dT hg hc
  obtain ⟨⟨B, hb, hB⟩, hm⟩ := native_disc_tensor_limit g h σ T hσ hc univ isCompact_univ
  refine ⟨length_bump S T h hg (hm _ (by norm_num)), ?_⟩
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  let L := Metric.diam (univ : Set Y)
  have hl : 0 ≤ L := Metric.diam_nonneg
  have ht (C : ℝ) : Tendsto (fun t => C * (T - t)) (𝓝[<] T) (𝓝 0) := by
    simpa using ((show ContinuousAt (fun t => C * (T - t)) T by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio T)))
  have rate : ∀ᶠ t in 𝓝[<] T, ∀ x y, |d t x y - dT x y| ≤ (L * B) * (T - t) := by
    filter_upwards [Ioo_mem_nhdsLT hσ, (ht B).eventually (gt_mem_nhds zero_lt_one)]
      with t ht' hsmall
    intro x y
    have hp := mul_nonneg hb (sub_nonneg.mpr ht'.2.le)
    have hd : dT x y ≤ L :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
    refine (length_error h (g t) _ hp hsmall (hB t ⟨ht'.1.le, ht'.2⟩) x y).trans ?_
    rw [mul_assoc L, mul_comm L]
    exact mul_le_mul_of_nonneg_left hd hp
  refine ⟨⟨L * B, mul_nonneg hl hb, rate⟩, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε he
  filter_upwards [rate, (ht (L * B)).eventually (gt_mem_nhds he)] with t hs ht'
  rintro ⟨x, y⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact (hs x y).trans_lt ht'

end DifferentialGeometry.PDE.RicciFlow
end
