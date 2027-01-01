/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.ChangeOfFrame
import RicciFlow.CheegerNaber2015.HarmonicRadius.LimitEquation.HarmonicSystem

/-! # The closed system for the covariant and contravariant metric jets -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped Topology ContDiff NNReal Manifold
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

variable {n : ℕ}
local notation "E" => Coordinates n
local notation "I" => ModelIndex n

theorem hasHolderJet_inverse_of_first_order_identity {U : Set E} (hU : IsOpen U)
    {α : ℝ≥0} (hα : 0 < α) {k : ℕ} {Q A : MatrixField n}
    (hQ : ∀ i j, HasHolderJet α U (k + 1) (Q i j)) (hA : ∀ i j, HasHolderJet α U k (A i j))
    (hd : ∀ i j, DifferentiableOn ℝ (A i j) U)
    (hId : ∀ x ∈ U, ∀ v i j : I, partialDeriv v (A i j) x =
      -(∑ l, ∑ p, A i l x * partialDeriv v (Q l p) x * A p j x)) (i j : I) :
    HasHolderJet α U (k + 1) (A i j) := by
  apply hasHolderJet_succ_of_frame_partials hU hα (modelBasis n) (hA i j) (hd i j)
  intro v
  have H := (hasHolderJet_sum hU fun l => hasHolderJet_sum hU fun p =>
    (((hA i l).mul hU hα ((hQ l p).direction (modelBasis n v))).mul hU hα (hA p j))).neg hU
  exact H.congr hU fun x hx => (hId x hx v i j).symm

theorem hasHolderJet_inverseBochnerSource {U : Set E} (hU : IsOpen U) {α : ℝ≥0}
    (hα : 0 < α) {k : ℕ} {Q A : MatrixField n} (hQ : ∀ i j, HasHolderJet α U (k + 1) (Q i j))
    (hA : ∀ i j, HasHolderJet α U (k + 1) (A i j)) (i j : I) :
    HasHolderJet α U k (inverseBochnerSource A (parameterChristoffel Q A) i j) := by
  have hD l p d : HasHolderJet α U k (partialDeriv d (Q l p)) := (hQ l p).direction (modelBasis n d)
  have hΓ (i j k' : I) : HasHolderJet α U k (parameterChristoffel Q A i j k') :=
    (hasHolderJet_const hU (1 / 2)).mul hU hα (hasHolderJet_sum hU fun l =>
      (hA k' l).prev.mul hU hα (((hD l j i).add hU (hD l i j)).sub hU (hD i j l)))
  have hE a b d : HasHolderJet α U k (partialDeriv d (A a b)) := (hA a b).direction (modelBasis n d)
  apply HasHolderJet.add hU
  · exact hasHolderJet_sum hU fun a => hasHolderJet_sum hU fun b =>
      (hE a b a).mul hU hα (hE i j b)
  · apply (hasHolderJet_const hU 2).mul hU hα
    exact hasHolderJet_sum hU fun a => hasHolderJet_sum hU fun b =>
      hasHolderJet_sum hU fun c => hasHolderJet_sum hU fun d =>
        ((((hA a c).prev.mul hU hα (hA b d).prev).mul hU hα (hΓ a b i)).mul hU hα (hΓ c d j))

variable {r m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
    {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)}
    {σ : ℕ → ℕ} {G : C(coordinateBall n r, MetricCoefficients n)}

theorem IsHolderChartLimit.partial_covariant (H : IsHolderChartLimit h σ G) {x : E}
    (hx : x ∈ ball 0 r) (v i j : I) :
    partialDeriv v (limitEntry G i j) x = -(∑ l, ∑ p, limitEntry G i l x *
      partialDeriv v (limitInverseEntry G l p) x * limitEntry G p j x) := by
  apply partialDeriv_inverse_entries isOpen_ball
    (fun a b => (H.contDiff_inverse a b).differentiableOn one_ne_zero)
    (fun a b => (H.contDiff a b).differentiableOn one_ne_zero) _ hx
  exact fun y hy => ⟨mul_eq_one_comm.mp (H.matrix_mul_inv hy), H.matrix_mul_inv hy⟩

theorem IsHolderChartLimit.posDef_inverse (H : IsHolderChartLimit h σ G) {x : E}
    (hx : x ∈ ball 0 r) : Matrix.PosDef (fun i j => limitInverseEntry G i j x) := by
  let z : coordinateBall n r := ⟨x, hx⟩
  let a s i j := (h (σ s)).chart.inverseEntry i j z
  have hb s i j : |a s i j| ≤ coordinateInverseBound n m := by
    simpa only [a, IsChart.inverseEntry, (h (σ s)).chart.inner_grad_linearCoordinate,
      coordinateInverseBound] using
      (h (σ s)).chart.chartInvGram_bound (h (σ s)).ellipticity z i j
  have hsym s i j : a s i j = a s j i := (h (σ s)).chart.coordinateMetric.symm ..
  have he s := (h (σ s)).chart.inverseEntry_coercive (h (σ s)).ellipticity z
  obtain ⟨τ, P, hτ, hP, hconv⟩ := exists_positiveDefinite_matrix_subsequence a
    (by unfold coordinateMetricBound; positivity) hb hsym he
  have ht : Tendsto (fun s : ℕ => (τ s, x)) atTop (atTop ×ˢ 𝓝 x) :=
    tendsto_prod_iff'.mpr ⟨hτ.tendsto_atTop, tendsto_const_nhds⟩
  have hid : P = Matrix.of (fun i j => limitInverseEntry G i j x) := by
    ext i j
    apply tendsto_nhds_unique (hconv i j)
    have hh := (H.joint_inverse hx i j).comp ht
    exact hh.congr' (Eventually.of_forall fun s => parameterScalar_apply _ z)
  change (Matrix.of fun i j => limitInverseEntry G i j x).PosDef
  rwa [← hid]

theorem IsHolderChartLimit.first_covariant_jet (H : IsHolderChartLimit h σ G) {α : ℝ≥0}
    (hα : 0 < α) (ha : α < 1) (i j : I) : HasHolderJet α (ball 0 r) 1 (limitEntry G i j) := by
  apply hasHolderJet_one_of_contDiffOn isOpen_ball ha.le (H.contDiff i j)
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  obtain ⟨C, hC⟩ := H.holder _ (isCompact_closedBall x R) hRU α hα ha i j
  exact ⟨closedBall x R, closedBall_mem_nhds x hR, C, hC⟩

end DifferentialGeometry.HarmonicRadius
