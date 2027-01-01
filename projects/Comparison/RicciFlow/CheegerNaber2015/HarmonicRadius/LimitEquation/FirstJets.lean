/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.LimitEquation.Inverse

/-! # Simultaneous local convergence of covariant and contravariant first jets -/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

theorem compactConvergenceOn_iff_tendsto_prod {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [UniformSpace Y] {U : Set X} (hU : IsOpen U)
    {f : ℕ → X → Y} {g : X → Y} (hg : ContinuousOn g U) :
    (∀ K : Set X, IsCompact K → K ⊆ U → TendstoUniformlyOn f g atTop K) ↔
      ∀ x ∈ U, Tendsto (fun p : ℕ × X => f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
  refine Iff.trans (b := ∀ K, K ⊆ U → IsCompact K → TendstoUniformlyOn f g atTop K)
    ⟨fun H K hKU hK => H K hK hKU, fun H K hK hKU => H K hKU hK⟩ ?_
  rw [← tendstoLocallyUniformlyOn_iff_forall_isCompact hU,
    hU.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun x hx => ?_
  have hcx : Tendsto (fun p : ℕ × X => g p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) :=
    (hg.continuousAt (hU.mem_nhds hx)).tendsto.comp tendsto_snd
  exact ⟨hcx.congr_uniformity, fun h => (Uniform.tendsto_nhds_left.1 hcx).uniformity_trans
    (Uniform.tendsto_nhds_right.1 h)⟩

variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
    {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)}
    {σ : ℕ → ℕ} {G : C(coordinateBall n r, MetricCoefficients n)}

local notation "E" => Coordinates n
local notation "I" => ModelIndex n

theorem IsChart.partial_inverse {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coordinates n) Y]
    [IsManifold (𝓡 n) ∞ Y] [T2Space Y] {q : SmoothRiemannianMetric (𝓡 n) Y} {z : Y}
    {ψ : OpenPartialHomeomorph (Coordinates n) Y} (H : IsChart q z r ψ) {x : E}
    (hx : x ∈ ball 0 r) (k i j : I) :
    partialDeriv k (parameterScalar (H.inverseEntry i j)) x =
      -(∑ a, ∑ b, parameterScalar (H.inverseEntry i a) x *
        partialDeriv k (parameterScalar (H.metricEntry a b)) x *
          parameterScalar (H.inverseEntry b j) x) := by
  apply partialDeriv_inverse_entries isOpen_ball
    (fun a b => (contDiffOn_parameterScalar
      (H.contMDiff_metricEntry a b)).differentiableOn (by simp))
    (fun a b => (contDiffOn_parameterScalar
      (H.contMDiff_inverseEntry a b)).differentiableOn (by simp))
    _ hx
  intro y hy
  simp only [parameterScalar, dite_eq_left hy]
  exact H.entries_inverse ⟨y, hy⟩

theorem IsHolderChartLimit.partial_inverse (H : IsHolderChartLimit h σ G) {x : E}
    (hx : x ∈ ball 0 r) (k i j : I) :
    partialDeriv k (limitInverseEntry G i j) x =
      -(∑ a, ∑ b, limitInverseEntry G i a x * partialDeriv k (limitEntry G a b) x *
        limitInverseEntry G b j x) := by
  apply partialDeriv_inverse_entries isOpen_ball
    (fun a b => (H.contDiff a b).differentiableOn (by norm_num))
    (fun a b => (H.contDiff_inverse a b).differentiableOn (by norm_num)) _ hx
  exact fun _ hy => ⟨H.matrix_mul_inv hy, mul_eq_one_comm.mp (H.matrix_mul_inv hy)⟩

theorem IsHolderChartLimit.joint_inverse (H : IsHolderChartLimit h σ G) {x : E}
    (hx : x ∈ ball 0 r) (i j : I) :
    Tendsto (fun p : ℕ × E => parameterScalar ((h (σ p.1)).chart.inverseEntry i j) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (limitInverseEntry G i j x)) :=
  (compactConvergenceOn_iff_tendsto_prod isOpen_ball (H.contDiff_inverse i j).continuousOn).mp
    (fun _ hK hKU => H.inverse_convergence hK hKU i j) x hx

theorem IsHolderChartLimit.joint_partial (H : IsHolderChartLimit h σ G) {x : E}
    (hx : x ∈ ball 0 r) (k i j : I) :
    Tendsto (fun p : ℕ × E => partialDeriv k
      (parameterScalar ((h (σ p.1)).chart.metricEntry i j)) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (partialDeriv k (limitEntry G i j) x)) := by
  apply ((ContinuousLinearMap.apply ℝ ℝ (modelBasis n k)).continuous.continuousAt.tendsto).comp
  apply (compactConvergenceOn_iff_tendsto_prod isOpen_ball ?_).mp
    (fun K hK hKU => H.fderiv_uniform K hK hKU i j) x hx
  exact ((H.contDiff i j).fderiv_of_isOpen (m := 0) isOpen_ball (by simp)).continuousOn

theorem IsHolderChartLimit.joint_partial_inverse (H : IsHolderChartLimit h σ G) {x : E}
    (hx : x ∈ ball 0 r) (k i j : I) :
    Tendsto (fun p : ℕ × E => partialDeriv k
      (parameterScalar ((h (σ p.1)).chart.inverseEntry i j)) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (partialDeriv k (limitInverseEntry G i j) x)) := by
  rw [H.partial_inverse hx]
  apply (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    ((H.joint_inverse hx i a).mul (H.joint_partial hx k a b)).mul
      (H.joint_inverse hx b j)).neg.congr'
  filter_upwards [tendsto_snd.eventually (isOpen_ball.mem_nhds hx)] with p hp
  exact ((h (σ p.1)).chart.partial_inverse hp k i j).symm

theorem IsHolderChartLimit.joint_connection (H : IsHolderChartLimit h σ G) {x : E}
    (hx : x ∈ ball 0 r) (i j k : I) :
    Tendsto (fun p : ℕ × E => (h (σ p.1)).chart.parameterConnection i j k p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (limitConnection G i j k x)) :=
  tendsto_const_nhds.mul (tendsto_finsetSum _ fun l _ => (H.joint_inverse hx k l).mul
    (((H.joint_partial hx i l j).add (H.joint_partial hx j l i)).sub (H.joint_partial hx l i j)))

end DifferentialGeometry.HarmonicRadius
