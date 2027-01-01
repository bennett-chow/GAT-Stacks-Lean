/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.LocallyCompactKernel
import RicciFlow.Analysis.Integration.LocalDistanceAverage
import RicciFlow.Analysis.Integration.CenteredMomentBounds
import RicciFlow.Geometry.Operator.NormalizedAverageBounds

/-! # Smooth normalized distance averages from controlled geometric kernels -/
set_option autoImplicit false
noncomputable section
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
open scoped Topology ContDiff Manifold
namespace RicciFlow.Analysis.Integration
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The actual normalized distance integral is smooth, approximates distance,
and has uniform first and second intrinsic derivative bounds. Both integral
identities are derived from the local support of the same kernel. -/
theorem normalized_distance_kernel_bounds
    (g : SmoothRiemannianMetric I M) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (k L : M × M → ℝ) (hk : ContMDiff (I.prod I) 𝓘(ℝ) ∞ k)
    {r R m C D₁ D₂ : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hm : 0 < m)
    (hC : 0 ≤ C) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hmass : ∀ x, Integrable (fun y => k (x, y)) μ ∧
      m ≤ ∫ y, k (x, y) ∂μ)
    (hmajor : ∀ x, Integrable (fun y => L (x, y)) μ ∧ (∫ y, L (x, y) ∂μ) ≤ C)
    (hnonneg : ∀ x y, 0 ≤ k (x, y))
    (hsupp : ∀ x y, k (x, y) ≠ 0 → dist x y ≤ r)
    (hsuppL : ∀ x y, L (x, y) ≠ 0 → dist x y ≤ R)
    (hderiv : ∀ (x y : M) (v : TangentSpace I x),
      |mvfderiv I (fun z => k (z, y)) x v| ≤ D₁ * L (x, y) * Real.sqrt (g.inner x v v) ∧
      |hessFun g (fun z => k (z, y)) x v v| ≤ D₂ * L (x, y) * g.inner x v v)
    (p : M) :
    let A := fun x => ∫ y, dist p y * k (x, y) ∂μ
    let N := fun x => ∫ y, k (x, y) ∂μ
    let F := fun x => A x / N x
    ContMDiff I 𝓘(ℝ) ∞ F ∧ ∀ x,
      |F x - dist p x| ≤ r ∧ ∀ v : TangentSpace I x,
      |mvfderiv I F x v| ≤ (((R + r) * D₁ * C) / m) * Real.sqrt (g.inner x v v) ∧
      |hessFun g F x v v| ≤
        (((R + r) * D₂ * C + 2 * (D₁ * C) * (((R + r) * D₁ * C) / m)) / m) *
          g.inner x v v := by
  let A := fun x => ∫ y, dist p y * k (x, y) ∂μ
  let N := fun x => ∫ y, k (x, y) ∂μ
  let F := fun x => A x / N x
  choose U hU hx K hK hs using
    fun x => exists_locally_common_compact_support_of_distance_bound k hsupp x
  have hloc (φ : M → ℝ) (hφ : Continuous φ) (x : M) :=
    smooth_integral_of_locally_common_compact_support g μ k hk φ hφ
      (hU x) (hx x) (hK x) (hs x)
  have hA : ContMDiff I 𝓘(ℝ) ∞ A := fun x =>
    (hloc (fun y => dist p y) (continuous_const.dist continuous_id) x).2.1
  have hN : ContMDiff I 𝓘(ℝ) ∞ N := by
    intro x
    simpa only [one_mul] using (hloc (fun _ => 1) continuous_const x).2.1
  have hpos (x : M) : 0 < N x := hm.trans_le (hmass x).2
  have hF : ContMDiff I 𝓘(ℝ) ∞ F := hA.div₀ hN (fun x => (hpos x).ne')
  have hclose (x : M) : |F x - dist p x| ≤ r := by
    have h := (normalized_local_distance_average_close μ p x (hnonneg x)
      (hmass x).1 (hpos x) (hsupp x)).2
    simpa only [F, A, N, mul_comm] using h
  refine ⟨hF, fun x => ⟨hclose x, fun v => ?_⟩⟩
  have ha := (hloc (fun y => dist p y) (continuous_const.dist continuous_id) x).2.2 v v
  have hn := (hloc (fun _ => 1) continuous_const x).2.2 v v
  simp only [one_mul] at hn
  have hosc (y : M) (hy : L (x, y) ≠ 0) : |dist p y - F x| ≤ R + r :=
    distance_weight_centered_bound p x y (hclose x) (hsuppL x y hy)
  have hfirst : |mvfderiv I A x v - F x * mvfderiv I N x v| ≤
      ((R + r) * D₁ * C) * Real.sqrt (g.inner x v v) := by
    rw [ha.1.2, hn.1.2]
    have hb := centered_integral_le_majorant_mass μ hn.1.1 ha.1.1 (hmajor x).1
      (add_nonneg hR hr) (mul_nonneg hD₁ (Real.sqrt_nonneg _)) (hmajor x).2
      (fun y => by simpa only [mul_assoc, mul_comm, mul_left_comm] using (hderiv x y v).1)
      hosc
    convert hb using 1
    ring
  have hmassD : |mvfderiv I N x v| ≤ (D₁ * C) * Real.sqrt (g.inner x v v) := by
    rw [hn.1.2]
    have hb := abs_integral_le_majorant_mass μ hn.1.1 (hmajor x).1
      (mul_nonneg hD₁ (Real.sqrt_nonneg _)) (hmajor x).2
      (fun y => by simpa only [mul_assoc, mul_comm, mul_left_comm] using (hderiv x y v).1)
    convert hb using 1
    ring
  have hsecond : |hessFun g A x v v - F x * hessFun g N x v v| ≤
      ((R + r) * D₂ * C) * g.inner x v v := by
    rw [ha.2.2, hn.2.2]
    have hb := centered_integral_le_majorant_mass μ hn.2.1 ha.2.1 (hmajor x).1
      (add_nonneg hR hr) (mul_nonneg hD₂ (metric_inner_self_nonneg g x v)) (hmajor x).2
      (fun y => by simpa only [mul_assoc, mul_comm, mul_left_comm] using (hderiv x y v).2)
      hosc
    convert hb using 1
    ring
  exact ⟨normalized_average_differential_bound g hA hN hpos x hm (hmass x).2 v hfirst,
    normalized_average_hessian_bound g hA hN hpos x hm (hmass x).2
      (mul_nonneg hD₁ hC) v hfirst hmassD hsecond⟩

end RicciFlow.Analysis.Integration
