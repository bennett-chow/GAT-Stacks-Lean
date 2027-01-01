/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.LipschitzPartition
import RicciFlow.Analysis.Estimates.LipschitzPartitionGradient

/-! Compact recovery from local coarse Lipschitz data. Each patch is extended by
an actual infimal Lipschitz extension, and the finite radial partition glues
these extensions. The resulting function has explicit support, scalar error,
global Lipschitz control, and an almost-everywhere gradient bound by a spatially
varying majorant. This does not assume or prove varying-space energy convergence. -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local scalar Lipschitz data with an additive error admit an actual compact
Lipschitz recovery whose Riemannian gradient follows the local majorant. -/
theorem exists_compact_lipschitz_recovery_of_local_additive_error
    {ι : Type*} [Fintype ι] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {S : Set M} (o : ι → M) (r R : ι → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hgap : ∀ i, r i < R i) (hcover : ∀ x ∈ S, ∃ i, x ∈ Metric.ball (o i) (r i))
    {f : M → ℝ} (hf : Function.support f ⊆ interior S) (L : ι → ℝ≥0) (B : ℝ≥0)
    (hB : ∀ x, |f x| ≤ B) {ε : ℝ} (hε : 0 ≤ ε)
    (hlocal : ∀ i, ∀ x ∈ Metric.closedBall (o i) (R i),
      ∀ y ∈ Metric.closedBall (o i) (R i), f x ≤ f y + (L i : ℝ) * dist x y + ε)
    (A : M → ℝ) (hA : ∀ x, 0 ≤ A x)
    (hmajor : ∀ i, ∀ x ∈ Metric.closedBall (o i) (R i), (L i : ℝ) ≤ A x) :
    let P : ℝ≥0 := 2 * ∑ j, Real.toNNReal (1 / (R j - r j))
    ∃ u : M → ℝ, LipschitzWith (∑ i, (B * P + L i)) u ∧ HasCompactSupport u ∧
      tsupport u ⊆ ⋃ i, Metric.closedBall (o i) (R i) ∧
      (∀ x, |u x| ≤ B) ∧ (∀ x, |u x - f x| ≤ ε) ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        normGradSqFun g u x ≤ (A x + ε * (Fintype.card ι : ℝ) * (P : ℝ)) ^ 2 := by
  classical
  intro P
  choose F hF hFB hFerr using fun i =>
    exists_bounded_lipschitz_approximation_of_additive_error
      (Metric.nonempty_closedBall.mpr (hR i)) (fun x : Metric.closedBall (o i) (R i) => f x)
      (L i) B hε (fun x y => hlocal i x x.property y y.property) (fun x => hB x)
  obtain ⟨ρ, hρ, hρc, hρsupp⟩ :=
    exists_lipschitz_partition_of_finite_ball_cover o r R hgap hcover
  let u := fun x => ∑ i, ρ i x * F i x
  have huLip : LipschitzWith (∑ i, (B * P + L i)) u :=
    lipschitzWith_partition_sum_mul ρ (fun _ => P) L (fun _ => B) hρ hF hFB
  have huc : HasCompactSupport u := by
    have hc := HasCompactSupport.finset_sum (s := Finset.univ)
      (f := fun i => (ρ i : M → ℝ) * F i) (fun i _ => (hρc i).mul_right)
    have heq : (∑ i, (ρ i : M → ℝ) * F i) = u := by
      ext x
      simp [u]
    rwa [heq] at hc
  have husupp : tsupport u ⊆ ⋃ i, Metric.closedBall (o i) (R i) := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun i => Metric.isClosed_closedBall)
    intro x hx
    by_contra hn
    have hz (i : ι) : ρ i x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hn (mem_iUnion.mpr ⟨i, hρsupp i h⟩)
    exact hx (by simp only [u, hz, zero_mul, Finset.sum_const_zero])
  have huB (x : M) : |u x| ≤ B := by
    calc
      _ ≤ ∑ i, |ρ i x * F i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ρ i x * (B : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (ρ.nonneg i x)]
        exact mul_le_mul_of_nonneg_left (hFB i x) (ρ.nonneg i x)
      _ = (∑ i, ρ i x) * (B : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (B : ℝ) := by
        have hs : ∑ i, ρ i x ≤ 1 := by
          simpa only [finsum_eq_sum_of_fintype] using ρ.sum_le_one x
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hs B.coe_nonneg
  have herrors (i : ι) (x : M) (hx : x ∈ tsupport (ρ i)) : |F i x - f x| ≤ ε :=
    hFerr i ⟨x, hρsupp i hx⟩
  obtain ⟨hscalar, hgradient⟩ := lipschitz_partition_scalar_gradient_bounds
    g hmetric ρ (fun _ => P) L hρ hF hf hε herrors
  refine ⟨u, huLip, huc, husupp, huB, hscalar, ?_⟩
  filter_upwards [hgradient] with x hx
  have hlocalSum : (∑ i, ρ i x * (L i : ℝ)) ≤ A x := by
    calc
      _ ≤ ∑ i, ρ i x * A x := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : x ∈ tsupport (ρ i)
        · exact mul_le_mul_of_nonneg_left (hmajor i x (hρsupp i hi)) (ρ.nonneg i x)
        · rw [image_eq_zero_of_notMem_tsupport hi, zero_mul, zero_mul]
      _ = (∑ i, ρ i x) * A x := (Finset.sum_mul _ _ _).symm
      _ ≤ A x := by
        have hs : ∑ i, ρ i x ≤ 1 := by
          simpa only [finsum_eq_sum_of_fintype] using ρ.sum_le_one x
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (hA x)
  have hnonneg : 0 ≤ (∑ i, ρ i x * (L i : ℝ)) + ε * ∑ _ : ι, (P : ℝ) := by
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ρ.nonneg i x) (L i).coe_nonneg)
      (mul_nonneg hε (Finset.sum_nonneg fun _ _ => P.coe_nonneg))
  have hle : (∑ i, ρ i x * (L i : ℝ)) + ε * ∑ _ : ι, (P : ℝ) ≤
      A x + ε * (Fintype.card ι : ℝ) * (P : ℝ) := by
    calc
      _ ≤ A x + ε * ∑ _ : ι, (P : ℝ) := add_le_add hlocalSum le_rfl
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact hx.trans (sq_le_sq₀ hnonneg (hnonneg.trans hle) |>.mpr hle)

end RicciFlow.Analysis.Estimates
