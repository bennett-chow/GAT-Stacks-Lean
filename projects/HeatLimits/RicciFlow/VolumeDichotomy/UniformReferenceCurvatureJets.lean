/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TensorReloweringJet
import RicciFlow.VolumeDichotomy.UniformHigherCurvatureBounds
import RicciFlow.VolumeDichotomy.ReverseMetricJets
import DifferentialGeometry.Geometry.Curvature.RiemannPerturbation
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar

/-! Uniform actual curvature transfer from fixed-reference metric jets. -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Uniform reference bounds for the connection curvature lowered by the model metric. -/
theorem exists_eventually_connection_curvature_reference_tower_bound
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    (hconv : ∀ K : Set M, IsCompact K → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ j in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn K k (G j t) (g t) R < η)
    {C : Set M} (hC : IsCompact C) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C, ∀ r ≤ p,
      Real.sqrt (normSq0S (g t) x (4+r) (iterCov (g t) 4
        (CovariantDerivative.rm04Section (g t) (metricCov (G j t))
          (metricCov_smooth (G j t))) r x)) ≤ B := by
  obtain ⟨A,hA,hmodel⟩ := exists_compact_curvature_tower_bound g hg hC p
  choose P hP hPb using fun r => exists_iterCov_rm04Section_uniform_bound
    (I := I) (M := M) r 1 A zero_le_one hA
  let B := ∑ r ∈ Finset.range (p+1), P r
  have hB : 0 ≤ B := Finset.sum_nonneg (fun r _ => (hP r).le)
  have hconn (k : Fin (p+2)) := eventually_connection_difference_jet_lt R g G hab hg hC
    k.val (hconv C hC (k.val+1)) zero_lt_one
  refine ⟨B,hB,?_⟩
  filter_upwards [Filter.eventually_all.mpr hconn] with j hj
  intro t ht x hx r hr
  have hm : Real.sqrt (normSq0S (g t) x (4+r)
      (iterCov (g t) 4 (metricRm04 (g t)) r x)) ≤ A := by
    have hh := hmodel t ht x hx r hr
    rwa [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq] at hh
  have hb := hPb r (g t) (G j t) x hm
    (fun k hk => (hj ⟨k,by omega⟩ t ht x hx).le)
  exact hb.trans (Finset.single_le_sum (fun k _ => (hP k).le)
    (Finset.mem_range.mpr (by omega : r < p+1)))

/-- The relowering defect and all of its fixed-order reference derivatives
vanish uniformly under the original metric convergence. -/
theorem eventually_curvature_reLower_defect_jet_lt
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    (hconv : ∀ K : Set M, IsCompact K → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ j in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn K k (G j t) (g t) R < η)
    {C : Set M} (hC : IsCompact C) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      Real.sqrt (normSq0S (g t) x (4+p) (iterCov (g t) 4
        (metricRm04 (G j t) - CovariantDerivative.rm04Section (g t) (metricCov (G j t))
          (metricCov_smooth (G j t))) p x)) < ε := by
  obtain ⟨B,hB,hT⟩ := exists_eventually_connection_curvature_reference_tower_bound
    R g G hab hg hconv hC p
  obtain ⟨K,hK,hbound⟩ := exists_iterCov_reLower_defect_bound (I := I) (M := M) p
  let N : ℝ := ∑ k ∈ Finset.range (p+1), (p.choose k : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let A : ℝ := K*B*N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let δ := ε/(A+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbudget : A*δ < ε := by
    have hh : (A+1)*δ=ε := mul_div_cancel₀ _ (by positivity)
    nlinarith
  filter_upwards [hT,eventually_relative_metric_jets_lt R g G hab hg hC p
    (hconv C hC p) hδ] with j hj hmetric
  intro t ht x hx
  let T := CovariantDerivative.rm04Section (g t) (metricCov (G j t))
    (metricCov_smooth (G j t))
  have hb := hbound (G j t) (g t) T x
  rw [← metricRm04_eq_reLower_connection_curvature (G j t) (g t)] at hb
  have hs : (∑ k ∈ Finset.range (p+1), (p.choose k : ℝ)*
      Real.sqrt (normSq0S (g t) x (4+k) (iterCov (g t) 4 T k x))*
      metricDerivNorm (p-k) (G j t) (g t) (g t) x) ≤ N*B*δ := by
    calc
      _ ≤ ∑ k ∈ Finset.range (p+1), (p.choose k : ℝ)*B*δ := by
        apply Finset.sum_le_sum
        intro k hk
        have hkp : k ≤ p := by have := Finset.mem_range.mp hk; omega
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hj t ht x hx k hkp)
          (Nat.cast_nonneg _)) (hmetric t ht x hx (p-k) (by omega)).le
          (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB)
      _ = N*B*δ := by dsimp [N]; rw [← Finset.sum_mul,← Finset.sum_mul]
  have he := mul_le_mul_of_nonneg_left hs hK.le
  have he' : K*(N*B*δ) = A*δ := by dsimp [A]; ring
  exact hb.trans_lt ((he.trans_eq he').trans_lt hbudget)

/-- Full Riemann tensors converge with every reference covariant derivative,
uniformly in time and space on each fixed compact cylinder. -/
theorem eventually_reference_curvature_jet_difference_lt
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    (hconv : ∀ K : Set M, IsCompact K → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ j in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn K k (G j t) (g t) R < η)
    {C : Set M} (hC : IsCompact C) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      Real.sqrt (normSq0S (g t) x (4+p) (iterCov (g t) 4
        (metricRm04 (G j t) - metricRm04 (g t)) p x)) < ε := by
  filter_upwards [eventually_curvature_reLower_defect_jet_lt R g G hab hg hconv hC p
    (half_pos hε),eventually_connection_curvature_jet_difference_lt R g G hab hg hC p
      (hconv C hC) (half_pos hε)] with j hj hk
  intro t ht x hx
  let T := CovariantDerivative.rm04Section (g t) (metricCov (G j t))
    (metricCov_smooth (G j t))
  have heq : metricRm04 (G j t) - metricRm04 (g t) =
      (metricRm04 (G j t)-T)+(T-metricRm04 (g t)) := by abel
  rw [heq,iterCov_add]
  exact (sqrt_normSq0S_add_le (g t) x (4+p) _ _).trans_lt
    (by have h₁ := hj t ht x hx; have h₂ := hk t ht x hx; linarith)
end RicciFlow.VolumeDichotomy
