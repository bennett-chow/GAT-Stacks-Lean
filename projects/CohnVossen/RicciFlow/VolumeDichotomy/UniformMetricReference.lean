/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CompactScalarOperatorConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Parameter
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.CompactEquivalence

/-! # Uniform reference change for actual metric jets on compact time windows

The reference-change constant is derived from joint smoothness of the model
and compactness. In particular no convergence measured in the moving model
metric is assumed.
-/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
/-- Metric compatibility removes the fixed reference metric from every
positive covariant derivative. -/
theorem norm_metric_iterCov_eq_metricDerivNorm
    (g R : SmoothRiemannianMetric I M) {j : ℕ} (hj : 1 ≤ j) (x : M) :
    Real.sqrt (normSq0S R x (2+j) (iterCov R 2 (metricTensorField g) j x)) =
      metricDerivNorm j g R R x := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis R x
  rw [metricDerivNorm_eq_iterCov g R R j b
    (metricInverseInBasis_identity_of_orthonormal R b hb)]
  obtain ⟨j',rfl⟩ : ∃ j', j = j'+1 := ⟨j-1,by omega⟩
  rw [iterCov_sub,iterCov_metric_zero,sub_zero]

/-- One reference-change constant works uniformly on the whole compact
space-time window, for arbitrary pairs of source metrics and all jets through p. -/
theorem exists_compact_time_metric_reference_bound
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C) (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc a b, ∀ (A B : SmoothRiemannianMetric I M),
      ∀ r ≤ p, ∀ x ∈ C, metricDerivNorm r A B (g t) x ≤
        D * ∑ k ∈ Finset.range (p+1), metricDerivNorm k A B R x := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K,hK,hCK⟩ := exists_compact_superset hC
  have hs := metricFamilySmoothOn_of_contMDiffOn (RealTimeInterval.closed a b hab) g hg
  obtain ⟨Q,hQ,hEq⟩ := exists_metric_uniform_equivalent_on_compact_of_metricFamilySmoothOn
    g hs isCompact_Icc Subset.rfl hK R
  have hlocal : ∀ x ∈ (univ : Set M), ∃ V : Set E, IsOpen V ∧ extChartAt I x x ∈ V ∧
      V ⊆ (extChartAt I x).target ∧ ∀ i j : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE (g z.1) x i j z.2) (Icc a b ×ˢ V) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE R x i j z.2) (Icc a b ×ˢ V) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE R x i j z.2) (Icc a b ×ˢ V) := by
    intro x _
    refine ⟨(extChartAt I x).target,isOpen_extChartAt_target x,mem_extChartAt_target x,
      Subset.rfl,?_⟩
    intro i j
    have hmain := chartGramOnE_joint_contDiffOn g (Icc a b) hg x i j
    have hfixed : ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE R x i j z.2)
        (Icc a b ×ˢ (extChartAt I x).target) :=
      (chartGramOnE_contDiffOn R x i j).comp contDiffOn_snd (fun _ hz => hz.2)
    exact ⟨hmain,hfixed,hfixed⟩
  have hNorm := metricDerivNormSupOn_continuousOn g (fun _ => R) (fun _ => R)
    hlocal hK (subset_univ K) p
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hNorm
  let Br := max 1 B
  have hBr : 0 ≤ Br := zero_le_one.trans (le_max_left _ _)
  have hSup (t : ℝ) (ht : t ∈ Icc a b) : metricDerivNormSupOn K p (g t) R R ≤ Br := by
    have hb := hB t ht
    rw [Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans (hb.trans (le_max_right _ _))
  let F := Real.sqrt (Q ^ (2+p))
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hIter (t : ℝ) (ht : t ∈ Icc a b) (x : M) (hx : x ∈ K) (j : ℕ)
      (hj : 1 ≤ j) (hjp : j ≤ p) :
      Real.sqrt (normSq0S (g t) x (2+j) (iterCov R 2 (metricTensorField (g t)) j x)) ≤
        F * Br := by
    calc
      _ ≤ Real.sqrt (Q ^ (2+j)) *
          Real.sqrt (normSq0S R x (2+j) (iterCov R 2 (metricTensorField (g t)) j x)) :=
        sqrt_normSq0S_le_of_metric_equiv R (g t) x (2+j) hQ ((hEq t ht).2 x hx) _
      _ = Real.sqrt (Q ^ (2+j)) * metricDerivNorm j (g t) R R x := by
        rw [norm_metric_iterCov_eq_metricDerivNorm (g t) R hj]
      _ ≤ F * Br := mul_le_mul
        (Real.sqrt_le_sqrt (pow_le_pow_right₀ hQ (by omega)))
        ((derivNorm_le_sup hK hjp (g t) R R hx).trans (hSup t ht))
        (Real.sqrt_nonneg _) hF
  obtain ⟨D,hD,hbound⟩ := exists_uniform_metric_deriv_norm_reference_bound
    (I := I) (M := M) p hQ (mul_nonneg hF hBr)
  refine ⟨D,hD,?_⟩
  intro t ht A B r hr x hx
  exact hbound (interior K) isOpen_interior R (g t)
    (fun y hy v => (hEq t ht).2 y (interior_subset hy) v)
    (fun y hy j hj hjp => hIter t ht y (interior_subset hy) j hj hjp)
    A B r hr x (hCK hx)

/-- The original fixed-reference compact metric convergence gives moving-model
metric convergence uniformly for every point and every derivative through p. -/
theorem eventually_relative_metric_jets_lt
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C) (p : ℕ)
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn C p (G j t) (g t) R < η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C, ∀ r ≤ p,
      metricDerivNorm r (G j t) (g t) (g t) x < ε := by
  obtain ⟨D,hD,hbound⟩ := exists_compact_time_metric_reference_bound R g hab hg hC p
  let A : ℝ := D * (p+1 : ℕ)
  have hA : 0 ≤ A := mul_nonneg hD (Nat.cast_nonneg _)
  let η := ε / (A+1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hbudget : A * η < ε := by
    have he : (A+1) * η = ε := mul_div_cancel₀ _ (by positivity)
    nlinarith
  filter_upwards [hconv η hη] with j hj
  intro t ht x hx r hr
  have hs : (∑ k ∈ Finset.range (p+1), metricDerivNorm k (G j t) (g t) R x) ≤
      (p+1 : ℕ) * η := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (p+1), η := Finset.sum_le_sum fun k hk =>
        (derivNorm_le_sup hC (by simpa using hk : k ≤ p) (G j t) (g t) R hx).trans (hj t ht).le
      _ = _ := by simp
  exact (hbound t ht (G j t) (g t) r hr x hx).trans_lt
    ((mul_le_mul_of_nonneg_left hs hD).trans_lt (by simpa only [A,mul_assoc] using hbudget))

end RicciFlow.VolumeDichotomy
