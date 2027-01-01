/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.UniformMetricReference

/-! # Fixed-reference convergence from the moving reference of a regular atlas -/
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

private theorem exists_compact_time_fixed_reference_bound
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C) (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc a b, ∀ (A B : SmoothRiemannianMetric I M),
      ∀ r ≤ p, ∀ x ∈ C, metricDerivNorm r A B R x ≤
        D * ∑ k ∈ Finset.range (p+1), metricDerivNorm k A B (g t) x := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K,hK,hCK⟩ := exists_compact_superset hC
  have hs := metricFamilySmoothOn_of_contMDiffOn (RealTimeInterval.closed a b hab) g hg
  obtain ⟨Q,hQ,hEq⟩ := exists_metric_uniform_equivalent_on_compact_of_metricFamilySmoothOn
    g hs isCompact_Icc Subset.rfl hK R
  have hrev (t) (ht : t ∈ Icc a b) := metricUniformEquivalentOn_symm (hEq t ht)
  have hlocal : ∀ x ∈ (univ : Set M), ∃ V : Set E, IsOpen V ∧ extChartAt I x x ∈ V ∧
      V ⊆ (extChartAt I x).target ∧ ∀ i j : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE R x i j z.2) (Icc a b ×ˢ V) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE (g z.1) x i j z.2) (Icc a b ×ˢ V) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE (g z.1) x i j z.2) (Icc a b ×ˢ V) := by
    intro x _
    refine ⟨(extChartAt I x).target,isOpen_extChartAt_target x,mem_extChartAt_target x,
      Subset.rfl,?_⟩
    intro i j
    have hmain := chartGramOnE_joint_contDiffOn g (Icc a b) hg x i j
    have hfixed : ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE R x i j z.2)
        (Icc a b ×ˢ (extChartAt I x).target) :=
      (chartGramOnE_contDiffOn R x i j).comp contDiffOn_snd (fun _ hz => hz.2)
    exact ⟨hfixed, hmain, hmain⟩
  have hNorm := metricDerivNormSupOn_continuousOn (fun _ => R) g g
    hlocal hK (subset_univ K) p
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hNorm
  let Br := max 1 B
  have hBr : 0 ≤ Br := zero_le_one.trans (le_max_left _ _)
  have hSup (t : ℝ) (ht : t ∈ Icc a b) : metricDerivNormSupOn K p R (g t) (g t) ≤ Br := by
    have hb := hB t ht
    rw [Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans (hb.trans (le_max_right _ _))
  let F := Real.sqrt (Q ^ (2+p))
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hIter (t : ℝ) (ht : t ∈ Icc a b) (x : M) (hx : x ∈ K) (j : ℕ)
      (hj : 1 ≤ j) (hjp : j ≤ p) :
      Real.sqrt (normSq0S R x (2+j) (iterCov (g t) 2 (metricTensorField R) j x)) ≤
        F * Br := by
    calc
      _ ≤ Real.sqrt (Q ^ (2+j)) *
          Real.sqrt (normSq0S (g t) x (2+j) (iterCov (g t) 2 (metricTensorField R) j x)) :=
        sqrt_normSq0S_le_of_metric_equiv (g t) R x (2+j) hQ ((hrev t ht).2 x hx) _
      _ = Real.sqrt (Q ^ (2+j)) * metricDerivNorm j R (g t) (g t) x := by
        rw [norm_metric_iterCov_eq_metricDerivNorm R (g t) hj]
      _ ≤ F * Br := mul_le_mul
        (Real.sqrt_le_sqrt (pow_le_pow_right₀ hQ (by omega)))
        ((derivNorm_le_sup hK hjp R (g t) (g t) hx).trans (hSup t ht))
        (Real.sqrt_nonneg _) hF
  obtain ⟨D,hD,hbound⟩ := exists_uniform_metric_deriv_norm_reference_bound
    (I := I) (M := M) p hQ (mul_nonneg hF hBr)
  refine ⟨D,hD,?_⟩
  intro t ht A B r hr x hx
  exact hbound (interior K) isOpen_interior (g t) R
    (fun y hy v => (hrev t ht).2 y (interior_subset hy) v)
    (fun y hy j hj hjp => hIter t ht y (interior_subset hy) j hj hjp)
    A B r hr x (hCK hx)


/-- On a compact time band a native metric comparison measured relative to the moving
limit implies uniform covariant-jet convergence in any fixed smooth reference metric. -/
theorem eventually_fixed_metric_jets_of_moving_reference
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C) (p : ℕ)
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn C p (G j t) (g t) (g t) < η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn C p (G j t) (g t) R < ε := by
  obtain ⟨D,hD,hbound⟩ := exists_compact_time_fixed_reference_bound R g hab hg hC p
  let A : ℝ := D * (p+1 : ℕ)
  have hA : 0 ≤ A := mul_nonneg hD (Nat.cast_nonneg _)
  let η := (ε / 2) / (A+1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  have hbudget : A * η < ε / 2 := by
    have he : (A+1) * η = ε / 2 := mul_div_cancel₀ _ (by positivity)
    nlinarith
  filter_upwards [hconv η hη] with j hj
  intro t ht
  apply lt_of_le_of_lt (b := ε / 2) _ (half_lt_self hε)
  apply metricDerivNormSupOn_le_of_forall C p _ _ _ _ (half_pos hε).le
  intro r hr x hx
  have hs : (∑ k ∈ Finset.range (p+1), metricDerivNorm k (G j t) (g t) (g t) x) ≤
      (p+1 : ℕ) * η := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (p+1), η := Finset.sum_le_sum fun k hk =>
        (derivNorm_le_sup hC (by simpa using hk : k ≤ p) (G j t) (g t) (g t) hx).trans (hj t ht).le
      _ = _ := by simp
  apply le_of_lt
  exact (hbound t ht (G j t) (g t) r hr x hx).trans_lt
    ((mul_le_mul_of_nonneg_left hs hD).trans_lt (by simpa only [A,mul_assoc] using hbudget))

end RicciFlow.VolumeDichotomy
