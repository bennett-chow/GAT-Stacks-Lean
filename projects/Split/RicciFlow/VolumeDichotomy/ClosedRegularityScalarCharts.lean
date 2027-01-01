/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularityCompactIntegrals
import RicciFlow.VolumeDichotomy.UniformMetricReference
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence

/-! # Uniform convergence of signed scalar curvature on compact comparison charts -/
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


private theorem uniform_metric_two_jet_bound
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ)) {K : Set M} (hK : IsCompact K) :
    ∃ D : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ j ≤ 2, metricCovDerivNorm j (g t) R x ≤ D := by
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
    hlocal hK (subset_univ K) 2
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hNorm
  obtain ⟨c₀,h₀⟩ := metricCovDerivNorm_bddOn hK 0 R R
  obtain ⟨c₁,h₁⟩ := metricCovDerivNorm_bddOn hK 1 R R
  obtain ⟨c₂,h₂⟩ := metricCovDerivNorm_bddOn hK 2 R R
  refine ⟨max c₀ (max c₁ c₂) + B,?_⟩
  intro t ht x hx j hj
  apply (covNorm_le_add j (g t) R R x).trans
  apply add_le_add
  · interval_cases j
    · exact (h₀ x hx).trans (le_max_left _ _)
    · exact (h₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (derivNorm_le_sup hK hj (g t) R R hx).trans ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hB t ht))

section Rows
open DifferentialGeometry.Geometry RicciFlow.Geometry
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace M]

/-- Signed scalar comparison in an actual chart, uniformly over both space
and time. Only the two-jet of the comparison metric and positivity on the
fixed compact are used in the scalar curvature estimate. -/
theorem eventually_scalar_sub_le_on_comparison_chart
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℕ → ℝ → SmoothRiemannianMetric I M)
    (h : ℕ → ℝ → SmoothRiemannianMetric I N) (Φ : ℕ → PartialDiffeomorph I I M N ∞)
    (R : SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ)) {K : Set M} (hK : IsCompact K)
    (hjets : ∀ δ > (0:ℝ), ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn K 2 (G j t) (g t) R < δ)
    (hchart : ∀ᶠ j in atTop, ∃ U : TopologicalSpace.Opens M, K ⊆ U ∧ (U : Set M) ⊆ (Φ j).source ∧
      ∀ t ∈ Icc a b, ∀ x ∈ U, ∀ v w : TangentSpace I x, (G j t).inner x v w =
        (h j t).inner (Φ j x) (mfderiv I I (Φ j) x v) (mfderiv I I (Φ j) x w))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
      |metricScalarAt (h j t) (Φ j x) - metricScalarAt (g t) x| ≤ ε := by
  obtain ⟨D,hD⟩ := uniform_metric_two_jet_bound R g hg hK
  obtain ⟨L,_,hL,_,href,_⟩ := exists_compact_reference_volume_bounds R g hab hg hK
  let c := L⁻¹ / 2
  have hc : 0 < c := half_pos (inv_pos.mpr hL)
  obtain ⟨C,hC,hcomp⟩ := exists_abs_metricScalarAt_sub_le R hK c (D+1) hc
  let δ := ε / (3*C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hjets c hc,hjets 1 zero_lt_one,hjets δ hδ,hchart] with j h₁ h₂ h₃ hΦ
  obtain ⟨U,hKU,hUs,hm⟩ := hΦ
  intro t ht x hx
  have he := metricScalarAt_eq_of_partialDiffeomorph_restriction (Φ j) U hUs
    ((G j t).restrictOpen U) (h j t) (fun y v w => hm t ht y y.property v w) ⟨x,hKU hx⟩
  rw [metricScalarAt_restrictOpen] at he
  rw [← he]
  have hmodel (y : M) (hy : y ∈ K) (v : TangentSpace I y) :
      2*c*R.inner y v v ≤ (g t).inner y v v := by
    have hh := mul_le_mul_of_nonneg_left (href t ht y hy v) (inv_pos.mpr hL).le
    dsimp [c]
    rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at hh
    linarith only [hh]
  have hcmp := hcomp (G j t) (g t) (fun y hy v => by
    have hpos := metric_inner_self_nonneg R y v
    have hh := metricDifference_abs_le (G j t) (g t) R y v v
    rw [mul_assoc,Real.mul_self_sqrt hpos] at hh
    have hd := (derivNorm_le_sup hK (by decide : 0 ≤ 2) (G j t) (g t) R hy).trans (h₁ t ht).le
    nlinarith only [(abs_le.mp hh).1, hmodel y hy v,mul_le_mul_of_nonneg_right hd hpos])
    (fun y hy v => by
      nlinarith only [hmodel y hy v,mul_nonneg hc.le (metric_inner_self_nonneg R y v)])
    (fun y hy k hk => (covNorm_le_add k (G j t) (g t) R y).trans (add_le_add
      (hD t ht y hy k hk) ((derivNorm_le_sup hK hk (G j t) (g t) R hy).trans (h₂ t ht).le)))
    (fun y hy k hk => (hD t ht y hy k hk).trans (by linarith)) x hx
  apply hcmp.trans
  have hsum : (∑ k ∈ Finset.range 3, metricDerivNorm k (G j t) (g t) R x) ≤ 3*δ := by
    calc
      _ ≤ ∑ _k ∈ Finset.range 3, δ := Finset.sum_le_sum (fun k hk =>
        (derivNorm_le_sup hK (by have := Finset.mem_range.mp hk; omega : k ≤ 2)
          (G j t) (g t) R hx).trans (h₃ t ht).le)
      _ = _ := by simp
  apply (mul_le_mul_of_nonneg_left hsum hC.le).trans_eq
  dsimp [δ]
  field_simp
end Rows
end RicciFlow.VolumeDichotomy
