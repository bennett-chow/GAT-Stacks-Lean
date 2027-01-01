/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianLevelMoment
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianLevelMinimizer

/-! # Physical closure points retain the actual column levels

The localization ball is open. This lemma retains precisely the closed radius
and actual kernel threshold required by the moment/Nash comparison.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- A closure minimizer from a physically localized actual kernel level set
still has the same level and the closed physical radius bound. -/
theorem actual_kernel_localized_level_closure
    {g : ℝ → SmoothRiemannianMetric I M} {a b s r : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsr : s < r) (hrb : r ≤ b)
    (w z v : M) (α R : ℝ)
    (hv : v ∈ closure ({y | α ≤ K y r w s} ∩ riemannianBallOf (g r) z R)) :
    α ≤ K v r w s ∧ (riemannianEDistOf (g r) z v).toReal ≤ R := by
  let : PseudoMetricSpace M := (g r).toPseudoMetricSpace
  have hKcont : Continuous (fun y => K y r w s) :=
    (hK.smooth.contMDiff_spatial has hsr hrb).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed ({y | α ≤ K y r w s} ∩ {y | dist z y ≤ R}) :=
    (isClosed_le continuous_const hKcont).inter
      (isClosed_le (continuous_const.dist continuous_id) continuous_const)
  have hsub : {y | α ≤ K y r w s} ∩ riemannianBallOf (g r) z R ⊆
      {y | α ≤ K y r w s} ∩ {y | dist z y ≤ R} := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    have hh := hy.2
    change edist z y < ENNReal.ofReal R at hh
    exact (edist_lt_ofReal.mp hh).le
  exact (closure_minimal hsub hclosed) hv

/-- The actual two localized column sets have physical closure minimizers
satisfying all of the closed level/radius inputs to the moment estimate. -/
theorem actual_kernel_localized_pair_minimizers
    {g : ℝ → SmoothRiemannianMetric I M} {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsr : s < r)
    (hrt : r < t) (htb : t ≤ b) (x y₁ y₂ z : M) (R : ℝ)
    (hA₁ : ({y | K x t y₁ s / 2 ≤ K y r y₁ s} ∩
      riemannianBallOf (g r) z R).Nonempty)
    (hA₂ : ({y | K x t y₂ s / 2 ≤ K y r y₂ s} ∩
      riemannianBallOf (g r) z R).Nonempty) :
    ∃ v₁ v₂ : M, K x t y₁ s / 2 ≤ K v₁ r y₁ s ∧
      K x t y₂ s / 2 ≤ K v₂ r y₂ s ∧
      (riemannianEDistOf (g r) z v₁).toReal ≤ R ∧
      (riemannianEDistOf (g r) z v₂).toReal ≤ R ∧
      (riemannianEDistOf (g r) v₁ v₂).toReal ≤ riemannianSetDist (g r)
        ({y | K x t y₁ s / 2 ≤ K y r y₁ s} ∩ riemannianBallOf (g r) z R)
        ({y | K x t y₂ s / 2 ≤ K y r y₂ s} ∩ riemannianBallOf (g r) z R) := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hsep⟩ :=
    exists_closure_pair_le_riemannianSetDist (g r) hA₁ hA₂
  have h₁ := actual_kernel_localized_level_closure hK has hsr (hrt.le.trans htb)
    y₁ z v₁ (K x t y₁ s / 2) R hv₁
  have h₂ := actual_kernel_localized_level_closure hK has hsr (hrt.le.trans htb)
    y₂ z v₂ (K x t y₂ s / 2) R hv₂
  exact ⟨v₁, v₂, h₁.1, h₂.1, h₁.2, h₂.2, hsep⟩

end RicciFlow.VolumeDichotomy
