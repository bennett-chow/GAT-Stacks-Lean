/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Precompactness

/-! # Compact reference-covariant bounds for original coordinate metric jets

The reference constant is chosen before both metrics and all evaluation points.
The scalar component estimate is the pinned foundation's `chartJet_sub_le`.
The private finite-Pi adapter follows `gramPi_sub_le` in that same source.
No candidate inverse or connection bound is assumed.
-/

noncomputable section
open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Calculus ChartedSpace IsManifold
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
private theorem gramPi_sub_le
    (u u' : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x₀ : M) (z : E) (r : ℕ) (B : ℝ)
    (hB : 0 ≤ B)
    (hentry : ∀ i j : Fin (Module.finrank ℝ E),
      ‖iteratedFDeriv ℝ r (chartGramOnE (I := 𝓘(ℝ, E)) u x₀ i j) z -
          iteratedFDeriv ℝ r (chartGramOnE (I := 𝓘(ℝ, E)) u' x₀ i j) z‖ ≤ B)
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ‖iteratedFDeriv ℝ r (chartGramPi (I := 𝓘(ℝ, E)) u x₀) z -
        iteratedFDeriv ℝ r (chartGramPi (I := 𝓘(ℝ, E)) u' x₀) z‖ ≤ B := by
  classical
  have hsmooth (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
      (i j : Fin (Module.finrank ℝ E)) :
      ContDiffAt ℝ ∞ (chartGramOnE (I := 𝓘(ℝ, E)) g x₀ i j) z :=
    (chartGramOnE_contDiffOn (I := 𝓘(ℝ, E)) g x₀ i j).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).mem_nhds hz)
  have hrow (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
      (i : Fin (Module.finrank ℝ E)) :
      ContDiffAt ℝ ∞ (fun w j => chartGramOnE (I := 𝓘(ℝ, E)) g x₀ i j w) z :=
    contDiffAt_pi' fun j => hsmooth g i j
  have hmat (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
      ContDiffAt ℝ ∞ (chartGramPi (I := 𝓘(ℝ, E)) g x₀) z :=
    contDiffAt_pi' fun i => hrow g i
  have hr : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    exact_mod_cast le_top
  have hsub :
      (chartGramPi (I := 𝓘(ℝ, E)) u x₀ - chartGramPi (I := 𝓘(ℝ, E)) u' x₀) =
        fun w i j => chartGramOnE (I := 𝓘(ℝ, E)) u x₀ i j w -
          chartGramOnE (I := 𝓘(ℝ, E)) u' x₀ i j w := rfl
  rw [← iteratedFDeriv_sub_apply ((hmat u).of_le hr) ((hmat u').of_le hr), hsub]
  have hrowSub : ∀ i : Fin (Module.finrank ℝ E),
      ContDiffAt ℝ (r : WithTop ℕ∞)
        (fun w j => chartGramOnE (I := 𝓘(ℝ, E)) u x₀ i j w -
          chartGramOnE (I := 𝓘(ℝ, E)) u' x₀ i j w) z :=
    fun i => ((hrow u i).sub (hrow u' i)).of_le hr
  rw [iteratedFDeriv_pi hrowSub le_rfl, ContinuousMultilinearMap.opNorm_pi,
    pi_norm_le_iff_of_nonneg hB]
  intro i
  have hentrySub : ∀ j : Fin (Module.finrank ℝ E),
      ContDiffAt ℝ (r : WithTop ℕ∞)
        (fun w => chartGramOnE (I := 𝓘(ℝ, E)) u x₀ i j w -
          chartGramOnE (I := 𝓘(ℝ, E)) u' x₀ i j w) z :=
    fun j => ((hsmooth u i j).sub (hsmooth u' i j)).of_le hr
  rw [iteratedFDeriv_pi hentrySub le_rfl, ContinuousMultilinearMap.opNorm_pi,
    pi_norm_le_iff_of_nonneg hB]
  intro j
  have hfun : (fun w => chartGramOnE (I := 𝓘(ℝ, E)) u x₀ i j w -
      chartGramOnE (I := 𝓘(ℝ, E)) u' x₀ i j w) =
      chartGramOnE (I := 𝓘(ℝ, E)) u x₀ i j - chartGramOnE (I := 𝓘(ℝ, E)) u' x₀ i j := rfl
  rw [hfun, iteratedFDeriv_sub_apply ((hsmooth u i j).of_le hr)
    ((hsmooth u' i j).of_le hr)]
  exact hentry i j

/-- Every original Gram derivative through a prescribed finite order is bounded
by the sum of reference covariant norms on a compact subset of one fixed chart.
The positive constant is independent of both metrics and the evaluation point. -/
theorem exists_chartGramPi_covariant_bound
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target) (p : ℕ) :
    ∃ C > 0, ∀ (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E), y ∈ K →
      ∀ j ≤ p, ‖iteratedFDeriv ℝ j (chartGramPi g α) y -
        iteratedFDeriv ℝ j (chartGramPi h α) y‖ ≤
        C * ∑ q ∈ Finset.range (p + 1),
          metricDerivNorm q g h gRef ((extChartAt 𝓘(ℝ, E) α).symm y) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := (extChartAt 𝓘(ℝ, E) α).symm '' K
  have hL : IsCompact L := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) α).mono (by simpa using hKU))
  have hLU : L ⊆ (chartAt E α).source := by
    rintro x ⟨y, hy, rfl⟩
    exact (chartAt E α).map_target (hKU hy)
  have hb := fun j : ℕ => chartJet_sub_le gRef α hL hLU j
  choose c hc hcBound using hb
  let C := 1 + ∑ j ∈ Finset.range (p + 1), c j
  have hcSum : 0 ≤ ∑ j ∈ Finset.range (p + 1), c j :=
    Finset.sum_nonneg fun j _ => hc j
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun g h y hy j hj => ?_⟩
  let x := (extChartAt 𝓘(ℝ, E) α).symm y
  have hx : x ∈ L := mem_image_of_mem _ hy
  have hxy : extChartAt 𝓘(ℝ, E) α x = y :=
    (extChartAt 𝓘(ℝ, E) α).right_inv (by simpa using hKU hy)
  have hs : 0 ≤ ∑ q ∈ Finset.range (p + 1), metricDerivNorm q g h gRef x :=
    Finset.sum_nonneg fun q _ => Real.sqrt_nonneg _
  apply gramPi_sub_le g h α y j _ (mul_nonneg hC.le hs) ?_ (by simpa using hKU hy)
  intro a b
  have he := hcBound j g h x hx a b
  rw [hxy] at he
  have hjc : c j ≤ ∑ q ∈ Finset.range (p + 1), c q :=
    Finset.single_le_sum (fun q _ => hc q) (Finset.mem_range.mpr (by omega))
  have hcs : c j ≤ C := hjc.trans (by dsimp [C]; linarith)
  have hsum : (∑ q ∈ Finset.range (j + 1), metricDerivNorm q g h gRef x) ≤
      ∑ q ∈ Finset.range (p + 1), metricDerivNorm q g h gRef x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => Real.sqrt_nonneg _)
  exact he.trans ((mul_le_mul_of_nonneg_left hsum (hc j)).trans
    (mul_le_mul_of_nonneg_right hcs hs))

/-- One reference-only threshold controls all original Gram jets through p from
the sum of the actual reference covariant metric-difference norms through p. -/
theorem chartGramPi_covariant_uniform_tolerance
    (gRef : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E), y ∈ K →
      (∑ q ∈ Finset.range (p + 1),
        metricDerivNorm q g h gRef ((extChartAt 𝓘(ℝ, E) α).symm y)) < δ →
      ∀ j ≤ p, ‖iteratedFDeriv ℝ j (chartGramPi g α) y -
        iteratedFDeriv ℝ j (chartGramPi h α) y‖ < ε := by
  obtain ⟨C, hC, hb⟩ := exists_chartGramPi_covariant_bound gRef α hK hKU p
  refine ⟨ε / C, div_pos hε hC, fun g h y hy hs j hj => ?_⟩
  apply (hb g h y hy j hj).trans_lt
  simpa only [mul_comm] using (lt_div_iff₀ hC).mp hs

end DifferentialGeometry.Geometry.Metric
