/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Geometry.Manifold.BumpFunction
import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator
import RicciFlow.Analysis.Heat.Evolving.LocalPairing
import RicciFlow.Geometry.Operator.LaplacianChart
import RicciFlow.Analysis.Heat.BlowUpChartDistance

/-!
# Chart test functions for the dimension bound

Analytic input of the direct second-moment proof of journal Proposition 9.18 (Bamler,
*Compactness theory of the space of super Ricci flows*, Inventiones 2023, `Prop_H_dim_bound`; see
the project notes). Let `e = extChartAt I p`
and `L` a linear isometry from the chart Gram form of `g` at `p` onto Euclidean space
(`exists_chartIsometry`). The squared chart distance `|L (e(·) - e(p))|²` has Laplacian
`2 dim M` at `p` (the Euclidean Hessian `2 G` traced with `G⁻¹`, the first derivative vanishing).

## Main results

- `laplacian_eq_zero_of_notMem_tsupport`: the Laplacian vanishes off the support.
- `laplacian_chartSqDist_center`: `Δ_g f(p) = 2 dim M` for every smooth `f` equal near `p` to
  `|L (e(·) - e(p))|²`.
- `continuousOn_laplacian_of_metricFamilySmoothOn`, `exists_abs_laplacian_le`: joint continuity
  of `(s, x) ↦ Δ_{g_s} f(x)` at open times and a uniform bound on compact time windows for
  compactly supported `f`.
- `hasDerivAt_integral_mul_of_isConjugateHeatOn_const`: for a time-independent smooth compactly
  supported `f` and a conjugate heat solution `v`,
  `d/ds ∫ f v_s dg_s = -∫ (Δ_{g_s} f) v_s dg_s` (the IC-34 pairing identity).
-/

open Set Filter MeasureTheory Topology Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (LeviCivita)
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf)
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace RicciFlow.Analysis.Heat.BlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Locality

/-- **Locality of the Laplacian.** A smooth function has vanishing Laplacian off its topological
support. -/
theorem laplacian_eq_zero_of_notMem_tsupport (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : x ∉ tsupport f) :
    laplacian (LeviCivita g) g f x = 0 := by
  have heq : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hf.contMDiffAt contMDiffAt_const heq]
  exact laplacian_const _ _ 0 x

end Locality

section Center

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The second derivative form of the squared chart distance. -/
private def sqDistHess (L : E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 : ℝ) • (((ContinuousLinearMap.compL ℝ E F ℝ).flip L).comp ((innerSL ℝ).comp L))

omit [FiniteDimensional ℝ E] in
/-- The second derivative form of the squared chart distance, evaluated. -/
private theorem sqDistHess_apply (L : E →L[ℝ] F) (u w : E) :
    sqDistHess L u w = 2 * ⟪L u, L w⟫ := by
  simp [sqDistHess]

omit [FiniteDimensional ℝ E] in
/-- The derivative of `z ↦ |L (z - c)|²`. -/
private theorem hasFDerivAt_sqDist (L : E →L[ℝ] F) (c z : E) :
    HasFDerivAt (fun z => ‖L (z - c)‖ ^ 2) (sqDistHess L (z - c)) z := by
  have h1 : HasFDerivAt (fun z => L (z - c)) L z := by
    have h := L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have h2 := h1.norm_sq
  convert h2 using 1
  ext w
  simp [sqDistHess_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- The derivative of `z ↦ |L (z - c)|²` as a function. -/
private theorem fderiv_sqDist (L : E →L[ℝ] F) (c : E) :
    fderiv ℝ (fun z => ‖L (z - c)‖ ^ 2) = fun z => sqDistHess L (z - c) :=
  funext fun z => (hasFDerivAt_sqDist L c z).fderiv

omit [FiniteDimensional ℝ E] in
/-- The second derivative of `z ↦ |L (z - c)|²`. -/
private theorem fderiv_fderiv_sqDist (L : E →L[ℝ] F) (c z : E) :
    fderiv ℝ (fderiv ℝ (fun z => ‖L (z - c)‖ ^ 2)) z = sqDistHess L := by
  rw [fderiv_sqDist]
  have h : HasFDerivAt (fun z => sqDistHess L (z - c)) (sqDistHess L) z := by
    have h := (sqDistHess L).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  exact h.fderiv

/-- **The trace identity** `Σ_{ij} (G⁻¹)_{ij} G_{ij} = n` for an invertible symmetric matrix. -/
theorem sum_inv_mul_self_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.IsHermitian)
    (hdet : IsUnit G.det) : ∑ i, ∑ j, G⁻¹ i j * G i j = n := by
  have h1 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hdet
  have h2 : (G⁻¹ * G).trace = n := by rw [h1, Matrix.trace_one, Fintype.card_fin]
  rw [← h2, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hG.apply j i
  simp only [star_trivial] at this
  rw [this]

/-- **The Laplacian of the squared chart distance at the centre.** Let `L` be a continuous
linear map with `⟪L u, L w⟫` equal to the chart Gram form of `g` at the centre `p`. Every smooth
`f` equal near `p` to `|L (e(·) - e(p))|²`, `e = extChartAt I p`, has `Δ_g f(p) = 2 dim M`. -/
theorem laplacian_chartSqDist_center [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) (p : M) (L : E →L[ℝ] F)
    (hL : ∀ u w, ⟪L u, L w⟫ = chartGramForm g p p u w) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hfp : f =ᶠ[𝓝 p] fun a => ‖L (extChartAt I p a - extChartAt I p p)‖ ^ 2) :
    laplacian (LeviCivita g) g f p = 2 * Module.finrank ℝ E := by
  classical
  set e := extChartAt I p with he
  have hy : e p ∈ e.target := mem_extChartAt_target p
  have hlap := RicciFlow.Geometry.Operator.laplacian_eq_chart_nondivergence g p hf hy
  rw [e.left_inv (mem_extChartAt_source p)] at hlap
  rw [hlap]
  -- the chart representation agrees near `e p` with the squared distance
  have hφ : scalarOnE (I := I) p f =ᶠ[𝓝 (e p)] fun z => ‖L (z - e p)‖ ^ 2 := by
    have h1 : ∀ᶠ z in 𝓝 (e p), e.symm z ∈ {a | f a = ‖L (e a - e p)‖ ^ 2} := by
      have hc : ContinuousAt e.symm (e p) := continuousAt_extChartAt_symm p
      have hfp' : {a | f a = ‖L (e a - e p)‖ ^ 2} ∈ 𝓝 (e.symm (e p)) := by
        rw [e.left_inv (mem_extChartAt_source p)]
        exact hfp
      exact hc.preimage_mem_nhds hfp'
    filter_upwards [h1, (isOpen_extChartAt_target (I := I) p).mem_nhds hy] with z hz hzt
    simp only [scalarOnE_def] at hz ⊢
    rw [hz, e.right_inv hzt]
  have hd1 : fderiv ℝ (scalarOnE (I := I) p f) (e p) = 0 := by
    rw [hφ.fderiv_eq, fderiv_sqDist]
    change sqDistHess L (e p - e p) = 0
    rw [sub_self, map_zero]
  have hd2 : fderiv ℝ (fderiv ℝ (scalarOnE (I := I) p f)) (e p) = sqDistHess L := by
    rw [hφ.fderiv.fderiv_eq, fderiv_fderiv_sqDist]
  simp only [hd1, hd2, zero_apply, mul_zero, Finset.sum_const_zero,
    sub_zero, sqDistHess_apply, hL, chartGramForm_basis, chartInvGramOnE_def]
  rw [e.left_inv (mem_extChartAt_source p)]
  have hb : p ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' p
  have hpos := chartGramMatrix_posDef (I := I) g p hb
  have hsum := sum_inv_mul_self_eq (chartGramMatrix g p p)
    (chartGramMatrix_isHermitian (I := I) g p p) (isUnit_iff_ne_zero.2 hpos.det_pos.ne')
  simp only [chartInvGramMatrix]
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Center

section Family

attribute [local instance] borelOf

/-- **Joint continuity of the Laplacian at open times** of a metric family smooth on `[c, d]`. -/
theorem continuousOn_laplacian_of_metricFamilySmoothOn [I.Boundaryless] [T2Space M]
    {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ} (hcd : c ≤ d)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContinuousOn (fun q : ℝ × M => laplacian (LeviCivita (g q.1)) (g q.1) f q.2)
      (Ioo c d ×ˢ univ) :=
  hg.leviCivitaLaplacian_continuousOn (fun _ h => h) (uniqueDiffOn_Ioo c d) hf

/-- **Continuity of the Laplacian at one open time** of a metric family smooth on `[c, d]`. -/
theorem continuous_laplacian_of_metricFamilySmoothOn [I.Boundaryless] [T2Space M]
    {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ} (hcd : c ≤ d)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {σ : ℝ} (hσ : σ ∈ Ioo c d) :
    Continuous fun x => laplacian (LeviCivita (g σ)) (g σ) f x := by
  have h := (continuousOn_laplacian_of_metricFamilySmoothOn hcd hg hf).comp_continuous
    (continuous_const.prodMk continuous_id) (f := fun x : M => (σ, x)) fun x => ⟨hσ, mem_univ x⟩
  exact h

/-- **The Laplacian of a compactly supported smooth function is compactly supported.** -/
theorem hasCompactSupport_laplacian [T2Space M] (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    HasCompactSupport fun x => laplacian (LeviCivita g) g f x :=
  HasCompactSupport.intro hfc fun _ hx => laplacian_eq_zero_of_notMem_tsupport g hf hx

/-- **A uniform bound for the Laplacian** of a compactly supported smooth function along a metric
family smooth on `[c, d]`, on a time window `[α, β] ⊆ (c, d)`. -/
theorem exists_abs_laplacian_le [I.Boundaryless] [T2Space M]
    {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ} (hcd : c ≤ d)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) {α β : ℝ} (hcα : c < α)
    (hβd : β < d) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc α β, ∀ x, |laplacian (LeviCivita (g s)) (g s) f x| ≤ C := by
  have hK : IsCompact (Icc α β ×ˢ tsupport f) := isCompact_Icc.prod hfc
  have hcont : ContinuousOn (fun q : ℝ × M => laplacian (LeviCivita (g q.1)) (g q.1) f q.2)
      (Icc α β ×ˢ tsupport f) :=
    (continuousOn_laplacian_of_metricFamilySmoothOn hcd hg hf).mono
      (prod_mono (fun s (hs : s ∈ Icc α β) => (⟨hcα.trans_le hs.1, hs.2.trans_lt hβd⟩ :
        s ∈ Ioo c d)) (subset_univ _))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun s hs x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have := hC (s, x) ⟨hs, hx⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [laplacian_eq_zero_of_notMem_tsupport (g s) hf hx, abs_zero]
    exact le_max_right _ _

/-- **The pairing identity for a time-independent test function** (IC-34,
`hasDerivAt_integral_mul_of_isConjugateHeatOn`): for `g` smooth on `[a, b]`, a smooth compactly
supported `f` and a classical conjugate heat solution `v` on `[a, b]`,
`d/ds ∫ f v_s dg_s = -∫ (Δ_{g_s} f) v_s dg_s` at every `s ∈ (a, b)`. -/
theorem hasDerivAt_integral_mul_of_isConjugateHeatOn_const [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) {v : ℝ → M → ℝ}
    (hv : IsConjugateHeatOn g a b v) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, f x * v s x ∂riemannianVolumeMeasure I M (g s))
      (-∫ x, laplacian (LeviCivita (g t)) (g t) f x * v t x ∂riemannianVolumeMeasure I M (g t))
      t := by
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun q : ℝ × M => f q.2)
      (Ioo a b ×ˢ univ) :=
    ((hf.of_le (by simp)).comp contMDiff_snd).contMDiffOn
  have h := RicciFlow.Analysis.Heat.Evolving.hasDerivAt_integral_mul_of_isConjugateHeatOn
    (u := fun _ x => f x) hab hg hfc hu (fun _ _ => hf)
    (fun _ _ x hx => image_eq_zero_of_notMem_tsupport hx) hv ht
  refine h.congr_deriv ?_
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [DifferentialGeometry.Analysis.Parabolic.heatOperator, deriv_const', zero_sub,
    neg_mul]

end Family

end RicciFlow.Analysis.Heat.BlowUp

end
