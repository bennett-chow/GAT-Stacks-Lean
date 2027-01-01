/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledControlSmooth
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartFormula
import RicciFlow.Analysis.Heat.ParabolicInteriorVariableFamily
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalCoefficientRegularity

/-! # The chart Gram form along the blow-up charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325, step A1. Write `e = extChartAt (𝓡 m) p` and `b = chartModelBasis`. For a metric
family `g` smooth on `[c, d]`:

* `blowupGram g p (s, x, u, u') = ∑_ij G_ij(s, x) b^*_i(u) b^*_j(u')`, `G_ij = chartGramOnE`,
  is jointly smooth on `(c, d) × e.target × ℝ^m × ℝ^m` (`contDiffOn_blowupGram`);
* it is the pulled back metric `(e⁻¹)^* g(s)` on the chart target
  (`pullbackMetricCoefficients_extChartAt_symm_eq_blowupGram`);
* for the blow-up chart `Φ_τ y = e⁻¹(e p + √τ L⁻¹ y)`,
  `τ⁻¹ Φ_τ^* g(s)(y)(u, u') = blowupGram g p (s, e p + √τ L⁻¹ y, L⁻¹ u, L⁻¹ u')`
  (`blowupChart_pullback_eq`);
* at the centre, `blowupGram g p (t, e p, L⁻¹ v, L⁻¹ v) = ‖v‖²` when `‖L w‖² = g_t(p)(w, w)`
  (`blowupGram_centre`);
* the chart expression of `tr ∂_t g` is jointly smooth (`contDiffOn_traceTimeDeriv_chart`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis chartGramMatrix)
open DifferentialGeometry.Geometry.Operator (chartGramOnE)
open scoped Topology Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

open ChartFormula

section Gram

variable {m : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]

/-- Expansion of a bilinear form in the chart model basis. -/
theorem bilin_expand_chartModelBasis
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (u u' : EuclideanSpace ℝ (Fin m)) :
    B u u' = ∑ i, ∑ j, (chartModelBasis (EuclideanSpace ℝ (Fin m))).repr u i *
      (chartModelBasis (EuclideanSpace ℝ (Fin m))).repr u' j *
      B (chartModelBasis (EuclideanSpace ℝ (Fin m)) i)
        (chartModelBasis (EuclideanSpace ℝ (Fin m)) j) := by
  set b := chartModelBasis (EuclideanSpace ℝ (Fin m))
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr u']
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The chart Gram form as a function of time, chart point and two vectors.** -/
def blowupGram (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (p : M)
    (q : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    ℝ :=
  ∑ i, ∑ j, (chartModelBasis (EuclideanSpace ℝ (Fin m))).repr q.2.2.1 i *
    (chartModelBasis (EuclideanSpace ℝ (Fin m))).repr q.2.2.2 j *
    chartGramOnE (g q.1) p i j q.2.1

/-- The chart Gram entries are jointly smooth on `(c, d) × e.target`. -/
theorem contDiffOn_chartGramOnE_family {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ}
    {hcd : c ≤ d} (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) (p : M)
    (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin m) => chartGramOnE (g q.1) p i j q.2)
      (Ioo c d ×ˢ (extChartAt (𝓡 m) p).target) :=
  DifferentialGeometry.Geometry.Curvature.chartGramOnE_joint_contDiffOn g (Ioo c d)
    (fun q hq => (hsm.metricCLMSmoothAt (t := q.1) (x := q.2)
      (Ioo_mem_nhds hq.1.1 hq.1.2)).contMDiffWithinAt) p i j

/-- A coordinate of the chart model basis is a smooth function. -/
theorem contDiff_repr_chartModelBasis (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin m) =>
      (chartModelBasis (EuclideanSpace ℝ (Fin m))).repr u i :=
  (LinearMap.toContinuousLinearMap
    ((chartModelBasis (EuclideanSpace ℝ (Fin m))).coord i)).contDiff

/-- **Joint smoothness of the chart Gram form.** -/
theorem contDiffOn_blowupGram {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ}
    {hcd : c ≤ d} (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) (p : M) :
    ContDiffOn ℝ ∞ (blowupGram g p)
      (Ioo c d ×ˢ ((extChartAt (𝓡 m) p).target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin m))))) := by
  unfold blowupGram
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  refine (((contDiff_repr_chartModelBasis i).comp_contDiffOn ?_).mul
    ((contDiff_repr_chartModelBasis j).comp_contDiffOn ?_)).mul ?_
  · exact (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  · exact (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  · have h := contDiffOn_chartGramOnE_family hsm p i j
    refine h.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn ?_
    exact fun q hq => ⟨hq.1, hq.2.1⟩

/-- **The chart Gram form is the pulled back metric on the chart target.** -/
theorem pullbackMetricCoefficients_extChartAt_symm_eq_blowupGram
    (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (p : M) (s : ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ (extChartAt (𝓡 m) p).target) (u u' : EuclideanSpace ℝ (Fin m)) :
    pullbackMetricCoefficients (g s) (extChartAt (𝓡 m) p).symm x u u' =
      blowupGram g p (s, x, u, u') := by
  rw [bilin_expand_chartModelBasis, blowupGram]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [chartGramOnE_eq (g s) p hx i j]

omit [IsManifold (𝓡 m) ∞ M] in
/-- The affine part of the blow-up chart. -/
theorem hasFDerivAt_blowupAffine (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (τ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) =>
        extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm z)
      (Real.sqrt τ • (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) y := by
  have h := ((L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).hasFDerivAt
    (x := y)).const_smul (Real.sqrt τ)
  exact h.const_add _

/-- **The blow-up chart pulls back `g(s)` to the rescaled chart Gram form.** -/
theorem blowupChart_pullback_eq (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : 0 < τ)
    (s : ℝ) {y : EuclideanSpace ℝ (Fin m)}
    (hy : extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y ∈ (extChartAt (𝓡 m) p).target)
    (u u' : EuclideanSpace ℝ (Fin m)) :
    τ⁻¹ * pullbackMetricCoefficients (g s) (blowupChart p L τ) y u u' =
      blowupGram g p (s, extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y, L.symm u, L.symm u') := by
  set e := extChartAt (𝓡 m) p with he
  set A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z => e p + Real.sqrt τ • L.symm z with hA
  have hAd := hasFDerivAt_blowupAffine p L τ y
  have hsymm : MDifferentiableAt (𝓡 m) (𝓡 m) e.symm (A y) :=
    (mdifferentiableWithinAt_extChartAt_symm hy).mdifferentiableAt (by simp)
  have hAm : MDifferentiableAt (𝓡 m) (𝓡 m) A y :=
    hAd.differentiableAt.mdifferentiableAt
  have hcomp : blowupChart p L τ = e.symm ∘ A := rfl
  have hder : mfderiv (𝓡 m) (𝓡 m) (blowupChart p L τ) y =
      (mfderiv (𝓡 m) (𝓡 m) e.symm (A y)).comp
        (Real.sqrt τ • (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) := by
    rw [hcomp, mfderiv_comp y hsymm hAm, mfderiv_eq_fderiv, hAd.fderiv]
    rfl
  have hpb := pullbackMetricCoefficients_extChartAt_symm_eq_blowupGram g p s hy
    (L.symm u) (L.symm u')
  have hP : pullbackMetricCoefficients (g s) (blowupChart p L τ) y u u' =
      pullbackMetricCoefficients (g s) e.symm (A y) (Real.sqrt τ • L.symm u)
        (Real.sqrt τ • L.symm u') := by
    simp only [pullbackMetricCoefficients_apply]
    rw [hder]
    rfl
  rw [hP]
  simp only [map_smul, smul_eq_mul, smul_apply]
  rw [hpb, ← mul_assoc, ← mul_assoc, mul_assoc τ⁻¹, Real.mul_self_sqrt hτ.le,
    inv_mul_cancel₀ hτ.ne', one_mul]

/-- At the centre of the chart the inverse chart has identity derivative. -/
theorem mfderiv_extChartAt_symm_centre (p : M) :
    mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) p).symm (extChartAt (𝓡 m) p p) =
      ContinuousLinearMap.id ℝ _ :=
  mfderiv_extChartAt_symm_self p

/-- **The chart Gram form at the centre is Euclidean in the `L`-coordinates.** -/
theorem blowupGram_centre (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (p : M) (t : ℝ)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = (g t).inner p w w)
    (v : EuclideanSpace ℝ (Fin m)) :
    blowupGram g p (t, extChartAt (𝓡 m) p p, L.symm v, L.symm v) = ‖v‖ ^ 2 := by
  rw [← pullbackMetricCoefficients_extChartAt_symm_eq_blowupGram g p t
    (mem_extChartAt_target p), pullbackMetricCoefficients_apply,
    mfderiv_extChartAt_symm_centre, extChartAt_to_inv]
  have h := hL (L.symm v)
  rw [L.apply_symm_apply] at h
  exact h.symm

/-- **The chart expression of `tr ∂_t g` is jointly smooth.** -/
theorem contDiffOn_traceTimeDeriv_chart {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ}
    {hcd : c ≤ d} (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) (p : M) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
      traceTimeDerivMetric (𝓡 m) g q.1 ((extChartAt (𝓡 m) p).symm q.2))
      (Ioo c d ×ˢ (extChartAt (𝓡 m) p).target) := by
  let G : MetricConnectionFamilyOn (I := 𝓡 m) (M := M) (RealTimeInterval.closed c d hcd) :=
    { metric := g
      connection := fun t => Connection.leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t =>
        Connection.leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  have hint : interior (extChartAt (𝓡 m) p).target = (extChartAt (𝓡 m) p).target :=
    (isOpen_extChartAt_target p).interior_eq
  have h := MetricExtension.traceTimeDerivMetric_comp_chartInverse_contDiffOn (G := G) hsm
    (J := Ioo c d) subset_rfl p
    (Ω := toEuclidean '' interior (extChartAt (𝓡 m) p).target) subset_rfl
  have hc := h.comp (s := Ioo c d ×ˢ (extChartAt (𝓡 m) p).target) (contDiff_fst.prodMk
    ((toEuclidean : EuclideanSpace ℝ (Fin m) ≃L[ℝ] _).contDiff.comp contDiff_snd)).contDiffOn
    (fun q hq => ⟨hq.1, q.2, by rw [hint]; exact hq.2, rfl⟩)
  refine hc.congr fun q _ => ?_
  simp [G]

end Gram

end RicciFlow.Bamler.Structure
