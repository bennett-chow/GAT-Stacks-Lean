/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartIntegralFloor
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartCompactVolume

/-! # Pointwise vanishing of a smooth limit of actual weighted errors

Truncate the pointwise-convergent errors at one and use dominated convergence
of the moving Riemannian volume integrals on a compact neighborhood. The
distinguished probabilities have a uniform positive density there. A nonzero
continuous limit would contradict vanishing of the original weighted errors.
-/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow.SmoothConvergence
universe u v
attribute [local instance] borelOf borelSpace_borelOf
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
variable {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- A pointwise convergent nonnegative defect has zero limit on the
whole chart slice as soon as its original conjugate-kernel integrals tend to
zero. The chart images and source measures are supplied by the correspondence. -/
theorem ConvergenceChart.eq_zero_of_weighted_error_tendsto_zero (hS : Setting P C J H)
    (K : ConvergenceChart P C J) {t : ℝ} (ht : t ∈ interior K.lim.times)
    (e : ∀ n : ℕ, (P (some n)).flow.SpaceTime → ℝ) (f : K.lim.Carrier → ℝ)
    (hf : Continuous f) (hnon : ∀ x, 0 ≤ f x)
    (he : ∀ n (htₙ : t ∈ (P (some n)).times),
      Measurable (fun x : (P (some n)).flow.Slice ⟨t,htₙ⟩ => e n ⟨⟨t,htₙ⟩,x⟩))
    (hconv : ∀ x, Tendsto (fun n => pullFun (K.chart n) (K.toCarrier n) (e n) (t,x))
      atTop (𝓝 (f x)))
    (err : ℕ → ℝ≥0∞) (herr : Tendsto err atTop (𝓝 0))
    (hmass : ∀ᶠ n in atTop, ∀ htₙ : t ∈ (P (some n)).times,
      ∫⁻ x, ENNReal.ofReal (e n ⟨⟨t,htₙ⟩,x⟩)
        ∂((P (some n)).conjugate.probability ⟨t,htₙ⟩).toMeasure ≤ err n) :
    ∀ p, f p = 0 := by
  intro p
  apply (hnon p).antisymm'
  by_contra! hp
  let a := f p / 4
  have ha : 0 < a := div_pos hp (by norm_num)
  have hU : IsOpen {x | 2*a < f x} := isOpen_lt continuous_const hf
  let : LocallyCompactSpace K.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  obtain ⟨L,hL,hpL,hLU⟩ := exists_compact_subset hU (x := p) (by
    change 2 * (f p / 4) < f p
    linarith)
  let μ := riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier (K.lim.metric t)
  let := riemannianVolumeMeasure_isOpenPosMeasure (K.lim.metric t)
  have hvol : 0 < μ L := μ.measure_pos_of_mem_nhds (mem_interior_iff_mem_nhds.mp hpL)
  let F₀ := fun x => min (ENNReal.ofReal (f x)) 1
  let Eₙ := fun n (x : (K.chart n).Carrier) =>
    min (ENNReal.ofReal (pullFun (K.chart n) id (e n) (t,x))) 1
  obtain ⟨c,hc,hint⟩ := K.exists_eventual_unweighted_integral_bound hS ht hL
  have htφ : ∀ᶠ n in atTop, t ∈ interior (K.chart n).times :=
    K.eventually_embedding.mono fun _ hn => interior_mono hn.1 ht
  have hmeas : ∀ᶠ n in atTop, Measurable (Eₙ n) := by
    filter_upwards [htφ] with n hn
    let φ := K.chart n
    have htime := interior_subset hn
    have hnhds := mem_interior_iff_mem_nhds.mp hn
    obtain ⟨a',b',hab,hwin⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
    obtain ⟨s,has,hst⟩ := exists_between hab.1
    have hs := φ.times_subset (hwin ⟨has,hst.trans hab.2⟩)
    have hacc := isLeftAccumulationTime_of_ordConnected (hS.ordConnected_times (some n))
      ⟨t,φ.times_subset htime⟩ ⟨⟨s,hs⟩,hst⟩
    have h := (he n (φ.times_subset htime)).comp (φ.measurableEmbedding_slice htime hacc).measurable
    simpa only [Eₙ,SmoothConvergence.pullFun,dite_eq_left htime,id_eq,
      Function.comp_apply,RegularChart.toSpaceTime,φ] using
      (ENNReal.measurable_ofReal.comp h).min (measurable_const (a := (1 : ℝ≥0∞)))
  have hconvI := K.tendsto_setLIntegral_compact_image (interior_subset ht) hL Eₙ F₀ hmeas
    (Eventually.of_forall fun _ _ _ => min_le_right _ _) (fun x _ =>
      ((ENNReal.continuous_ofReal.tendsto _).comp (hconv x)).min tendsto_const_nhds)
  let I₀ := ∫⁻ x in L, F₀ x ∂μ
  have hI : 0 < I₀ := by
    have hμ : min (ENNReal.ofReal a) 1 * μ L = ∫⁻ _ in L, min (ENNReal.ofReal a) 1 ∂μ := by
      rw [lintegral_const,Measure.restrict_apply_univ]
    apply (ENNReal.mul_pos (lt_min (ENNReal.ofReal_pos.mpr ha) zero_lt_one).ne' hvol.ne').trans_le
    rw [hμ]
    apply lintegral_mono_ae ((ae_restrict_mem hL.measurableSet).mono ?_)
    intro x hx
    exact min_le_min (ENNReal.ofReal_le_ofReal (by
      have := hLU hx
      change 2*a < f x at this
      linarith))
      le_rfl
  obtain ⟨v,hv,hvI⟩ := exists_between hI
  have hb := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hv.ne'
  suffices h : ∀ᶠ _n : ℕ in atTop, False from h.exists.elim fun _ hbad => hbad
  filter_upwards [hint, hconvI.eventually_const_lt hvI, hmass, herr.eventually_lt_const hb]
      with n hi hvn hmn hsmall
  obtain ⟨htn,hi⟩ := hi
  let φ := K.chart n
  let u : (P (some n)).flow.Slice ⟨t,φ.times_subset htn⟩ → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (e n ⟨⟨t,φ.times_subset htn⟩,x⟩)
  have hu := hi u (ENNReal.measurable_ofReal.comp (he n _))
  have hmono : ∫⁻ x in K.toCarrier n '' L, Eₙ n x
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) ≤
      ∫⁻ x in K.toCarrier n '' L, u (φ.slice ⟨t,htn⟩ x)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
    apply lintegral_mono
    intro x
    simpa only [Eₙ, SmoothConvergence.pullFun, dite_eq_left htn, id_eq, u,
      RegularChart.toSpaceTime] using
      (min_le_left (u (φ.slice ⟨t,htn⟩ x)) 1)
  exact (not_le_of_gt hsmall)
    ((mul_le_mul_right (hvn.le.trans hmono) _).trans (hu.trans (hmn (φ.times_subset htn))))

end Bamler.MetricFlow.SmoothConvergence
