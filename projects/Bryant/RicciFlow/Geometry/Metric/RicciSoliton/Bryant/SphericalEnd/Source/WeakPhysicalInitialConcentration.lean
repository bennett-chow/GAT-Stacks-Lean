/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WeakPhysicalConcentration
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WeakPhysicalInitialHeat
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # Concentration up to the physical source's initial time

The squared Riemannian distances converge uniformly in the two spatial
points at the initial face. Weak convergence of the two conjugate rows in
fixed physical coordinates then passes the positive-time variance inequality
to that face. This gives a dimensional bound on the entire original domain.
-/

open Set Filter MeasureTheory Bamler Bamler.SmoothFlow ProbabilityTheory TopologicalSpace
open Manifold DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Manifold ENNReal NNReal
noncomputable section
namespace BryantBlueprint
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩

private theorem tendsto_integral_of_uniform_test {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (hμ : Tendsto μ atTop (𝓝 ν))
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ j, Continuous (f j)) (hg : Continuous g)
    (hfg : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ x, |f j x - g x| < ε) :
    Tendsto (fun j => ∫ x, f j x ∂(μ j : Measure X)) atTop (𝓝 (∫ x, g x ∂(ν : Measure X))) := by
  have hlim := ((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨g,hg⟩ : C(X,ℝ))).tendsto ν).comp hμ
  have hd : Tendsto (fun j => (∫ x, f j x ∂(μ j : Measure X)) - ∫ x, g x ∂(μ j : Measure X))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hfg (ε/2) (half_pos hε)] with j hj
    have hi (φ : X → ℝ) (hc : Continuous φ) : Integrable φ (μ j : Measure X) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Real.dist_0_eq_abs, ← integral_sub (hi _ (hf j)) (hi _ hg)]
    have hb := norm_integral_le_of_norm_le_const (μ := (μ j : Measure X))
      (f := fun x => f j x - g x) (Eventually.of_forall fun x => (hj x).le)
    exact hb.trans_lt (by simpa using half_lt_self hε)
  simpa [Function.comp_def] using hd.add hlim

/-- The actual two kernel rows have variance equal to the squared-distance
integral against their product after passage to physical coordinates. -/
theorem ClosedFlowSource.original_variance_eq_physical_integral (S : ClosedFlowSource.{u})
    (s t : Ico 0 S.endTime) (hst : s ≤ t) (x y : S.Space) :
    metricVariance (S.flow.kernel s t hst (S.coords t x)) (S.flow.kernel s t hst (S.coords t y)) =
      ENNReal.ofReal (∫ p, sqDistAt S.solution.family.metric s p
        ∂((transitionProbabilityIn S.coords s t hst x).prod
          (transitionProbabilityIn S.coords s t hst y) : Measure (S.Space × S.Space))) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace t (S.coords t x)
  let : SecondCountableTopology S.Space := (S.coords s).isEmbedding.secondCountableTopology
  let g := S.solution.family.metric
  have hc := continuous_sqDistAt g (s : ℝ)
  let e := (S.coords s).symm
  let μ := S.flow.kernel s t hst (S.coords t x)
  let ν := S.flow.kernel s t hst (S.coords t y)
  let D := sqDistAt g (s : ℝ)
  change metricVariance μ ν = ENNReal.ofReal (∫ p, D p ∂(μ.map e).prod (ν.map e))
  rw [ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun p => sq_nonneg _)]
  rw [Measure.map_prod_map _ _ e.measurable e.measurable,
    lintegral_map (f := fun p : S.Space × S.Space => ENNReal.ofReal (sqDistAt g s p))
      (ENNReal.continuous_ofReal.comp hc).measurable
      (e.measurable.prodMap e.measurable), lintegral_prod]
  · apply lintegral_congr
    intro z
    apply lintegral_congr
    intro w
    change edist z w ^ 2 = ENNReal.ofReal
      ((riemannianEDistOf (g s) (e z) (e w)).toReal ^ 2)
    have he := S.presentation.distance s (e z) (e w)
    simp only [e, Homeomorph.apply_symm_apply] at he
    simp only [g, e, SolutionOn.family_metric]
    rw [← he, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (edist_ne_top _ _)]
  · exact ((ENNReal.continuous_ofReal.comp hc).measurable.comp
      (e.measurable.prodMap e.measurable)).aemeasurable

/-- The physical source is H₄-concentrated through time zero. -/
theorem ClosedFlowSource.isHConcentrated (S : ClosedFlowSource.{u}) :
    S.flow.IsHConcentrated (bamlerHn 4) := by
  intro a t hat x y
  rcases hat.lt_or_eq with ht | rfl
  swap
  · rw [S.flow.kernel_refl, Kernel.id_apply, Kernel.id_apply, metricVariance_dirac_dirac]
    exact le_self_add
  by_cases ha : 0 < (a : ℝ)
  · exact S.physical_kernel_variance_le a t ha ht x y
  let : PathConnectedSpace S.Space := S.pathConnectedSpace t x
  let : MetrizableSpace S.Space := (S.coords t).isEmbedding.metrizableSpace
  let : SecondCountableTopology S.Space := (S.coords t).isEmbedding.secondCountableTopology
  let g := S.solution.family.metric
  obtain ⟨u,_,hu,hulim⟩ := exists_seq_strictAnti_tendsto' (show (a : ℝ) < t from ht)
  let s (j : ℕ) : Ico 0 S.endTime := ⟨u j, a.2.1.trans (hu j).1.le, (hu j).2.trans t.2.2⟩
  have hst (j : ℕ) : s j < t := (hu j).2
  have hsa (j : ℕ) : a ≤ s j := (hu j).1.le
  let μ (r : Ico 0 S.endTime) (hr : r ≤ t) (w : S.flow.Slice t) :=
    transitionProbabilityIn S.coords r t hr ((S.coords t).symm w)
  have hμ (w : S.flow.Slice t) : Tendsto (fun j => μ (s j) (hst j).le w) atTop (𝓝 (μ a ht.le w)) :=
    S.tendsto_transitionProbabilityIn_earlier a t ht _ s hsa (fun j => (hst j).le) hulim
  have hp := (ProbabilityMeasure.continuous_prod.tendsto (_, _)).comp ((hμ x).prodMk_nhds (hμ y))
  have hdom : Icc (a : ℝ) t ⊆ (RealTimeInterval.closedOpen 0 S.endTime S.positiveTime).carrier :=
    fun _ h => ⟨a.2.1.trans h.1,h.2.trans_lt t.2.2⟩
  have hreg : Ioo (a : ℝ) t ⊆ (RealTimeInterval.closedOpen 0 S.endTime S.positiveTime).regular :=
    fun _ h => ⟨a.2.1.trans_lt h.1,h.2.trans t.2.2⟩
  have hg : MetricFamilySmoothOn (RealTimeInterval.closed a t ht.le) g :=
    (isSolutionOn_timeRestrict (D' := RealTimeInterval.closed a t ht.le)
      S.solves hdom hreg).smoothMetric
  have hi := tendsto_integral_of_uniform_test hp (fun j => continuous_sqDistAt g (s j))
    (continuous_sqDistAt g a) (fun ε hε => by
      have h := hulim.eventually (eventually_abs_sqDistAt_sub_lt ht.le hg
        (left_mem_Icc.mpr ht.le) hε)
      exact h.mono fun j hj => hj ⟨hsa j,(hst j).le⟩)
  have hvar (r : Ico 0 S.endTime) (hr : r ≤ t) := S.original_variance_eq_physical_integral r t hr
    ((S.coords t).symm x) ((S.coords t).symm y)
  simp only [Homeomorph.apply_symm_apply] at hvar
  have hvl : Tendsto (fun j => metricVariance (S.flow.kernel (s j) t (hst j).le x)
      (S.flow.kernel (s j) t (hst j).le y)) atTop
      (𝓝 (metricVariance (S.flow.kernel a t ht.le x) (S.flow.kernel a t ht.le y))) := by
    simp only [hvar]
    exact ENNReal.tendsto_ofReal hi
  apply le_of_tendsto_of_tendsto' hvl
    (tendsto_const_nhds.add (ENNReal.tendsto_ofReal
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hulim))))
  intro j
  exact S.physical_kernel_variance_le (s j) t (a.2.1.trans_lt (hu j).1) (hst j) x y

/-- The dimensional bound applies to the concrete rescaled support-restricted
pairs in the first limit of the definition of a singularity model. -/
theorem ClosedFlowSource.isHConcentrated_rescaledPointedPair (S : ClosedFlowSource.{u})
    (t : Ico 0 S.endTime) (p : S.flow.Slice t) (d : ℝ≥0) [NeZero d] :
    (S.flow.rescaledPointedPair t p d).flow.IsHConcentrated (bamlerHn 4) := by
  apply (MetricFlow.isHConcentrated_parabolicRescale_iff _ d _ _).mpr
  refine MetricFlow.IsHConcentrated.restrict S.flow.supportFlow ?_ inter_subset_left
  intro s u hsu x y
  have hv := (metricVariance_map_isometry (S.flow.supportFlow.kernel s u hsu x)
    (S.flow.supportFlow.kernel s u hsu y) (S.flow.supportFlow_isometry s)).symm
  exact ((hv.trans (congrArg₂ metricVariance
    (S.flow.supportFlow_map_kernel s u hsu x)
    (S.flow.supportFlow_map_kernel s u hsu y))).le).trans
      (S.isHConcentrated s u hsu x.val y.val)

end BryantBlueprint
