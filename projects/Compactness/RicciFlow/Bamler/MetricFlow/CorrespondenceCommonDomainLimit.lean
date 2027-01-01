/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceSupportKernel
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelGaussian
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelComposition
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelIdentity
import RicciFlow.Bamler.MetricFlow.Pair
import RicciFlow.Bamler.MetricFlow.CorrespondenceRetainedSliceBound
import RicciFlow.MeasureTheory.WassersteinOne.CauchyConvergence
/-! # Actual limiting metric flows on a common fully embedded time domain -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
/-- Construct a whole metric flow from actual distinguished probability limits
on one common fully embedded time domain. The kernels, identity, reproduction,
composition and FULL Gaussian law are derived. The distinguished probability
has full support, its ambient image is exactly the supplied limit, and every
actual terminal point approximation has backward rows converging in transport.
The constructed flow lives in the ambient universe. -/
theorem exists_limit_flow_of_probability_limits
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (hA : ∀ n, A ⊆ C.times n) (hAJ : A ⊆ J)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.fDistanceWithin i j (μ i) (μ j) J ≤ ENNReal.ofReal ε)
    (σ : ∀ t : A, ProbabilityMeasure (C.Space t))
    (hσ : ∀ t : A, Tendsto (fun n => wassersteinOnePrimal
      (((μ n).probability ⟨t, C.subset_domain n (hA n t.property)⟩).map
        (C.embedding n ⟨t, hA n t.property⟩)) (σ t)) atTop (𝓝 0)) :
    ∃ (G : MetricFlow.{v} A) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space t),
      (∀ t, Isometry (e t)) ∧
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      (∀ t, (ν.probability t).map (e t) = σ t) ∧
      ∀ (s t : A) (hst : s ≤ t) (x : G.Slice t)
        (xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (hA n t.property)⟩),
        Tendsto (fun n => C.embedding n ⟨t, hA n t.property⟩ (xn n)) atTop (𝓝 (e t x)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F n).kernelProbability ⟨s, C.subset_domain n (hA n s.property)⟩
            ⟨t, C.subset_domain n (hA n t.property)⟩ hst (xn n)).map
              (C.embedding n ⟨s, hA n s.property⟩))
          ((G.kernelProbability s t hst x).map (e s))) atTop (𝓝 0) := by
  let S (t : A) : Type v := (σ t : Measure (C.Space t)).support
  have hweak (t : A) : Tendsto (fun n =>
      ((μ n).probability ⟨t, C.subset_domain n (hA n t.property)⟩).map
        (C.embedding n ⟨t, hA n t.property⟩)) atTop (𝓝 (σ t)) :=
    tendsto_of_wassersteinOnePrimal_tendsto_zero (X := C.Space t) (hσ t)
  have happ (t : A) (x : S t) : ∃ xn : ∀ n,
      (F n).Slice ⟨t, C.subset_domain n (hA n t.property)⟩,
      Tendsto (fun n => C.embedding n ⟨t, hA n t.property⟩ (xn n)) atTop (𝓝 (x : C.Space t)) :=
    exists_tendsto_points_of_mem_support_map_limit
      (fun n => (μ n).probability ⟨t, C.subset_domain n (hA n t.property)⟩)
      (fun n => C.embedding n ⟨t, hA n t.property⟩)
      (fun n => C.measurable_embedding n ⟨t, hA n t.property⟩)
      (hweak t) x.property
  have hex (s t : A) (hst : s ≤ t) := C.exists_limit_kernel_between_supports μ s t
    (fun n => hA n s.property) (fun n => hA n t.property) hst
    (hAJ s.property) (hAJ t.property) hc (hσ t)
    (hweak s)
  choose κ hκ hκL hrepro hlim using hex
  let : ∀ s t hst, IsMarkovKernel (κ s t hst) := hκ
  have hrow (s t : A) (hst : s ≤ t) (x : S t) :
      ∃ xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (hA n t.property)⟩,
      Tendsto (fun n => C.embedding n ⟨t, hA n t.property⟩ (xn n)) atTop (𝓝 (x : C.Space t)) ∧
      Tendsto (fun n => ((F n).kernelProbability
        ⟨s, C.subset_domain n (hA n s.property)⟩
        ⟨t, C.subset_domain n (hA n t.property)⟩ hst (xn n)).map
          (C.embedding n ⟨s, hA n s.property⟩)) atTop
            (𝓝 ((κ s t hst x).toProbabilityMeasure.map Subtype.val)) := by
    obtain ⟨xn, hxn⟩ := happ t x
    exact ⟨xn, hxn, tendsto_of_wassersteinOnePrimal_tendsto_zero
      (X := C.Space s) (hlim s t hst x xn hxn)⟩
  have hid (t : A) : κ t t le_rfl = Kernel.id :=
    C.kernel_eq_id_of_equal_time_limits t (fun n => hA n t.property) Subtype.val
      (MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet)
      (κ t t le_rfl) (hrow t t le_rfl)
  have hcomp (r s t : A) (hrs : r ≤ s) (hst : s ≤ t) :
      κ r s hrs ∘ₖ κ s t hst = κ r t (hrs.trans hst) := by
    apply C.kernel_comp_of_varying_limits r s t (fun n => hA n r.property)
      (fun n => hA n s.property) (fun n => hA n t.property) hrs hst
      Subtype.val (MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet)
      Subtype.val isometry_subtype_coe (κ r s hrs) (κ s t hst) (κ r t (hrs.trans hst))
      (hrow r s hrs)
    intro x
    obtain ⟨xn, hxn⟩ := happ t x
    exact ⟨xn, hlim s t hst x xn hxn, tendsto_of_wassersteinOnePrimal_tendsto_zero
      (X := C.Space r) (hlim r t (hrs.trans hst) x xn hxn)⟩
  have hgauss : RestrictedGaussianLaw (I := A) (Slice := S) κ := by
    intro s t hst τ hτ φ hφ
    exact C.restrictedGaussianLaw_of_varying_kernel_limits s t
      (fun n => hA n s.property) (fun n => hA n t.property) hst
      Subtype.val isometry_subtype_coe Subtype.val isometry_subtype_coe (κ s t hst.le)
      (hrow s t hst.le) τ hτ φ hφ
  let G : MetricFlow.{v} A := MetricFlow.ofRestrictedGaussianLaw S κ hid hcomp hgauss
  let ν : G.ConjugateHeatFlow := {
    probability := fun t => (σ t).onSupport
    reproduction := fun s t hst => (hrepro s t hst).symm }
  refine ⟨G, ν, fun _ => Subtype.val, fun _ => isometry_subtype_coe, ?_, ?_, ?_⟩
  · intro t
    exact (show ((σ t).onSupport : Measure (σ t : Measure (C.Space t)).support).support =
      univ from Measure.support_eq_univ)
  · intro t
    exact (σ t).onSupport_map_subtype
  · exact hlim

/-- Within-correspondence Cauchy control on a common fully embedded retained domain
constructs an ACTUAL limiting metric flow and full-support conjugate probability
flow in the same ambient slices, with distinguished and all-point backward-row
transport convergence. No limiting probabilities or kernels are assumed. This
is the common-domain dependency of journal5.19; within-correspondence convergence
and the eventual conull-domain construction are not asserted here. -/
theorem exists_limit_flow_of_cauchy_on_common_domain
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (hA : ∀ n, A ⊆ C.times n) (hAJ : A ⊆ J)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.fDistanceWithin i j (μ i) (μ j) J ≤ ENNReal.ofReal ε) :
    ∃ (G : MetricFlow.{v} A) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space t),
      (∀ t, Isometry (e t)) ∧
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      (∀ t : A, Tendsto (fun n => wassersteinOnePrimal
        (((μ n).probability ⟨t, C.subset_domain n (hA n t.property)⟩).map
          (C.embedding n ⟨t, hA n t.property⟩)) ((ν.probability t).map (e t))) atTop (𝓝 0)) ∧
      ∀ (s t : A) (hst : s ≤ t) (x : G.Slice t)
        (xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (hA n t.property)⟩),
        Tendsto (fun n => C.embedding n ⟨t, hA n t.property⟩ (xn n)) atTop (𝓝 (e t x)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F n).kernelProbability ⟨s, C.subset_domain n (hA n s.property)⟩
            ⟨t, C.subset_domain n (hA n t.property)⟩ hst (xn n)).map
              (C.embedding n ⟨s, hA n s.property⟩))
          ((G.kernelProbability s t hst x).map (e s))) atTop (𝓝 0) := by
  have hcSlice (t : A) : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      wassersteinOnePrimal
        (((μ m).probability ⟨t, C.subset_domain m (hA m t.property)⟩).map
          (C.embedding m ⟨t, hA m t.property⟩))
        (((μ n).probability ⟨t, C.subset_domain n (hA n t.property)⟩).map
          (C.embedding n ⟨t, hA n t.property⟩)) < ε := by
    intro ε hε
    obtain ⟨η, hη, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    have hηR : 0 < (η : ℝ) := by exact_mod_cast hη
    obtain ⟨N, hN⟩ := hc η hηR
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlow := C.wassersteinOnePrimal_le_fDistanceWithin_of_retained m n (μ m) (μ n)
      ⟨t, hA m t.property, hA n t.property⟩ (hAJ t.property)
    exact (hlow.trans (hN m hm n hn)).trans_lt (by simpa using hηε)
  have hex (t : A) := exists_tendsto_wassersteinOnePrimal_of_cauchy
    (fun n => ((μ n).probability ⟨t, C.subset_domain n (hA n t.property)⟩).map
      (C.embedding n ⟨t, hA n t.property⟩)) (hcSlice t)
  choose σ hweak hσ using hex
  obtain ⟨G, ν, e, he, hfull, hmap, hlim⟩ :=
    C.exists_limit_flow_of_probability_limits μ hA hAJ hc σ hσ
  refine ⟨G, ν, e, he, hfull, ?_, hlim⟩
  intro t
  exact (hσ t).congr (fun n => congrArg
    (fun q : ProbabilityMeasure (C.Space t) => wassersteinOnePrimal
      (((μ n).probability ⟨t, C.subset_domain n (hA n t.property)⟩).map
        (C.embedding n ⟨t, hA n t.property⟩)) q) (hmap t).symm)
end Bamler.MetricFlow.Correspondence
