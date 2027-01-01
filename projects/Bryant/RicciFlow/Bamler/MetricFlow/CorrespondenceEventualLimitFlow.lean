/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceEventualKernelLimit
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelGaussian
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelComposition
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelIdentity
import RicciFlow.Bamler.MetricFlow.Pair
/-! # Actual metric flow limits on eventually embedded time domains -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
/-- Construct an actual whole metric flow from distinguished probability limits
at eventually embedded times and pairwise-retained Cauchy control. Derive all
kernel laws, including the full Gaussian law, on one simultaneous support
family. The distinguished flow has full support and exact ambient images;
every actual terminal point approximation along every valid tail converges. -/
theorem exists_limit_flow_of_eventual_probability_limits
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (hA : ∀ t : A, ∀ᶠ n in atTop, (t : ℝ) ∈ C.times n)
    (hc : ∀ s t : A, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.fDistanceWithin i j (μ i) (μ j) ({(s : ℝ), (t : ℝ)} : Set ℝ) ≤ ENNReal.ofReal ε)
    (σ : ∀ t : A, ProbabilityMeasure (C.Space t))
    (hσ : ∀ (t : A) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)),
      Tendsto (fun n => wassersteinOnePrimal
      (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩).map
        (C.embedding (n + N) ⟨t, htN n⟩)) (σ t)) atTop (𝓝 0)) :
    ∃ (G : MetricFlow.{v} A) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space t),
      (∀ t, Isometry (e t)) ∧
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      (∀ t, (ν.probability t).map (e t) = σ t) ∧
      ∀ (s t : A) (hst : s ≤ t) (N : ℕ)
        (hsN : ∀ n, (s : ℝ) ∈ C.times (n + N))
        (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) (x : G.Slice t)
        (xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩),
        Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (e t x)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F (n + N)).kernelProbability ⟨s, C.subset_domain (n + N) (hsN n)⟩
            ⟨t, C.subset_domain (n + N) (htN n)⟩ hst (xn n)).map
              (C.embedding (n + N) ⟨s, hsN n⟩))
          ((G.kernelProbability s t hst x).map (e s))) atTop (𝓝 0) := by
  let S (t : A) : Type v := (σ t : Measure (C.Space t)).support
  let : ∀ (N : ℕ) (t : A), SeparableSpace ((C.reindex (fun n => n + N)).Space t) :=
    fun _ t => inferInstanceAs (SeparableSpace (C.Space t))
  have hweak (t : A) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) :
      Tendsto (fun n => ((μ (n + N)).probability
        ⟨t, C.subset_domain (n + N) (htN n)⟩).map
          (C.embedding (n + N) ⟨t, htN n⟩)) atTop (𝓝 (σ t)) :=
    tendsto_of_wassersteinOnePrimal_tendsto_zero (X := C.Space t) (hσ t N htN)
  have happ (t : A) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N))
      (x : S t) : ∃ xn : ∀ n,
      (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩,
      Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) :=
    exists_tendsto_points_of_mem_support_map_limit
      (fun n => (μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩)
      (fun n => C.embedding (n + N) ⟨t, htN n⟩)
      (fun n => C.measurable_embedding (n + N) ⟨t, htN n⟩)
      (hweak t N htN) x.property
  have hex (s t : A) (hst : s ≤ t) :=
    C.exists_limit_kernel_between_supports_of_eventual_embeddings μ s t
      (hA s) (hA t) hst (by simp : (s : ℝ) ∈ ({(s : ℝ), (t : ℝ)} : Set ℝ))
      (by simp : (t : ℝ) ∈ ({(s : ℝ), (t : ℝ)} : Set ℝ)) (hc s t) (hσ t) (hweak s)
  choose κ hκ hκL hrepro hlim using hex
  let : ∀ s t hst, IsMarkovKernel (κ s t hst) := hκ
  have hrow (s t : A) (hst : s ≤ t) (N : ℕ)
      (hsN : ∀ n, (s : ℝ) ∈ C.times (n + N))
      (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) (x : S t) :
      ∃ xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩,
      Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) ∧
      Tendsto (fun n => ((F (n + N)).kernelProbability
        ⟨s, C.subset_domain (n + N) (hsN n)⟩
        ⟨t, C.subset_domain (n + N) (htN n)⟩ hst (xn n)).map
          (C.embedding (n + N) ⟨s, hsN n⟩)) atTop
            (𝓝 ((κ s t hst x).toProbabilityMeasure.map Subtype.val)) := by
    obtain ⟨xn, hxn⟩ := happ t N htN x
    exact ⟨xn, hxn, tendsto_of_wassersteinOnePrimal_tendsto_zero
      (X := C.Space s) (hlim s t hst N hsN htN x xn hxn)⟩
  have hid (t : A) : κ t t le_rfl = Kernel.id := by
    let : IsMarkovKernel (κ t t le_rfl) := hκ t t le_rfl
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hA t)
    have htN (n : ℕ) : (t : ℝ) ∈ C.times (n + N) := hN _ (by omega)
    exact (C.reindex (fun n => n + N)).kernel_eq_id_of_equal_time_limits
      (Y := S t) t htN Subtype.val
      (show MeasurableEmbedding (Subtype.val : S t → C.Space t) from
        MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet)
      (κ t t le_rfl) (hrow t t le_rfl N htN htN)
  have hcomp (r s t : A) (hrs : r ≤ s) (hst : s ≤ t) :
      κ r s hrs ∘ₖ κ s t hst = κ r t (hrs.trans hst) := by
    let : IsMarkovKernel (κ r s hrs) := hκ r s hrs
    let : IsMarkovKernel (κ s t hst) := hκ s t hst
    let : IsMarkovKernel (κ r t (hrs.trans hst)) := hκ r t (hrs.trans hst)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hA r).and ((hA s).and (hA t)))
    have hrN (n : ℕ) : (r : ℝ) ∈ C.times (n + N) := (hN _ (by omega)).1
    have hsN (n : ℕ) : (s : ℝ) ∈ C.times (n + N) := (hN _ (by omega)).2.1
    have htN (n : ℕ) : (t : ℝ) ∈ C.times (n + N) := (hN _ (by omega)).2.2
    apply (C.reindex (fun n => n + N)).kernel_comp_of_varying_limits
      (X := S r) (Y := S s) (U := S t) r s t hrN hsN htN hrs hst
      Subtype.val (show MeasurableEmbedding (Subtype.val : S r → C.Space r) from
        MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet)
      Subtype.val isometry_subtype_coe (κ r s hrs) (κ s t hst) (κ r t (hrs.trans hst))
      (hrow r s hrs N hrN hsN)
    intro x
    obtain ⟨xn, hxn⟩ := happ t N htN x
    exact ⟨xn, hlim s t hst N hsN htN x xn hxn,
      tendsto_of_wassersteinOnePrimal_tendsto_zero (X := C.Space r)
        (hlim r t (hrs.trans hst) N hrN htN x xn hxn)⟩
  have hgauss : RestrictedGaussianLaw (I := A) (Slice := S) κ := by
    intro s t hst τ hτ φ hφ
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hA s).and (hA t))
    have hsN (n : ℕ) : (s : ℝ) ∈ C.times (n + N) := (hN _ (by omega)).1
    have htN (n : ℕ) : (t : ℝ) ∈ C.times (n + N) := (hN _ (by omega)).2
    exact (C.reindex (fun n => n + N)).restrictedGaussianLaw_of_varying_kernel_limits
      (X := S s) (Y := S t) s t
      hsN htN hst Subtype.val isometry_subtype_coe Subtype.val isometry_subtype_coe
      (κ s t hst.le) (hrow s t hst.le N hsN htN) τ hτ φ hφ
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

/-- Construct an actual limiting metric flow and full-support conjugate probability
flow from eventual embeddings and Cauchy control retaining each pair of times.
No limiting probabilities or kernels are assumed. Every valid tail has
distinguished and all-point backward-row transport convergence in the SAME
ambient slices. Within-correspondence convergence is not asserted here. -/
theorem exists_limit_flow_of_cauchy_at_eventually_embedded_times
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (hA : ∀ t : A, ∀ᶠ n in atTop, (t : ℝ) ∈ C.times n)
    (hc : ∀ s t : A, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.fDistanceWithin i j (μ i) (μ j) ({(s : ℝ), (t : ℝ)} : Set ℝ) ≤ ENNReal.ofReal ε)
 :
    ∃ (G : MetricFlow.{v} A) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space t),
      (∀ t, Isometry (e t)) ∧
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      (∀ (t : A) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)),
        Tendsto (fun n => wassersteinOnePrimal
          (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩).map
            (C.embedding (n + N) ⟨t, htN n⟩)) ((ν.probability t).map (e t))) atTop (𝓝 0)) ∧
      ∀ (s t : A) (hst : s ≤ t) (N : ℕ)
        (hsN : ∀ n, (s : ℝ) ∈ C.times (n + N))
        (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) (x : G.Slice t)
        (xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩),
        Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (e t x)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F (n + N)).kernelProbability ⟨s, C.subset_domain (n + N) (hsN n)⟩
            ⟨t, C.subset_domain (n + N) (htN n)⟩ hst (xn n)).map
              (C.embedding (n + N) ⟨s, hsN n⟩))
          ((G.kernelProbability s t hst x).map (e s))) atTop (𝓝 0) := by
  have hex (t : A) := C.exists_probability_limit_of_eventually_embedded μ t
    (hA t) (by simp : (t : ℝ) ∈ ({(t : ℝ), (t : ℝ)} : Set ℝ)) (hc t t)
  choose σ hp using hex
  have hσ (t : A) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) := (hp t N htN).2
  obtain ⟨G, ν, e, he, hfull, hmap, hlim⟩ :=
    C.exists_limit_flow_of_eventual_probability_limits μ hA hc σ hσ
  refine ⟨G, ν, e, he, hfull, ?_, hlim⟩
  intro t N htN
  exact (hσ t N htN).congr (fun n => congrArg
    (fun q : ProbabilityMeasure (C.Space t) => wassersteinOnePrimal
      (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩).map
        (C.embedding (n + N) ⟨t, htN n⟩)) q) (hmap t).symm)
end Bamler.MetricFlow.Correspondence
