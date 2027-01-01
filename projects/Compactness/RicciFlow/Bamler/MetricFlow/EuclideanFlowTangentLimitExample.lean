/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EuclideanFlowTangent
import RicciFlow.Bamler.MetricFlow.TangentFlowLimit

/-!
# Tangent flows of a whole-domain limit of Euclidean flows

A consumer of journal Theorem 6.24 from convergence on the whole limit domain
(`ConvergesWithin.exists_convergesWithinOnCompacts_tangentFlow_of_flow`) with genuine Gaussian
slices: the Euclidean flow of journal Example 3.48 and its tangent flow, the Gaussian soliton
(journal Definition 6.22, `EuclideanFlowTangent`).

The limit pair is the Euclidean flow on `ℝⁿ` over `[-1, 0]`, and every source pair is the
Euclidean flow over `(-1, 0]`. All carry the conjugate heat kernel `μ_s = N(0, 2(1 - s) I)` of the
origin at time `1`; it has full support at every time, so `0` is an actual time of every pair. (The
conjugate heat kernel of a point at time `0` is the point mass at time `0`, which has no full
support, so `0` could not be an actual time.) The correspondence over `(-1, 0]` embeds every
slice by the identity of `ℝⁿ`; the sources miss the closed left endpoint `-1` of the limit
interval. The pairs converge within the correspondence on the WHOLE limit domain (journal
Definition 6.1): the missing time `-1` is null, and every within-distance vanishes by the diagonal
couplings (`gauss_convergesWithin`). All ambient domains are intervals, all flows are
`4n`-concentrated (journal Example 3.48), `0` is an actual time of every pair, and the Gaussian
soliton is a tangent flow of the limit flow at the origin at time `0` along every sequence of
scales tending to infinity. Convergence on compact time-intervals fails
(`not_gauss_convergesWithinOnCompacts`).

Journal Theorem 6.24 applies with exactly these hypotheses (`gauss_tangentFlowLimit`): there are
points of the source slices at `0` converging to the origin within the correspondence on the
compact intervals of the closed hull `[-1, 0)` of the open past, including the intervals reaching
the endpoint `-1` missing from every source, indices `κ k → ∞`, and one complete separable
correspondence over `(-∞, 0]` in which the rescaled pairs of the past of the sources converge to
the Gaussian soliton on compact time-intervals.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace Bamler.MetricFlowPair.EuclideanTangentLimit

open Bamler MetricFlow MetricFlow.Correspondence MetricFlowPair

variable (n : ℕ)

/-- The Gaussian conjugate heat flow `μ_s = N(a, 2(T - s) I)` of the Euclidean flow over times
before `T`: the conjugate heat kernel of the point `a` at time `T` (journal Example 3.48). -/
def gaussianConjugate (I : Set ℝ) (a : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (hI : ∀ s ∈ I, s ≤ T) : (euclideanFlow n I).ConjugateHeatFlow where
  probability s := ⟨gaussianHeatMeasure (E := EuclideanSpace ℝ (Fin n)) (Real.toNNReal (T - s)) a,
    (inferInstance : IsProbabilityMeasure (gaussianHeatMeasure (Real.toNNReal (T - s)) a))⟩
  reproduction s t hst := by
    change gaussianHeatMeasure (Real.toNNReal (T - s)) a = gaussianHeatKernel
      (Real.toNNReal ((t : ℝ) - s)) ∘ₘ gaussianHeatKernel (Real.toNNReal (T - t)) a
    rw [← Kernel.comp_apply, gaussianHeatKernel_comp, gaussianHeatKernel_apply,
      ← Real.toNNReal_add (sub_nonneg.2 hst) (sub_nonneg.2 (hI t t.2))]
    congr 2
    ring

/-- The ambient intervals: `[-1, 0]` for the limit and `(-1, 0]` for every source. -/
def gaussDomain : Option ℕ → Set ℝ
  | none => Icc (-1) 0
  | some _ => Ioc (-1) 0

/-- Every ambient time precedes `1`. -/
theorem lt_one_of_mem_gaussDomain (o : Option ℕ) {s : ℝ} (hs : s ∈ gaussDomain o) : s < 1 := by
  cases o with
  | none => exact hs.2.trans_lt one_pos
  | some _ => exact hs.2.trans_lt one_pos

/-- All ambient domains are intervals. -/
theorem ordConnected_gaussDomain (o : Option ℕ) : (gaussDomain o).OrdConnected := by
  cases o <;> dsimp [gaussDomain] <;> infer_instance

/-- The Euclidean pairs over the ambient intervals, with the conjugate heat kernel
`N(0, 2(1 - s) I)` of the origin at time `1`, defined at every ambient time. -/
def gaussPair (o : Option ℕ) : MetricFlowPair.{0} (gaussDomain o) :=
  ofConjugateHeatFlow (euclideanFlow n (gaussDomain o))
    (gaussianConjugate n (gaussDomain o) 0 1 fun _ hs => (lt_one_of_mem_gaussDomain o hs).le)
    fun s => support_gaussianHeatMeasure
      (Real.toNNReal_pos.mpr (sub_pos.mpr (lt_one_of_mem_gaussDomain o s.2))) 0

/-- The time `0` is an actual time of every pair. -/
theorem zero_mem_gaussPair_times (o : Option ℕ) : (0 : ℝ) ∈ (gaussPair n o).times := by
  cases o <;> norm_num [gaussPair, ofConjugateHeatFlow, gaussDomain]

/-- The flows are `4n`-concentrated (journal Example 3.48). -/
theorem gaussPair_isHConcentrated (o : Option ℕ) :
    (gaussPair n o).flow.IsHConcentrated (4 * n) :=
  euclideanFlow_isHConcentrated n (gaussDomain o) (by push_cast; rfl)

/-- The identity correspondence over `(-1, 0]`, embedding every slice by the identity of `ℝⁿ`. -/
def gaussCorrespondence :
    Correspondence.{0, 0} (fun o => (gaussPair n o).flow) (Ioc (-1) 0) where
  Space _ := EuclideanSpace ℝ (Fin n)
  metric _ := inferInstance
  times _ := Ioc (-1) 0
  subset_domain o := by
    cases o
    · exact Ioc_subset_Icc_self
    · exact subset_rfl
  subset_ambient _ := subset_rfl
  embedding _ _ x := x
  isometry_embedding _ _ := isometry_id

instance (t : Ioc (-1 : ℝ) 0) : SecondCountableTopology ((gaussCorrespondence n).Space t) :=
  inferInstanceAs (SecondCountableTopology (EuclideanSpace ℝ (Fin n)))

/-- Every source kernel and the limit kernel at a common terminal point have zero comparison
cost: they are the same heat measure in `ℝⁿ`. -/
theorem kernelTransportCost_gauss (k : ℕ) (s t : (gaussCorrespondence n).commonTimes (some k) none)
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    (gaussCorrespondence n).kernelTransportCost (some k) none s t hst (x, x) = 0 := by
  unfold Correspondence.kernelTransportCost
  exact wassersteinOnePrimal_self _

/-- The diagonal comparison of a source pair with the limit pair at any radius, with no
exceptional time. -/
def gaussComparison (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (gaussCorrespondence n).AdmissibleComparison (some k) none (gaussPair n (some k)).conjugate
      (gaussPair n none).conjugate ∅ r where
  positive := hr
  exceptional := ∅
  measurable_exceptional := nullMeasurableSet_empty
  exceptional_subset := empty_subset _
  retained := empty_subset _
  defined _ ht := ⟨ht.1, ht.1⟩
  coupling t := (gaussianHeatMeasure (Real.toNNReal (1 - t)) (0 : EuclideanSpace ℝ (Fin n))).map
    fun x => (x, x)
  isCoupling _ := Measure.isCoupling_diagonal _
  volume_le := by simp
  kernel_cost_le s t hst := by
    calc
      _ = ∫⁻ x, (gaussCorrespondence n).kernelTransportCost (some k) none ⟨s, ⟨s.2.1, s.2.1⟩⟩
            ⟨t, ⟨t.2.1, t.2.1⟩⟩ hst (x, x)
          ∂gaussianHeatMeasure (Real.toNNReal (1 - t)) (0 : EuclideanSpace ℝ (Fin n)) :=
        lintegral_map ((gaussCorrespondence n).measurable_kernelTransportCost _ _ _ _ hst)
          (measurable_id.prodMk measurable_id)
      _ = 0 := by simp only [kernelTransportCost_gauss, lintegral_zero]
      _ ≤ _ := zero_le

/-- Every within-distance of a source pair from the limit pair vanishes. -/
theorem fDistanceWithin_gauss_eq_zero (k : ℕ) :
    (gaussCorrespondence n).fDistanceWithin (some k) none (gaussPair n (some k)).conjugate
      (gaussPair n none).conjugate ∅ = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  exact (Correspondence.fDistanceWithin_le_of_comparison
    (gaussComparison n k (r := ε) (by exact_mod_cast hε))).trans_eq (by simp)

/-- **Whole-domain convergence** (journal Definition 6.1): the missing time `-1` is null. -/
theorem gauss_convergesWithin : ConvergesWithin (gaussPair n) (gaussCorrespondence n) ∅ := by
  refine ⟨?_, Eventually.of_forall fun _ => empty_subset _, ?_⟩
  · refine measure_mono_null (fun t ht => ?_) (measure_singleton (-1 : ℝ))
    have h₁ : -1 ≤ t := ht.1.1
    have h₂ : ¬ -1 < t := fun h => ht.2 ⟨h, ht.1.2⟩
    exact le_antisymm (not_lt.mp h₂) h₁
  · simpa only [fDistanceWithin_gauss_eq_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

/-- **The compact window fails.** The compact interval `[-1, 0]` of the limit interval never lies
in the source intervals. -/
theorem not_eventually_Icc_subset_gaussDomain : ¬ ∀ a b : ℝ, Icc a b ⊆ gaussDomain none →
    ∀ᶠ k in atTop, Icc a b ⊆ gaussDomain (some k) := by
  intro h
  obtain ⟨k, hk⟩ := (h (-1) 0 subset_rfl).exists
  exact lt_irrefl _ (hk (show (-1 : ℝ) ∈ Icc (-1) 0 by norm_num)).1

/-- **Convergence on compact time-intervals fails.** -/
theorem not_gauss_convergesWithinOnCompacts :
    ¬ ConvergesWithinOnCompacts (gaussPair n) (gaussCorrespondence n) ∅ := fun h =>
  not_eventually_Icc_subset_gaussDomain fun a b hab => (h a b hab).2.1.mono fun _ hk => hk.1

/-- **The tangent flow of the limit.** The Gaussian soliton is a tangent flow (journal
Definition 6.22) of the limit Euclidean flow over `[-1, 0]` at the origin at time `0`, along every
sequence of nonzero scales tending to infinity. -/
theorem gauss_isTangentFlowAlong {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop atTop) :
    (gaussPair n none).flow.IsTangentFlowAlong ⟨0, zero_mem_gaussPair_times n none⟩
      (0 : EuclideanSpace ℝ (Fin n)) (gaussianSoliton n) scale :=
  euclideanFlow_isTangentFlowAlong_gaussianSoliton_of_tendsto (I := gaussDomain none)
    ⟨0, zero_mem_gaussPair_times n none⟩ one_pos (fun _ hs => ⟨by linarith [hs.1], hs.2⟩) 0
    hscale

/-- **Every source hypothesis of journal Theorem 6.24 holds, without the compact window**:
whole-domain convergence, interval ambient domains, uniform `4n`-concentration, the actual time
`0` of every pair, and the Gaussian soliton as a tangent flow of the limit flow along the given
scales tending to infinity; while the compact interval `[-1, 0]` of the limit interval never lies
in the source intervals. -/
theorem gauss_source_hypotheses {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop atTop) :
    ConvergesWithin (gaussPair n) (gaussCorrespondence n) ∅ ∧
    (∀ o, (gaussDomain o).OrdConnected) ∧
    (∀ o, (gaussPair n o).flow.IsHConcentrated (4 * n)) ∧
    (∀ o, (0 : ℝ) ∈ (gaussPair n o).times) ∧
    (gaussPair n none).flow.IsTangentFlowAlong ⟨0, zero_mem_gaussPair_times n none⟩
      (0 : EuclideanSpace ℝ (Fin n)) (gaussianSoliton n) scale ∧
    ¬ (∀ a b : ℝ, Icc a b ⊆ gaussDomain none →
      ∀ᶠ k in atTop, Icc a b ⊆ gaussDomain (some k)) :=
  ⟨gauss_convergesWithin n, ordConnected_gaussDomain, gaussPair_isHConcentrated n,
    zero_mem_gaussPair_times n, gauss_isTangentFlowAlong n hscale,
    not_eventually_Icc_subset_gaussDomain⟩

/-- The closed hull of the open past of `0` in the limit interval is `[-1, 0)`. -/
theorem gaussDomain_inter_Iio : gaussDomain none ∩ Iio 0 = Ico (-1) 0 := by
  ext s
  change (s ∈ Icc (-1 : ℝ) 0 ∧ s < 0) ↔ s ∈ Ico (-1 : ℝ) 0
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

/-- **Journal Theorem 6.24 from whole-domain convergence, for Euclidean flows.** For every
sequence of nonzero scales tending to infinity, there are points of the source slices at `0`
converging to the origin within the identity correspondence on the compact intervals of the
closed hull `[-1, 0)` of the open past, including the intervals `[-1, b]` that reach the endpoint
`-1` missing from every source, indices `κ k → ∞`, and one complete separable correspondence over
`(-∞, 0]` in which the rescaled pairs of the past of the sources converge to the Gaussian soliton
on compact time-intervals. -/
theorem gauss_tangentFlowLimit {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop atTop) :
    ∃ xs : ∀ o, (gaussPair n o).flow.Slice ⟨0, zero_mem_gaussPair_times n o⟩,
      xs none = (0 : EuclideanSpace ℝ (Fin n)) ∧
      (gaussCorrespondence n).PointConvergesWithinIn
        (fun o => ⟨0, zero_mem_gaussPair_times n o⟩) xs ∅ (Ico (-1) 0) ∧
      ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧
        ∃ D : Correspondence.{0, 0} (fun o => (rescaledPairFamily
            (fun k => (gaussPair n (some k)).pointedPast
              ⟨0, zero_mem_gaussPair_times n (some k)⟩ (xs (some k))) 0 (gaussianSoliton n)
            (fun k => scale (κ k)) o).flow) (Iic 0),
          (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
          D.times none = Iic 0 ∧
          ConvergesWithinOnCompacts (rescaledPairFamily
            (fun k => (gaussPair n (some k)).pointedPast
              ⟨0, zero_mem_gaussPair_times n (some k)⟩ (xs (some k))) 0 (gaussianSoliton n)
            (fun k => scale (κ k))) D ∅ := by
  obtain ⟨xs, hxs, hpt, κ, hκ, D, hc, hsep, hD, hconv⟩ :=
    (gauss_convergesWithin n).exists_convergesWithinOnCompacts_tangentFlow_of_flow
      ordConnected_gaussDomain (gaussPair_isHConcentrated n) (zero_mem_gaussPair_times n)
      (gauss_isTangentFlowAlong n hscale)
  exact ⟨xs, hxs, hpt.mono (gaussDomain_inter_Iio).symm.subset, κ, hκ, D, hc, hsep,
    hD.trans gaussianSoliton_times, hconv⟩

end Bamler.MetricFlowPair.EuclideanTangentLimit
