/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Correspondence
import RicciFlow.Bamler.MetricFlow.KernelRowCompactness
import RicciFlow.Bamler.MetricFlow.KernelApproximationLimit
import RicciFlow.MeasureTheory.Measure.ProbabilitySupportLift
import RicciFlow.MeasureTheory.Measure.SupportConvergence
import RicciFlow.MeasureTheory.WassersteinOne.DiracAmbient
/-! # Full journal Claim 7.10.1: actual supported kernel-row limits -/
universe u v w
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
  Set Filter TopologicalSpace Bamler
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
/-- Journal Claim7.10.1: for each supported terminal point, construct a subsequence
and an ACTUAL probability on the earlier limiting support. Every actual terminal
point approximation along that subsequence has backward rows converging to its
pushforward in primal W1. Equal times are included, using the exact identity kernel.
Only weak slice convergence is assumed; no flow-distance Cauchy hypothesis is used. -/
theorem exists_subseq_kernel_on_support
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    (s t : A) [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times n) (ht : ∀ n, (t : ℝ) ∈ C.times n)
    (hst : s ≤ t) {H : NNReal} (hH : ∀ n, (F n).IsHConcentrated H)
    {μs : ProbabilityMeasure (C.Space s)} {μt : ProbabilityMeasure (C.Space t)}
    (hμs : Tendsto (fun n => ((μ n).probability ⟨s, C.subset_domain n (hs n)⟩).map
      (C.embedding n ⟨s, hs n⟩)) atTop (𝓝 μs))
    (hμt : Tendsto (fun n => ((μ n).probability ⟨t, C.subset_domain n (ht n)⟩).map
      (C.embedding n ⟨t, ht n⟩)) atTop (𝓝 μt))
    (x : (μt : Measure (C.Space t)).support) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ ρ : ProbabilityMeasure (μs : Measure (C.Space s)).support,
      ∀ yn : ∀ n, (F (κ n)).Slice ⟨t, C.subset_domain (κ n) (ht (κ n))⟩,
        Tendsto (fun n => C.embedding (κ n) ⟨t, ht (κ n)⟩ (yn n))
          atTop (𝓝 (x : C.Space t)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F (κ n)).kernelProbability ⟨s, C.subset_domain (κ n) (hs (κ n))⟩
            ⟨t, C.subset_domain (κ n) (ht (κ n))⟩ hst (yn n)).map
              (C.embedding (κ n) ⟨s, hs (κ n)⟩)) (ρ.map Subtype.val)) atTop (𝓝 0) := by
  rcases lt_or_eq_of_le hst with hlt | rfl
  · obtain ⟨xn, hxn⟩ := exists_tendsto_points_of_mem_support_map_limit
      (fun n => (μ n).probability ⟨t, C.subset_domain n (ht n)⟩)
      (fun n => C.embedding n ⟨t, ht n⟩) (fun n => C.measurable_embedding n _) hμt x.2
    obtain ⟨κ, hκ, q, hsupport, _, hq⟩ := exists_subseq_supported_kernel_limit
      (Z := C.Space s) (W := C.Space t) F μ hlt
      (fun n => C.subset_domain n (hs n)) (fun n => C.subset_domain n (ht n)) hH
      (fun n => C.embedding n ⟨s, hs n⟩) (fun n => C.isometry_embedding n _)
      (fun n => C.embedding n ⟨t, ht n⟩) (fun n => C.isometry_embedding n _)
      hμs hμt xn hxn
    obtain ⟨ρ, hρ⟩ := exists_probability_lift_to_support q μs hsupport
    refine ⟨κ, hκ, ρ, ?_⟩
    intro yn hyn
    have hstep := tendsto_mapped_kernel_of_point_approximation (Z := C.Space s)
      (W := C.Space t) (fun n => F (κ n))
      (fun n => ⟨s, C.subset_domain (κ n) (hs (κ n))⟩)
      (fun n => ⟨t, C.subset_domain (κ n) (ht (κ n))⟩) (fun _ => hst)
      (fun n => C.embedding (κ n) ⟨s, hs (κ n)⟩) (fun n => C.isometry_embedding (κ n) _)
      (fun n => C.embedding (κ n) ⟨t, ht (κ n)⟩) (fun n => C.isometry_embedding (κ n) _)
      (fun n => xn (κ n)) yn (hxn.comp hκ.tendsto_atTop) hyn hq
    exact hstep.congr fun n => congrArg
      (fun p : ProbabilityMeasure (C.Space s) => wassersteinOnePrimal
        (((F (κ n)).kernelProbability ⟨s, C.subset_domain (κ n) (hs (κ n))⟩
          ⟨t, C.subset_domain (κ n) (ht (κ n))⟩ hst (yn n)).map
            (C.embedding (κ n) ⟨s, hs (κ n)⟩)) p) hρ.symm
  · have heq : μs = μt := tendsto_nhds_unique hμs hμt
    subst μt
    refine ⟨id, strictMono_id, (Measure.dirac x).toProbabilityMeasure, ?_⟩
    intro yn hyn
    have hrow (n) : (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
        ⟨s, C.subset_domain n (ht n)⟩ hst (yn n)).map (C.embedding n ⟨s, hs n⟩)) =
        (Measure.dirac (C.embedding n ⟨s, hs n⟩ (yn n))).toProbabilityMeasure := by
      apply Subtype.ext
      change ((F n).kernel _ _ _ (yn n)).map _ = _
      rw [(F n).kernel_refl, Kernel.id_apply]
      exact Measure.map_dirac' (C.measurable_embedding n _) _
    have hdir : ((Measure.dirac x).toProbabilityMeasure).map Subtype.val =
        (Measure.dirac (x : C.Space s)).toProbabilityMeasure := by
      apply Subtype.ext
      exact Measure.map_dirac' measurable_subtype_coe x
    simp only [id_eq, hrow, hdir, wassersteinOnePrimal_dirac_dirac_of_borel]
    exact tendsto_iff_edist_tendsto_0.mp hyn
end Bamler.MetricFlow.Correspondence
