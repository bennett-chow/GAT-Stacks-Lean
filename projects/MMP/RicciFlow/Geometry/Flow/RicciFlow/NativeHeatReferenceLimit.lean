/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatUniformCauchy

/-! # Uniform limit of bounded scalar heat paths in a fixed reference measure -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {X : Type*} [MeasurableSpace X]

/-- Pointwise continuity in time is required only of the approximants.
The common eventual trace is pointwise, with no uniform threshold. -/
def nativeBoundedPathLimitContract (μ : Measure X) : Prop :=
  IsFiniteMeasure μ → ∀ (s c B : ℝ) (f : X → ℝ) (U : ℕ → ℝ → X → ℝ),
    s ≤ c → 0 ≤ B → (∀ n, ∀ t ∈ Icc s c, Measurable (U n t) ∧ ∀ x, |U n t x| ≤ B) →
    (∀ n x, ContinuousOn (fun t => U n t x) (Icc s c)) →
    (∀ x, ∀ᶠ n in atTop, U n s x = f x) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc s c,
      (∫ x, (U n t x - U m t x) ^ 2 ∂μ) < ε) →
    ∃ v : ℝ → Lp ℝ 2 μ, ContinuousOn v (Icc s c) ∧ (v s : X → ℝ) =ᵐ[μ] f ∧
      (∀ t ∈ Icc s c, ∀ᵐ x ∂μ, |v t x| ≤ B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc s c,
        (∫ x, (U n t x - v t x) ^ 2 ∂μ) < ε

open private real_l2_pair from RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator

private lemma path_distance {μ : Measure X} {u v : Lp ℝ 2 μ} {f g : X → ℝ}
    (hu : (u : X → ℝ) =ᵐ[μ] f) (hv : (v : X → ℝ) =ᵐ[μ] g) :
    dist u v ^ 2 = ∫ x, (f x - g x) ^ 2 ∂μ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, real_l2_pair]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v, hu, hv] with x he hf hg
  rw [he, Pi.sub_apply, hf, hg, sq]

private lemma path_continuity {μ : Measure X} [IsFiniteMeasure μ]
    {s c B : ℝ} {U : ℝ → X → ℝ} {u : ℝ → Lp ℝ 2 μ}
    (hU : ∀ t ∈ Icc s c, Measurable (U t) ∧ ∀ x, |U t x| ≤ B)
    (hu : ∀ t ∈ Icc s c, (u t : X → ℝ) =ᵐ[μ] U t)
    (hc : ∀ x, ContinuousOn (fun t => U t x) (Icc s c)) :
    ContinuousOn u (Icc s c) := by
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hi : Tendsto (fun r => ∫ x, (U r x - U t x) ^ 2 ∂μ) (𝓝[Icc s c] t) (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (B + B) ^ 2)
      ?_ ?_ (integrable_const _) (ae_of_all _ fun x => ?_)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (((hU r hr).1.sub (hU t ht).1).pow_const 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (((abs_sub _ _).trans
        (add_le_add ((hU r hr).2 x) ((hU t ht).2 x))).trans (le_abs_self _))
    have hx := ((hc x t ht).tendsto.sub_const (U t x)).pow 2
    simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using hx
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hi
  rw [Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change Real.sqrt (∫ x, (U r x - U t x) ^ 2 ∂μ) = _
  rw [← path_distance (hu r hr) (hu t ht), Real.sqrt_sq dist_nonneg]

private lemma path_subsequence {μ : Measure X} {u : ℕ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ}
    {F : ℕ → X → ℝ} (he : ∀ n, (u n : X → ℝ) =ᵐ[μ] F n)
    (hl : Tendsto u atTop (𝓝 v)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ x ∂μ, Tendsto (fun n => F (j n) x) atTop (𝓝 (v x)) := by
  obtain ⟨j, hj, h⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  refine ⟨j, hj, ?_⟩
  filter_upwards [h, ae_all_iff.mpr he] with x hx hy
  exact hx.congr' (Eventually.of_forall fun n => hy (j n))

/-- The same continuous limit realizes the initial datum and every proper bound. -/
theorem native_bounded_path_limit (μ : Measure X) : nativeBoundedPathLimitContract μ := by
  intro hμ s c B f U hsc _ hU hc h0 hpair
  have hLp (n : ℕ) (t : ℝ) (ht : t ∈ Icc s c) : MemLp (U n t) 2 μ :=
    MemLp.of_bound (hU n t ht).1.aestronglyMeasurable B
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hU n t ht).2 x)
  have hx : ∀ n t, t ∈ Icc s c → ∃ v : Lp ℝ 2 μ, (v : X → ℝ) =ᵐ[μ] U n t :=
    fun n t ht => ⟨(hLp n t ht).toLp _, (hLp n t ht).coeFn_toLp⟩
  choose! u hu using hx
  have hcu (n : ℕ) : ContinuousOn (u n) (Icc s c) :=
    path_continuity (hU n) (hu n) (hc n)
  have hC : UniformCauchySeqOn u atTop (Icc s c) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hpair (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn m hm t ht => ?_⟩
    have hs := hN n hn m hm t ht
    rw [← path_distance (hu n t ht) (hu m t ht)] at hs
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp hs
  choose! v hv using fun t (ht : t ∈ Icc s c) =>
    cauchySeq_tendsto_of_complete (hC.cauchySeq ht)
  have hw := hC.tendstoUniformlyOn_of_tendsto hv
  have hsub (t : ℝ) (ht : t ∈ Icc s c) :=
    path_subsequence (fun n => hu n t ht) (hv t ht)
  refine ⟨v, hw.continuousOn (Frequently.of_forall hcu), ?_, ?_, ?_⟩
  · obtain ⟨j, hj, hjx⟩ := hsub s (left_mem_Icc.mpr hsc)
    filter_upwards [hjx] with x hx
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr'
      ((hj.tendsto_atTop.eventually (h0 x)).mono fun n hn => hn.symm))
  · intro t ht
    obtain ⟨j, _, hjx⟩ := hsub t ht
    filter_upwards [hjx] with x hx
    exact le_of_tendsto' hx.abs (fun n => (hU (j n) t ht).2 x)
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp hw _ (Real.sqrt_pos.mpr hε))
  refine ⟨N, fun n hn t ht => ?_⟩
  rw [← path_distance (hu n t ht) (EventuallyEq.rfl (f := (v t : X → ℝ))), dist_comm]
  exact ((sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mpr
    (hN n hn t ht)).trans_eq (Real.sq_sqrt hε.le)

end DifferentialGeometry.PDE.RicciFlow
end
