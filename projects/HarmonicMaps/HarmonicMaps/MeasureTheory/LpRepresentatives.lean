/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences
import DifferentialGeometry.Analysis.Integration.Measure.ContinuousRepresentative
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Literal Lp limits and continuous sections

Summable increments give one measurable pointwise-limit representative. Closed
target constraints and continuous actual values are respected by Lp sections.
Every-depth agreement gives actual inward limits of the same representatives.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [CompleteSpace E] {μ : Measure X} {p : ℝ≥0∞}

/-- Summable actual Lp increments converge both pointwise almost everywhere
and in Lp to the literal pointwise limit of the same sequence. -/
theorem memLp_limUnder_of_summable_eLpNorm_sub
    {f : ℕ → X → E} (hp : 1 ≤ p) (hf : ∀ n, MemLp (f n) p μ)
    (hsum : (∑' n, eLpNorm (f (n + 1) - f n) p μ) ≠ ∞) :
    MemLp (fun x => limUnder atTop (fun n => f n x)) p μ ∧
      Tendsto (fun n => eLpNorm
        (f n - fun x => limUnder atTop (fun j => f j x)) p μ) atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop
        (𝓝 (limUnder atTop (fun n => f n x))) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let F : ℕ → Lp E p μ := fun n => (hf n).toLp (f n)
  have hFnorm (n : ℕ) : ‖F (n + 1) - F n‖ₑ =
      eLpNorm (f (n + 1) - f n) p μ := by
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    exact (Lp.coeFn_sub (F (n + 1)) (F n)).trans
      ((hf (n + 1)).coeFn_toLp.sub (hf n).coeFn_toLp)
  have hFsum : (∑' n, ‖F (n + 1) - F n‖ₑ) ≠ ∞ := by
    simpa only [hFnorm] using hsum
  have hFdist : Summable (fun n => dist (F n) (F (n + 1))) := by
    simpa only [dist_eq_norm, norm_sub_rev] using
      tsum_enorm_ne_top_iff_summable_norm.mp hFsum
  let g : Lp E p μ := limUnder atTop F
  have hFg : Tendsto F atTop (𝓝 g) :=
    (cauchySeq_of_summable_dist hFdist).tendsto_limUnder
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop
      (𝓝 (limUnder atTop (fun n => f n x))) := by
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hp hsum] with x hx
    have hdist : Summable (fun n => dist (f n x) (f (n + 1) x)) := by
      simpa only [Pi.sub_apply, dist_eq_norm, norm_sub_rev] using hx
    exact (cauchySeq_of_summable_dist hdist).tendsto_limUnder
  obtain ⟨ns, hns, hsub⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hFg).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ x ∂μ, ∀ n, F n x = f n x :=
    ae_all_iff.mpr fun n => (hf n).coeFn_toLp
  have hgeq : (g : X → E) =ᵐ[μ]
      fun x => limUnder atTop (fun n => f n x) := by
    filter_upwards [hpoint, hcoe, hsub] with x hx hcx hsx
    have hsx' : Tendsto (fun n => f (ns n) x) atTop (𝓝 (g x)) := by
      simpa only [hcx] using hsx
    exact tendsto_nhds_unique hsx' (hx.comp hns.tendsto_atTop)
  refine ⟨MemLp.ae_eq hgeq (Lp.memLp g), ?_, hpoint⟩
  have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F g).mp hFg
  apply hnorm.congr'
  exact Eventually.of_forall fun n =>
    eLpNorm_congr_ae ((hf n).coeFn_toLp.sub hgeq)

/-- If the original sequence already converges in Lp to an actual function,
its canonical pointwise representative agrees almost everywhere with that
function. -/
theorem limUnder_ae_eq_of_summable_eLpNorm_sub
    {f : ℕ → X → E} {u : X → E} (hp : 1 ≤ p)
    (hf : ∀ n, MemLp (f n) p μ) (hu : MemLp u p μ)
    (hsum : (∑' n, eLpNorm (f (n + 1) - f n) p μ) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (f n - u) p μ) atTop (𝓝 0)) :
    (fun x => limUnder atTop (fun n => f n x)) =ᵐ[μ] u := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨hg, hfg, _⟩ := memLp_limUnder_of_summable_eLpNorm_sub hp hf hsum
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf _ hg).mpr hfg
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf u hu).mpr hlim
  have heq := tendsto_nhds_unique h1 h2
  filter_upwards [hg.coeFn_toLp, hu.coeFn_toLp] with x hx hy
  exact hx.symm.trans ((congrArg (fun v : Lp E p μ => v x) heq).trans hy)

/-- One strongly measurable pointwise-limit function simultaneously represents
both families of Lp fiber limits. The quantifiers are over every controlled
fiber; the null set in each individual fiber is allowed to depend on it. -/
theorem stronglyMeasurable_limUnder_two_fibers
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μA : Measure A} {μB : Measure B} {f : ℕ → A × B → E}
    (hp : 1 ≤ p) (hf : ∀ n, StronglyMeasurable (f n))
    (hleft : ∀ a n, MemLp (fun b => f n (a, b)) p μB)
    (hright : ∀ b n, MemLp (fun a => f n (a, b)) p μA)
    (hsumLeft : ∀ a, (∑' n, eLpNorm
      (fun b => f (n + 1) (a, b) - f n (a, b)) p μB) ≠ ∞)
    (hsumRight : ∀ b, (∑' n, eLpNorm
      (fun a => f (n + 1) (a, b) - f n (a, b)) p μA) ≠ ∞) :
    StronglyMeasurable (fun z => limUnder atTop (fun n => f n z)) ∧
      (∀ a, MemLp (fun b => limUnder atTop (fun n => f n (a, b))) p μB ∧
        Tendsto (fun n => eLpNorm (fun b => f n (a, b) -
          limUnder atTop (fun j => f j (a, b))) p μB) atTop (𝓝 0) ∧
        ∀ᵐ b ∂μB, Tendsto (fun n => f n (a, b)) atTop
          (𝓝 (limUnder atTop (fun n => f n (a, b))))) ∧
      (∀ b, MemLp (fun a => limUnder atTop (fun n => f n (a, b))) p μA ∧
        Tendsto (fun n => eLpNorm (fun a => f n (a, b) -
          limUnder atTop (fun j => f j (a, b))) p μA) atTop (𝓝 0) ∧
        ∀ᵐ a ∂μA, Tendsto (fun n => f n (a, b)) atTop
          (𝓝 (limUnder atTop (fun n => f n (a, b))))) := by
  refine ⟨StronglyMeasurable.limUnder hf, ?_, ?_⟩
  · intro a
    exact memLp_limUnder_of_summable_eLpNorm_sub hp (hleft a) (hsumLeft a)
  · intro b
    exact memLp_limUnder_of_summable_eLpNorm_sub hp (hright b) (hsumRight b)

end MeasureTheory
end

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- Almost-everywhere membership in a closed target is a closed constraint
on actual Lp classes, for every normed additive target and every p >= 1. -/
theorem isClosed_setOf_ae_mem {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : Set E} (hK : IsClosed K) :
    IsClosed {f : Lp E p μ | ∀ᵐ x ∂μ, f x ∈ K} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hfg
  obtain ⟨σ, _, hσ⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ n, f n x ∈ K := ae_all_iff.mpr hf
  filter_upwards [hσ, hall] with x hx hxK
  exact hK.mem_of_tendsto hx (Eventually.of_forall (fun n => hxK (σ n)))

/-- A continuous family of Lp classes on a nondegenerate closed interval
retains a closed target constraint at EVERY time if it holds at almost every
time. This includes both endpoints and needs no target constraint on a smooth
approximating sequence. -/
theorem ContinuousOn.forall_ae_mem_closed_Icc
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b : ℝ} (hab : a < b) {v : ℝ → Lp E p μ}
    (hv : ContinuousOn v (Icc a b)) {K : Set E} (hK : IsClosed K)
    (hmem : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᵐ x ∂μ, v t x ∈ K) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, v t x ∈ K := by
  let C : Set (Lp E p μ) := {f | ∀ᵐ x ∂μ, f x ∈ K}
  have hC : IsClosed C := isClosed_setOf_ae_mem hK
  have hi : MapsTo v (Ioo a b) C :=
    ContinuousOn.mapsTo_of_ae_mem_closed volume isOpen_Ioo hC
      (hv.mono Ioo_subset_Icc_self)
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hmem)
  have hc : ContinuousOn v (closure (Ioo a b)) := by
    simpa only [closure_Ioo hab.ne] using hv
  have h := hi.closure_of_continuousOn hc
  change MapsTo v (Icc a b) C
  simpa only [closure_Ioo hab.ne, hC.closure_eq] using h

end MeasureTheory
end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.Lp

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
  {μ : Measure X} {p : ℝ≥0∞}

/-- If actual values are continuous in the axial parameter and an Lp section
is continuous on a nondegenerate closed interval, almost-everywhere agreement
of their slices extends to every depth. No domination hypothesis is needed. -/
theorem ae_eq_all_slices_of_continuousOn
    [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b)
    {U : ℝ → Lp F p μ} {f : ℝ → X → F}
    (hU : ContinuousOn U (Icc a b))
    (hf : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), (U t : X → F) =ᵐ[μ] f t) :
    ∀ t ∈ Icc a b, (U t : X → F) =ᵐ[μ] f t := by
  let G : Set ℝ := {t | t ∈ Icc a b ∧ (U t : X → F) =ᵐ[μ] f t}
  have hd : Dense {t | t ∈ Icc a b → (U t : X → F) =ᵐ[μ] f t} :=
    Measure.dense_of_ae (ae_imp_of_ae_restrict hae)
  have hin : Ioo a b ⊆ closure G := by
    intro t ht
    apply closure_mono (s := Ioo a b ∩
      {r | r ∈ Icc a b → (U r : X → F) =ᵐ[μ] f r}) ?_
      (hd.open_subset_closure_inter isOpen_Ioo ht)
    intro r hr
    exact ⟨Ioo_subset_Icc_self hr.1, hr.2 (Ioo_subset_Icc_self hr.1)⟩
  have hclosed : Icc a b ⊆ closure G := by
    rw [← closure_Ioo hab.ne]
    exact (closure_mono hin).trans_eq closure_closure
  intro t ht
  obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.mp (hclosed ht)
  have hswithin : Tendsto s atTop (𝓝[Icc a b] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hst, Eventually.of_forall fun n => (hs n).1⟩
  have hUseq : Tendsto (fun n => U (s n)) atTop (𝓝 (U t)) :=
    (hU t ht).tendsto.comp hswithin
  obtain ⟨ns, hns, hsub⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hUseq).exists_seq_tendsto_ae
  have heq : ∀ᵐ x ∂μ, ∀ n, U (s n) x = f (s n) x :=
    ae_all_iff.mpr fun n => (hs n).2
  filter_upwards [hsub, heq] with x hx heqx
  have hpoint : Tendsto (fun n => f (s (ns n)) x) atTop (𝓝 (f t x)) :=
    ((hf x t ht).tendsto.comp hswithin).comp hns.tendsto_atTop
  have hpoint' : Tendsto (fun n => f (s (ns n)) x) atTop (𝓝 (U t x)) := by
    simpa only [heqx] using hx
  exact tendsto_nhds_unique hpoint' hpoint

end MeasureTheory.Lp
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- Every-depth agreement with a continuous Lp section gives an actual inward
Lp limit at the right endpoint. No pointwise continuity of the representatives
and no pre-existing boundary trace are required. -/
theorem ContinuousOn.lp_inward_limit_of_ae_eq
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b : ℝ} (hab : a < b) {w : ℝ → Lp F p μ} {R : ℝ → X → F}
    (hw : ContinuousOn w (Icc a b))
    (hR : ∀ t ∈ Icc a b, (w t : X → F) =ᵐ[μ] R t) :
    MemLp (R b) p μ ∧
      Tendsto (fun ε => eLpNorm (R (b - ε) - R b) p μ) (𝓝[>] 0) (𝓝 0) := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  refine ⟨MemLp.ae_eq (hR b hb) (Lp.memLp (w b)), ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, b - ε ∈ Icc a b := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (sub_pos.mpr hab)).filter_mono nhdsWithin_le_nhds] with ε hε hsmall
    change 0 < ε at hε
    change ε < b - a at hsmall
    exact ⟨by linarith, sub_le_self b hε.le⟩
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun ε : ℝ => b - ε) (𝓝[>] 0) (𝓝[Icc a b] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hsmall⟩
    simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub hid
  have hwlim : Tendsto (fun ε => w (b - ε)) (𝓝[>] 0) (𝓝 (w b)) :=
    (hw b hb).tendsto.comp hsub
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun ε => w (b - ε)) (w b)).mp hwlim
  apply hlim.congr'
  filter_upwards [hsmall] with ε hε
  exact eLpNorm_congr_ae ((hR (b - ε) hε).sub (hR b hb))

end MeasureTheory
end
