/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Lp.Compact
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Actual Lp traces of continuous maps on compact cylinders

Uniform convergence on a full-measure set gives actual Lp convergence on a finite
measure. Compact continuity supplies slice membership and the literal bottom and
top traces, together with product-measure membership on the open cylinder.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace MeasureTheory

/-- On a finite measure, uniform convergence of actual Lp representatives on a
full-measure set gives convergence of their actual Lp discrepancy. -/
theorem tendsto_eLpNorm_sub_of_tendstoUniformlyOn
    {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {l : Filter ι} {s : Set X} {f : ι → X → F} {f₀ : X → F}
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf : ∀ i, MemLp (f i) p μ)
    (hf₀ : MemLp f₀ p μ) (hlim : TendstoUniformlyOn f f₀ l s) :
    Tendsto (fun i => eLpNorm (f i - f₀) p μ) l (𝓝 0) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).mp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M : ℝ := (measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  let δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with i hi
  have hb : ∀ᵐ x ∂μ, ‖((hf i).toLp (f i) - hf₀.toLp f₀) x‖ ≤ δ := by
    filter_upwards [hs, (hf i).coeFn_toLp, hf₀.coeFn_toLp,
      Lp.coeFn_sub ((hf i).toLp (f i)) (hf₀.toLp f₀)] with x hx hix h0x hsub
    rw [hsub, Pi.sub_apply, hix, h0x, ← dist_eq_norm_sub, dist_comm]
    exact (hi x hx).le
  have hn := Lp.norm_le_of_ae_bound hδ.le hb
  change ‖(hf i).toLp (f i) - hf₀.toLp f₀‖ ≤ M * δ at hn
  rw [dist_eq_norm_sub]
  apply hn.trans_lt
  have hden : 0 < 2 * (M + 1) := by positivity
  change M * (ε / (2 * (M + 1))) < ε
  rw [← mul_div_assoc, div_lt_iff₀ hden]
  nlinarith

/-- The actual continuous representative on a compact closed cylinder has Lp
slices and its literal boundary slice is the Lp trace. -/
theorem ContinuousOn.memLp_slices_and_tendsto_eLpNorm_sub
    {X F : Type*} [UniformSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set ℝ} {K : Set X}
    (hS : IsCompact S) (hK : IsCompact K) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {u : ℝ × X → F} (hu : ContinuousOn u (S ×ˢ K)) :
    (∀ t ∈ S, MemLp (fun x => u (t, x)) p (μ.restrict K)) ∧
      Tendsto (fun t => eLpNorm (fun x => u (t, x) - u (t₀, x)) p
        (μ.restrict K)) (𝓝[S] t₀) (𝓝 0) := by
  classical
  let : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hslice (t : ℝ) (ht : t ∈ S) :
      MemLp (fun x => u (t, x)) p (μ.restrict K) := by
    apply ContinuousOn.memLp_restrict_compact hK
    exact hu.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨ht, hx⟩)
  refine ⟨hslice, ?_⟩
  have huniform : TendstoUniformlyOn (fun t x => u (t, x))
      (fun x => u (t₀, x)) (𝓝[S] t₀) K :=
    ((hS.prod hK).uniformContinuousOn_of_continuous hu).tendstoUniformlyOn ht₀
  let v : ℝ → X → F := fun t x => if t ∈ S then u (t, x) else u (t₀, x)
  have hv (t : ℝ) : MemLp (v t) p (μ.restrict K) := by
    by_cases ht : t ∈ S
    · simpa only [v, ite_eq_left ht] using hslice t ht
    · simpa only [v, ite_eq_right ht] using hslice t₀ ht₀
  have hvlim : TendstoUniformlyOn v (fun x => u (t₀, x)) (𝓝[S] t₀) K := by
    rw [Metric.tendstoUniformlyOn_iff] at huniform ⊢
    intro ε hε
    filter_upwards [huniform ε hε, self_mem_nhdsWithin] with t ht hts
    simpa only [v, ite_eq_left hts] using ht
  have hh := tendsto_eLpNorm_sub_of_tendstoUniformlyOn
    (ae_restrict_mem hK.measurableSet) hv (hslice t₀ ht₀) hvlim
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [v, ite_eq_left ht]
  rfl

/-- The literal value of a continuous map on the bottom face of a compact
cylinder is its actual one-sided Lp trace. Equality only on the face suffices. -/
theorem ContinuousOn.lp_boundaryTrace_of_eq
    {X F : Type*} [UniformSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set X} (hK : IsCompact K)
    {b : ℝ} (hb : 0 < b) {u : ℝ × X → F} {τ : X → F}
    (hu : ContinuousOn u (Icc 0 b ×ˢ K))
    (htrace : ∀ x ∈ K, u (0, x) = τ x) :
    (∀ t ∈ Icc 0 b, MemLp (fun x => u (t, x)) p (μ.restrict K)) ∧
      MemLp τ p (μ.restrict K) ∧
      Tendsto (fun t => eLpNorm (fun x => u (t, x) - τ x) p (μ.restrict K))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hslices, hlim⟩ := hu.memLp_slices_and_tendsto_eLpNorm_sub (μ := μ) (p := p)
    isCompact_Icc hK (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩)
  have hτ : (fun x => u (0, x)) =ᵐ[μ.restrict K] τ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact htrace x hx
  refine ⟨hslices, (memLp_congr_ae hτ).mp (hslices 0 ⟨le_rfl, hb.le⟩), ?_⟩
  have hl : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 b] 0 := by
    rw [nhdsWithin_Icc_eq_nhdsGE hb]
    exact nhdsWithin_mono 0 Ioi_subset_Ici_self
  apply (hlim.mono_left hl).congr'
  exact Eventually.of_forall fun t => eLpNorm_congr_ae
    (hτ.mono fun x hx => congrArg (fun z => u (t, x) - z) hx)

/-- A continuous representative on the compact closed cylinder is an actual
Lp function for the product measure on its open interior. -/
theorem ContinuousOn.memLp_openCylinder
    {X F : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    {K : Set X} (hK : IsCompact K) {a b : ℝ} {u : ℝ × X → F}
    (hu : ContinuousOn u (Icc a b ×ˢ K)) (p : ℝ≥0∞) :
    MemLp u p ((volume.restrict (Ioo a b)).prod (μ.restrict K)) := by
  rw [Measure.prod_restrict]
  exact (hu.memLp_restrict_compact (μ := volume.prod μ) (isCompact_Icc.prod hK) p)
    |>.mono_measure (Measure.restrict_mono_set _
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))

/-- Reflection of the time coordinate identifies the top face of a continuous
compact cylinder with its actual inward one-sided Lp trace. -/
theorem ContinuousOn.lp_topBoundaryTrace_of_eq
    {X F : Type*} [UniformSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set X} (hK : IsCompact K)
    {b : ℝ} (hb : 0 < b) {u : ℝ × X → F} {τ : X → F}
    (hu : ContinuousOn u (Icc 0 b ×ˢ K))
    (htrace : ∀ x ∈ K, u (b, x) = τ x) :
    MemLp τ p (μ.restrict K) ∧
      Tendsto (fun t => eLpNorm (fun x => u (b - t, x) - τ x) p (μ.restrict K))
        (𝓝[>] 0) (𝓝 0) := by
  have hreflect : ContinuousOn (fun q : ℝ × X => u (b - q.1, q.2))
      (Icc 0 b ×ˢ K) := by
    apply hu.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    intro q hq
    exact ⟨⟨sub_nonneg.mpr hq.1.2, sub_le_self b hq.1.1⟩, hq.2⟩
  have hbottom (x : X) (hx : x ∈ K) : u (b - 0, x) = τ x := by
    simpa only [sub_zero] using htrace x hx
  exact (hreflect.lp_boundaryTrace_of_eq (μ := μ) (p := p) hK hb hbottom).2

end MeasureTheory

end
