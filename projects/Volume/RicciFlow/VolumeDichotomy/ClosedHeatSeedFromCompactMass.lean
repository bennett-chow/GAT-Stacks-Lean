/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Transporting signed heat seeds using compact masses

Every strictly positive closed superlevel of a compactly supported continuous
function is compact. Thus the compact-mass convergence on the prescribed maps
applies at all positive levels, including levels carrying boundary mass.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

private theorem integral_of_compact_levels {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (u : Y → ℝ) (hu : Measurable u)
    {B : ℝ} (range : ∀ x, u x ∈ Icc 0 B) :
    (∫ x, u x ∂ν) = ∫ t in Ioc 0 B, ν.real {y | t ≤ u y} := by
  have hi : Integrable u ν := .of_bound hu.aestronglyMeasurable B (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (range x).1]
    exact (range x).2)
  exact hi.integral_eq_integral_Ioc_meas_le (.of_forall fun x => (range x).1)
    (.of_forall fun x => (range x).2)

private theorem zeroExtension_range {X V : Type*} (f : X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (unit : ∀ x, f x ∈ Icc 0 B) (b : X → V) (inj : Injective b) (v : V) :
      b.extend f 0 v ∈ Icc 0 B := by
    by_cases hv : v ∈ Set.range b
    · obtain ⟨x,rfl⟩ := hv
      rw [inj.extend_apply]
      exact unit x
    · rw [extend_apply' f (0 : V → ℝ) v hv, Pi.zero_apply]
      exact ⟨le_rfl,hB⟩

private theorem zeroExtension_level {X V : Type*} (f : X → ℝ) (b : X → V) (inj : Injective b)
    (t : ℝ) (ht : 0 < t) :
      {v | t ≤ b.extend f 0 v} = b '' {x | t ≤ f x} := by
    ext v
    by_cases hv : v ∈ Set.range b
    · obtain ⟨x,rfl⟩ := hv
      simp only [mem_ofPred_eq, inj.extend_apply, inj.mem_set_image]
    · have out : v ∉ b '' {x | t ≤ f x} := fun h => hv (image_subset_range _ _ h)
      simp [out, extend_apply' f (0 : V → ℝ) v hv, ht.not_ge]

private theorem positive_extension_limit
    {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (e : ℕ → X → Y) (a : X → Z)
    (he : ∀ i, MeasurableEmbedding (e i)) (ha : MeasurableEmbedding a)
    (ν : ℕ → Measure Y) (μ : Measure Z) [IsProbabilityMeasure μ]
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i))
    (compactMass : ∀ S : Set X, IsCompact S →
      Tendsto (fun i => (ν i).real (e i '' S)) atTop (𝓝 (μ.real (a '' S))))
    (f : X → ℝ) (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (unit : ∀ x, f x ∈ Icc 0 B) (K : Set X) (hK : IsCompact K) (supp : support f ⊆ K) :
    Tendsto (fun i => ∫ y, (e i).extend f 0 y ∂ν i) atTop (𝓝 (∫ z, a.extend f 0 z ∂μ)) := by
  let mass (m : Measure Y) (u : Y → ℝ) (t : ℝ) := m.real {x | t ≤ u x}
  have meas (m : Measure Y) (u : Y → ℝ) : Measurable (mass m u) :=
    (Antitone.measurable (show Antitone (fun t : ℝ => m {x | t ≤ u x}) from
      fun _ _ le => measure_mono fun _ hy => le.trans hy)).ennreal_toReal
  have cv := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 B))
    (F := fun i => mass (ν i) ((e i).extend f 0)) (f := fun t => μ.real {z | t ≤ a.extend f 0 z})
    (fun _ => (1 : ℝ)) (.of_forall fun i => (meas _ _).aestronglyMeasurable)
    (prob.mono fun i h => by
      let : IsProbabilityMeasure (ν i) := h
      exact .of_forall fun t =>
        (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one)
    (integrableOn_const measure_Ioc_lt_top.ne) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      let S := {x | t ≤ f x}
      have sub : S ⊆ K := fun x hx => supp (mem_support.mpr (ht.1.trans_le hx).ne')
      have compact := hK.of_isClosed_subset (isClosed_le continuous_const hf) sub
      change Tendsto (fun i => (ν i).real {y | t ≤ (e i).extend f 0 y}) atTop
        (𝓝 (μ.real {z | t ≤ a.extend f 0 z}))
      simpa only [zeroExtension_level f a ha.injective t ht.1,
        fun i => zeroExtension_level f (e i) (he i).injective t ht.1] using! compactMass S compact)
  rw [integral_of_compact_levels μ _ (ha.measurable_extend hf.measurable measurable_zero)
    (zeroExtension_range f hB unit a ha.injective)]
  apply cv.congr'
  filter_upwards [prob] with i hi
  let : IsProbabilityMeasure (ν i) := hi
  exact (integral_of_compact_levels _ _ ((he i).measurable_extend hf.measurable measurable_zero)
    (zeroExtension_range f hB unit (e i) (he i).injective)).symm

private theorem zeroExtension_integral_sub {X V : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace V]
    (f p n : X → ℝ) (pc : Continuous p) (nc : Continuous n) {B : ℝ} (hB : 0 ≤ B)
    (pu : ∀ x, p x ∈ Icc 0 B) (nu : ∀ x, n x ∈ Icc 0 B) (parts : ∀ x, f x = p x - n x)
    (m : Measure V) [IsProbabilityMeasure m] (b : X → V) (hb : MeasurableEmbedding b) :
    (∫ v, b.extend f 0 v ∂m) = (∫ v, b.extend p 0 v ∂m) - ∫ v, b.extend n 0 v ∂m := by
  have int (g : X → ℝ) (hg : Continuous g) (hgB : ∀ x, g x ∈ Icc 0 B) :
      Integrable (b.extend g 0) m := by
    apply Integrable.of_bound
      (hb.measurable_extend hg.measurable measurable_zero).aestronglyMeasurable B
    apply Eventually.of_forall
    intro v
    by_cases hv : v ∈ Set.range b
    · obtain ⟨x,rfl⟩ := hv
      rw [hb.injective.extend_apply,Real.norm_of_nonneg (hgB x).1]
      exact (hgB x).2
    · simpa only [extend_apply' g (0 : V → ℝ) v hv,Pi.zero_apply,norm_zero] using hB
  rw [← integral_sub (int p pc pu) (int n nc nu)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  by_cases hv : v ∈ Set.range b
  · obtain ⟨x,rfl⟩ := hv
    simpa only [hb.injective.extend_apply] using parts x
  · simp only [extend_apply' _ (0 : V → ℝ) v hv,Pi.zero_apply,sub_zero]

/-- Every signed continuous compact seed has convergent heat integrals after
zero extension through the same embeddings on which all compact masses converge. -/
theorem closedKernel_extended_seed_integral_of_compact_mass
    {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (e : ℕ → X → Y) (a : X → Z)
    (he : ∀ i, MeasurableEmbedding (e i)) (ha : MeasurableEmbedding a)
    (ν : ℕ → Measure Y) (μ : Measure Z) [IsProbabilityMeasure μ]
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i))
    (compactMass : ∀ S : Set X, IsCompact S →
      Tendsto (fun i => (ν i).real (e i '' S)) atTop (𝓝 (μ.real (a '' S))))
    (f : X → ℝ) (hf : Continuous f) (compact : HasCompactSupport f) :
    Tendsto (fun i => ∫ y, (e i).extend f 0 y ∂ν i) atTop (𝓝 (∫ z, a.extend f 0 z ∂μ)) := by
  obtain ⟨b,small⟩ := compact.exists_bound_of_continuousOn hf.continuousOn
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  have bound (x : X) : |f x| ≤ B := by
    by_cases hx : x ∈ tsupport f
    · exact (small x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact hB
  let p (x : X) := max (f x) 0
  let n (x : X) := max (-f x) 0
  have pc : Continuous p := hf.max continuous_const
  have nc : Continuous n := hf.neg.max continuous_const
  have pu x : p x ∈ Icc 0 B := ⟨le_max_right _ _,max_le ((le_abs_self _).trans (bound x)) hB⟩
  have nu x : n x ∈ Icc 0 B := ⟨le_max_right _ _,max_le ((neg_le_abs _).trans (bound x)) hB⟩
  have ps : support p ⊆ tsupport f := fun x hx => subset_tsupport f (by
    intro eq
    apply hx
    simp [p,eq])
  have ns : support n ⊆ tsupport f := fun x hx => subset_tsupport f (by
    intro eq
    apply hx
    simp [n,eq])
  have hp := positive_extension_limit e a he ha ν μ prob compactMass p pc hB pu _ compact ps
  have hn := positive_extension_limit e a he ha ν μ prob compactMass n nc hB nu _ compact ns
  have parts (x : X) : f x = p x - n x := by
    dsimp only [p, n]
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  rw [zeroExtension_integral_sub f p n pc nc hB pu nu parts μ a ha]
  exact (hp.sub hn).congr' (prob.mono fun i h => by
    let : IsProbabilityMeasure (ν i) := h
    exact (zeroExtension_integral_sub f p n pc nc hB pu nu parts (ν i) _ (he i)).symm)

end RicciFlow.VolumeDichotomy
