import IndexTheory.Analysis.VolterraLeibniz
import IndexTheory.Analysis.VolterraKernelSeries

/-!
# Pairings of Volterra convolutions with a singular left factor

Fubini for `∫ₓ P_x(∫₀ᵗ ∫_z K_{t−s}(x, z) c_s(z) dz ds, k(x)) dx` when the kernel `K` has a weakly
singular row bound `∫_z ‖K_τ(x, z)‖ dz ≤ A τ^(−β)` (`β < 1`).
-/

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

namespace IndexTheory

namespace Volterra

section Helpers

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Continuity of parametric integrals over a compact space, for integrands continuous on an open
set of parameters. -/
theorem continuousOn_integral_of_continuousOn {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [FirstCountableTopology Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → X → E} {U : Set Y} (hU : IsOpen U)
    (hf : ContinuousOn (fun p : Y × X => f p.1 p.2) (U ×ˢ univ)) :
    ContinuousOn (fun y => ∫ z, f y z ∂μ) U := by
  intro y₀ hy₀
  obtain ⟨K, hK, hy₀K, hKU⟩ := exists_compact_subset hU hy₀
  obtain ⟨C, hC⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn
    (hf.mono (prod_mono hKU le_rfl))
  have hcy : ∀ y ∈ U, Continuous (f y) := fun y hy =>
    continuousOn_univ.mp (hf.comp (continuousOn_const.prodMk continuousOn_id)
      (fun z _ => ⟨hy, mem_univ z⟩))
  refine (continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_).continuousWithinAt
  · filter_upwards [mem_interior_iff_mem_nhds.mp hy₀K] with y hy
    exact (hcy y (hKU hy)).aestronglyMeasurable
  · filter_upwards [mem_interior_iff_mem_nhds.mp hy₀K] with y hy
    exact Eventually.of_forall fun z => hC (y, z) ⟨hy, mem_univ z⟩
  · refine Eventually.of_forall fun z => ?_
    have hat : ContinuousAt (fun p : Y × X => f p.1 p.2) (y₀, z) :=
      hf.continuousAt (prod_mem_nhds (hU.mem_nhds hy₀) univ_mem)
    exact hat.comp (f := fun y => (y, z)) (continuousAt_id.prodMk continuousAt_const)

omit [SecondCountableTopology X] in
/-- A continuous function on a compact space is integrable for a finite measure. -/
theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : X → E} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Eventually.of_forall fun x => hC x (mem_univ x))

/-- Continuity of parametric integrals over a compact space, for integrands continuous on a locally
closed set `O ∩ C` of parameters (`O` open, `C` closed). -/
theorem continuousOn_integral_of_continuousOn_inter {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [FirstCountableTopology Y] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Y → X → E} {O C : Set Y} (hO : IsOpen O) (hC : IsClosed C)
    (hf : ContinuousOn (fun p : Y × X => f p.1 p.2) ((O ∩ C) ×ˢ univ)) :
    ContinuousOn (fun y => ∫ z, f y z ∂μ) (O ∩ C) := by
  intro y₀ hy₀
  obtain ⟨K, hK, hy₀K, hKO⟩ := exists_compact_subset hO hy₀.1
  obtain ⟨B, hB⟩ := ((hK.inter_right hC).prod isCompact_univ).exists_bound_of_continuousOn
    (hf.mono (prod_mono (fun y hy => ⟨hKO hy.1, hy.2⟩) le_rfl))
  have hcy : ∀ y ∈ O ∩ C, Continuous (f y) := fun y hy =>
    continuousOn_univ.mp (hf.comp (continuousOn_const.prodMk continuousOn_id)
      (fun z _ => ⟨hy, mem_univ z⟩))
  have h1 : ∀ᶠ y in 𝓝[O ∩ C] y₀, y ∈ interior K :=
    nhdsWithin_le_nhds (isOpen_interior.mem_nhds hy₀K)
  have hev : ∀ᶠ y in 𝓝[O ∩ C] y₀, y ∈ interior K ∧ y ∈ O ∩ C := h1.and self_mem_nhdsWithin
  refine continuousWithinAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B) ?_
  · filter_upwards [hev] with y hy
    exact (hcy y hy.2).aestronglyMeasurable
  · filter_upwards [hev] with y hy
    exact Eventually.of_forall fun z => hB (y, z) ⟨⟨interior_subset hy.1, hy.2.2⟩, mem_univ z⟩
  · refine Eventually.of_forall fun z => ?_
    exact (hf (y₀, z) ⟨hy₀, mem_univ z⟩).comp (f := fun y => (y, z))
      (continuousWithinAt_id.prodMk continuousWithinAt_const) (fun y hy => ⟨hy, mem_univ z⟩)

end Helpers

/-- `∫₀ᵗ (t − s)^(−β) ds = t^(1−β)/(1−β)` on `(0, t)`, with integrability. -/
theorem integrableOn_sub_rpow {β t : ℝ} (hβ : β < 1) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (t - s) ^ (-β)) (Ioo 0 t) := by
  have h : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-β)) volume 0 t := by
    have h1 := (intervalIntegrable_rpow' (r := -β) (a := t - t) (b := t - 0) (by linarith)).comp_sub_left t
    simpa only [sub_sub_cancel, sub_self, sub_zero] using h1.symm
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp h).mono_set Ioo_subset_Ioc_self

theorem integral_sub_rpow {β t : ℝ} (hβ : β < 1) (ht : 0 < t) :
    ∫ s in Ioo 0 t, (t - s) ^ (-β) = t ^ (1 - β) / (1 - β) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le ht.le,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ (-β)) t, sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : (-β + 1) ≠ 0), sub_zero,
    show -β + 1 = 1 - β by ring]

section Pairing

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [CompactSpace X] [BorelSpace X] in
theorem prod_restrict_Ioo_eq (t : ℝ) :
    μ.prod ((volume.restrict (Ioo (0 : ℝ) t)).prod μ) =
      (μ.prod (volume.prod μ)).restrict (univ ×ˢ (Ioo 0 t ×ˢ univ)) := by
  simp only [← Measure.prod_restrict, Measure.restrict_univ]

omit [CompactSpace X] [BorelSpace X] in
theorem prod_restrict_Ioo_eq' (t : ℝ) :
    (volume.restrict (Ioo (0 : ℝ) t)).prod μ = (volume.prod μ).restrict (Ioo 0 t ×ˢ univ) := by
  simp only [← Measure.prod_restrict, Measure.restrict_univ]

omit [CompactSpace X] in
theorem aestronglyMeasurable_triple {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : X × (ℝ × X) → E} {t : ℝ} (hf : ContinuousOn f (univ ×ˢ (Ioo 0 t ×ˢ univ))) :
    AEStronglyMeasurable f (μ.prod ((volume.restrict (Ioo (0 : ℝ) t)).prod μ)) := by
  rw [prod_restrict_Ioo_eq]
  exact hf.aestronglyMeasurable (MeasurableSet.univ.prod (measurableSet_Ioo.prod MeasurableSet.univ))

omit [CompactSpace X] in
theorem aestronglyMeasurable_double {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : ℝ × X → E} {t : ℝ} (hf : ContinuousOn f (Ioo 0 t ×ˢ univ)) :
    AEStronglyMeasurable f ((volume.restrict (Ioo (0 : ℝ) t)).prod μ) := by
  rw [prod_restrict_Ioo_eq']
  exact hf.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)

variable {K : ℝ → X → X → (V →L[ℝ] V)}

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V] in
theorem continuousOn_triple_norm
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) (t : ℝ) :
    ContinuousOn (fun p : X × (ℝ × X) => ‖K (t - p.2.1) p.1 p.2.2‖) (univ ×ˢ (Ioo 0 t ×ˢ univ)) := by
  refine (hKc.comp (((continuous_const.sub (continuous_fst.comp continuous_snd)).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn) ?_).norm
  intro p hp
  exact ⟨show 0 < t - p.2.1 by linarith [hp.2.1.2], mem_univ _⟩

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V] in
theorem continuousOn_slice_norm
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) (t : ℝ) (x : X) :
    ContinuousOn (fun q : ℝ × X => ‖K (t - q.1) x q.2‖) (Ioo 0 t ×ˢ univ) := by
  refine (hKc.comp ((continuous_const.sub continuous_fst).prodMk
    (continuous_const.prodMk continuous_snd)).continuousOn ?_).norm
  intro q hq
  exact ⟨show 0 < t - q.1 by linarith [hq.1.2], mem_univ _⟩

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V] in
theorem continuous_slice_norm
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {t s : ℝ}
    (hs : s ∈ Ioo 0 t) (x : X) : Continuous fun z => ‖K (t - s) x z‖ := by
  have h : Continuous fun z : X => K (t - s) x z :=
    hKc.comp_continuous (f := fun z : X => ((t - s, x, z) : ℝ × X × X))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun z => ⟨show 0 < t - s by linarith [hs.2], mem_univ _⟩)
  exact h.norm

omit [FiniteDimensional ℝ V] in
theorem integrable_time_norm
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {A β t : ℝ} (hβ : β < 1) (ht : 0 < t)
    (hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A * τ ^ (-β)) (x : X) :
    Integrable (fun s => ∫ z, ‖K (t - s) x z‖ ∂μ) (volume.restrict (Ioo (0 : ℝ) t)) := by
  have hcs : ContinuousOn (fun s => ∫ z, ‖K (t - s) x z‖ ∂μ) (Ioo 0 t) :=
    continuousOn_integral_of_continuousOn μ isOpen_Ioo (continuousOn_slice_norm hKc t x)
  refine Integrable.mono' ((integrableOn_sub_rpow hβ ht).const_mul A)
    (hcs.aestronglyMeasurable measurableSet_Ioo) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
  exact hrow (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ x

omit [FiniteDimensional ℝ V] in
theorem integrable_slice_norm
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {A β t : ℝ} (hβ : β < 1) (ht : 0 < t)
    (hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A * τ ^ (-β)) (x : X) :
    Integrable (fun q : ℝ × X => ‖K (t - q.1) x q.2‖) ((volume.restrict (Ioo (0 : ℝ) t)).prod μ) := by
  have hm := aestronglyMeasurable_double μ (continuousOn_slice_norm hKc t x)
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs => ?_)
    exact integrable_of_continuous μ (continuous_slice_norm hKc hs x)
  · simpa only [norm_norm] using integrable_time_norm μ hKc hβ ht hrow x

omit [FiniteDimensional ℝ V] in
theorem integral_slice_norm_le
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {A β t : ℝ} (hβ : β < 1) (ht : 0 < t)
    (hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A * τ ^ (-β)) (x : X) :
    ∫ q, ‖K (t - q.1) x q.2‖ ∂((volume.restrict (Ioo (0 : ℝ) t)).prod μ) ≤
      A * (t ^ (1 - β) / (1 - β)) := by
  rw [integral_prod _ (integrable_slice_norm μ hKc hβ ht hrow x), ← integral_sub_rpow hβ ht,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on ?_ ((integrableOn_sub_rpow hβ ht).const_mul A) measurableSet_Ioo
    (fun s hs => hrow (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ x)
  exact (integrable_slice_norm μ hKc hβ ht hrow x).integral_prod_left

omit [FiniteDimensional ℝ V] in
theorem integrable_triple_norm
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {A β t : ℝ} (hβ : β < 1) (ht : 0 < t)
    (hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A * τ ^ (-β)) :
    Integrable (fun p : X × (ℝ × X) => ‖K (t - p.2.1) p.1 p.2.2‖)
      (μ.prod ((volume.restrict (Ioo (0 : ℝ) t)).prod μ)) := by
  have hm := aestronglyMeasurable_triple μ (continuousOn_triple_norm hKc t)
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun x => integrable_slice_norm μ hKc hβ ht hrow x, ?_⟩
  refine Integrable.mono' (integrable_const (A * (t ^ (1 - β) / (1 - β)))) hm.norm.integral_prod_right'
    (Eventually.of_forall fun x => ?_)
  simp only [norm_norm]
  rw [Real.norm_of_nonneg (integral_nonneg fun q => norm_nonneg _)]
  exact integral_slice_norm_le μ hKc hβ ht hrow x

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V] in
theorem continuousOn_slice_apply
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {t : ℝ} (x : X)
    {c : ℝ → X → V} (hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 t ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × X => K (t - q.1) x q.2 (c q.1 q.2)) (Ioo 0 t ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : ℝ × X => K (t - q.1) x q.2) (Ioo 0 t ×ˢ univ) := by
    refine hKc.comp ((continuous_const.sub continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd)).continuousOn ?_
    intro q hq
    exact ⟨show 0 < t - q.1 by linarith [hq.1.2], mem_univ _⟩
  exact h1.clm_apply (hc.mono (prod_mono Ioo_subset_Icc_self le_rfl))

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V] in
theorem continuous_slice_apply
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {t s : ℝ}
    (hs : s ∈ Ioo 0 t) (x : X)
    {c : ℝ → X → V} (hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 t ×ˢ univ)) :
    Continuous fun z => K (t - s) x z (c s z) := by
  have h : ContinuousOn (fun q : ℝ × X => K (t - q.1) x q.2 (c q.1 q.2)) (Ioo 0 t ×ˢ univ) :=
    continuousOn_slice_apply hKc x hc
  exact h.comp_continuous (f := fun z : X => ((s, z) : ℝ × X))
    (continuous_const.prodMk continuous_id) (fun z => ⟨hs, mem_univ z⟩)

theorem integrable_time_apply
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {A β t : ℝ} (hβ : β < 1) (ht : 0 < t)
    (hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A * τ ^ (-β)) (x : X)
    {c : ℝ → X → V} (hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 t ×ˢ univ))
    {Mc : ℝ} (hMc : ∀ p ∈ Icc 0 t ×ˢ (univ : Set X), ‖c p.1 p.2‖ ≤ Mc) :
    Integrable (fun s => ∫ z, K (t - s) x z (c s z) ∂μ) (volume.restrict (Ioo (0 : ℝ) t)) := by
  have hcs : ContinuousOn (fun s => ∫ z, K (t - s) x z (c s z) ∂μ) (Ioo 0 t) :=
    continuousOn_integral_of_continuousOn μ isOpen_Ioo (continuousOn_slice_apply hKc x hc)
  refine Integrable.mono' ((integrable_time_norm μ hKc hβ ht hrow x).mul_const Mc)
    (hcs.aestronglyMeasurable measurableSet_Ioo) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs => ?_)
  rw [← MeasureTheory.integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((integrable_of_continuous μ (continuous_slice_norm hKc hs x)).mul_const Mc)
    (Eventually.of_forall fun z => ?_)
  calc ‖K (t - s) x z (c s z)‖ ≤ ‖K (t - s) x z‖ * ‖c s z‖ := (K (t - s) x z).le_opNorm _
    _ ≤ ‖K (t - s) x z‖ * Mc :=
        mul_le_mul_of_nonneg_left (hMc (s, z) ⟨Ioo_subset_Icc_self hs, mem_univ z⟩) (norm_nonneg _)

omit [FiniteDimensional ℝ V] in
theorem integrable_pairing_integrand (P : X → V →L[ℝ] V →L[ℝ] ℝ) (hP : Continuous P) (k : X → V)
    (hk : Continuous k)
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {A β t : ℝ} (hβ : β < 1) (ht : 0 < t)
    (hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A * τ ^ (-β))
    (c : ℝ → X → V) (hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 t ×ˢ univ)) :
    Integrable (fun p : X × (ℝ × X) => P p.1 (K (t - p.2.1) p.1 p.2.2 (c p.2.1 p.2.2)) (k p.1))
      (μ.prod ((volume.restrict (Ioo (0 : ℝ) t)).prod μ)) := by
  obtain ⟨Mc, hMc⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ)
    hP.continuousOn
  obtain ⟨Mk, hMk⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hFc : ContinuousOn (fun p : X × (ℝ × X) => P p.1 (K (t - p.2.1) p.1 p.2.2 (c p.2.1 p.2.2))
      (k p.1)) (univ ×ˢ (Ioo 0 t ×ˢ univ)) := by
    have h1 : ContinuousOn (fun p : X × (ℝ × X) => K (t - p.2.1) p.1 p.2.2)
        (univ ×ˢ (Ioo 0 t ×ˢ univ)) := by
      refine hKc.comp ((continuous_const.sub (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn ?_
      intro p hp
      exact ⟨show 0 < t - p.2.1 by linarith [hp.2.1.2], mem_univ _⟩
    have h2 : ContinuousOn (fun p : X × (ℝ × X) => c p.2.1 p.2.2) (univ ×ˢ (Ioo 0 t ×ˢ univ)) :=
      hc.comp continuous_snd.continuousOn (fun p hp => ⟨Ioo_subset_Icc_self hp.2.1, mem_univ _⟩)
    exact ((hP.comp continuous_fst).continuousOn.clm_apply (h1.clm_apply h2)).clm_apply
      (hk.comp continuous_fst).continuousOn
  refine ((integrable_triple_norm μ hKc hβ ht hrow).const_mul (MP * Mc * Mk)).mono'
    (aestronglyMeasurable_triple μ hFc) ?_
  rw [prod_restrict_Ioo_eq]
  refine (ae_restrict_iff' (MeasurableSet.univ.prod (measurableSet_Ioo.prod MeasurableSet.univ))).mpr
    (Eventually.of_forall fun p hp => ?_)
  have hcp := hMc (p.2.1, p.2.2) ⟨Ioo_subset_Icc_self hp.2.1, mem_univ _⟩
  have hPp := hMP p.1 (mem_univ _)
  have hkp := hMk p.1 (mem_univ _)
  calc ‖P p.1 (K (t - p.2.1) p.1 p.2.2 (c p.2.1 p.2.2)) (k p.1)‖
      ≤ ‖P p.1 (K (t - p.2.1) p.1 p.2.2 (c p.2.1 p.2.2))‖ * ‖k p.1‖ :=
        (P p.1 (K (t - p.2.1) p.1 p.2.2 (c p.2.1 p.2.2))).le_opNorm _
    _ ≤ (‖P p.1‖ * (‖K (t - p.2.1) p.1 p.2.2‖ * ‖c p.2.1 p.2.2‖)) * ‖k p.1‖ := by
        gcongr
        exact ((P p.1).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((K (t - p.2.1) p.1 p.2.2).le_opNorm _) (norm_nonneg _))
    _ ≤ (MP * (‖K (t - p.2.1) p.1 p.2.2‖ * Mc)) * Mk := by
        have hMP0 : 0 ≤ MP := (norm_nonneg _).trans hPp
        have hMc0 : 0 ≤ Mc := (norm_nonneg _).trans hcp
        refine mul_le_mul (mul_le_mul hPp (mul_le_mul_of_nonneg_left hcp (norm_nonneg _))
          (by positivity) hMP0) hkp (norm_nonneg _) (by positivity)
    _ = MP * Mc * Mk * ‖K (t - p.2.1) p.1 p.2.2‖ := by ring

theorem pairing_conv_step (P : X → V →L[ℝ] V →L[ℝ] ℝ) (k : X → V)
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {A β t : ℝ} (hβ : β < 1) (ht : 0 < t)
    (hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A * τ ^ (-β))
    (c : ℝ → X → V) (hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 t ×ˢ univ)) (x : X) :
    P x (∫ s in (0 : ℝ)..t, (∫ z, K (t - s) x z (c s z) ∂μ)) (k x) =
      ∫ s in Ioo 0 t, (∫ z, P x (K (t - s) x z (c s z)) (k x) ∂μ) := by
  obtain ⟨Mc, hMc⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  let L : V →L[ℝ] ℝ := (P x).flip (k x)
  have hL : ∀ v, L v = P x v (k x) := fun v => rfl
  rw [← hL, integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
    ← L.integral_comp_comm (integrable_time_apply μ hKc hβ ht hrow x hc hMc)]
  refine setIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
  rw [← L.integral_comp_comm (integrable_of_continuous μ (continuous_slice_apply hKc hs x hc))]
  rfl

/-- The pairing of a Volterra convolution is integrable in `x`. -/
theorem integrable_pairing_conv (P : X → V →L[ℝ] V →L[ℝ] ℝ) (hP : Continuous P) (k : X → V)
    (hk : Continuous k)
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {A β t : ℝ} (hβ : β < 1) (ht : 0 < t)
    (hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A * τ ^ (-β))
    (c : ℝ → X → V) (hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 t ×ˢ univ)) :
    Integrable (fun x => P x (∫ s in (0 : ℝ)..t, (∫ z, K (t - s) x z (c s z) ∂μ)) (k x)) μ := by
  have hFi := integrable_pairing_integrand μ P hP k hk hKc hβ ht hrow c hc
  refine hFi.integral_prod_left.congr (hFi.prod_right_ae.mono fun x hx => ?_)
  show _ = P x (∫ s in (0 : ℝ)..t, (∫ z, K (t - s) x z (c s z) ∂μ)) (k x)
  rw [pairing_conv_step μ P k hKc hβ ht hrow c hc x]
  exact integral_prod _ hx

/-- **Fubini for the pairing of a Volterra convolution.** -/
theorem pairing_conv (P : X → V →L[ℝ] V →L[ℝ] ℝ) (hP : Continuous P) (k : X → V)
    (hk : Continuous k)
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {A β t : ℝ} (hβ : β < 1) (ht : 0 < t)
    (hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A * τ ^ (-β))
    (c : ℝ → X → V) (hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 t ×ˢ univ)) :
    ∫ x, P x (∫ s in (0 : ℝ)..t, (∫ z, K (t - s) x z (c s z) ∂μ)) (k x) ∂μ =
      ∫ s in (0 : ℝ)..t, (∫ z, (∫ x, P x (K (t - s) x z (c s z)) (k x) ∂μ) ∂μ) := by
  set F : X × (ℝ × X) → ℝ := fun p => P p.1 (K (t - p.2.1) p.1 p.2.2 (c p.2.1 p.2.2)) (k p.1)
    with hFdef
  have hFi : Integrable F (μ.prod ((volume.restrict (Ioo (0 : ℝ) t)).prod μ)) :=
    integrable_pairing_integrand μ P hP k hk hKc hβ ht hrow c hc
  have hstep1 : ∀ x, P x (∫ s in (0 : ℝ)..t, (∫ z, K (t - s) x z (c s z) ∂μ)) (k x) =
      ∫ s in Ioo 0 t, (∫ z, F (x, (s, z)) ∂μ) :=
    pairing_conv_step μ P k hKc hβ ht hrow c hc
  calc _ = ∫ x, (∫ s in Ioo 0 t, (∫ z, F (x, (s, z)) ∂μ)) ∂μ :=
        integral_congr_ae (ae_of_all _ hstep1)
    _ = ∫ x, (∫ q, F (x, q) ∂((volume.restrict (Ioo (0 : ℝ) t)).prod μ)) ∂μ :=
        integral_congr_ae (hFi.prod_right_ae.mono fun x hx => (integral_prod _ hx).symm)
    _ = ∫ q, (∫ x, F (x, q) ∂μ) ∂((volume.restrict (Ioo (0 : ℝ) t)).prod μ) :=
        integral_integral_swap (f := fun x q => F (x, q)) hFi
    _ = ∫ s in Ioo 0 t, (∫ z, (∫ x, F (x, (s, z)) ∂μ) ∂μ) :=
        integral_prod (fun q => ∫ x, F (x, q) ∂μ) hFi.integral_prod_right
    _ = _ := by rw [integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]

end Pairing

end Volterra

end IndexTheory
