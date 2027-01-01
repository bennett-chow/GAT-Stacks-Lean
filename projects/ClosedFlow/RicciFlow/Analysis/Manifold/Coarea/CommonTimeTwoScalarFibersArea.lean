/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.CommonTimeTwoScalarFibers

/-! # Regular fibers selected inside a measurable attained set of positive area

The transverse-disk coverage of `exists_all_row_regular_fibers_eventually_good`
is replaced by a measurable set `A` of attained parameters of measure at
least `κ > 0`. Successive Fubini selections keep, at each stage, the attained
section larger than the bad section plus the remaining energy divided by the
final energy cutoff `L`. The excluded energy has total mass at most `C / L`,
critical values are null, and the bad sets are eventually below `κ / 2`.

No joint measurability of fiber energies in the slicing values is used.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace RicciFlow.Analysis.Manifold.Coarea
universe u

/-- Fubini selection of one section: if the measure of `A` exceeds that of `B`
plus `D / L`, where `D` bounds the integral of `H`, then some section outside a
null set has `A`-measure exceeding its `B`-measure plus `H / L`. -/
theorem exists_section_measure_gt_add_div
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {A B : Set (α × β)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {H : α → ℝ≥0∞} {D L : ℝ≥0∞} (hL : L ≠ 0) (hH : ∫⁻ a, H a ∂μ ≤ D)
    {N : Set α} (hN : μ N = 0) (hlt : μ.prod ν B + D / L < μ.prod ν A) :
    ∃ a ∉ N, ν (Prod.mk a ⁻¹' B) + H a / L < ν (Prod.mk a ⁻¹' A) := by
  by_contra hcon
  push Not at hcon
  have hae : ∀ᵐ a ∂μ, ν (Prod.mk a ⁻¹' A) ≤ ν (Prod.mk a ⁻¹' B) + H a / L := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with a ha using hcon a ha
  have hle : μ.prod ν A ≤ μ.prod ν B + D / L := by
    rw [Measure.prod_apply hA, Measure.prod_apply hB]
    calc ∫⁻ a, ν (Prod.mk a ⁻¹' A) ∂μ ≤ ∫⁻ a, (ν (Prod.mk a ⁻¹' B) + H a / L) ∂μ :=
          lintegral_mono_ae hae
      _ = ∫⁻ a, ν (Prod.mk a ⁻¹' B) ∂μ + (∫⁻ a, H a ∂μ) / L := by
          rw [lintegral_add_left (measurable_measure_prodMk_left hB)]
          simp only [div_eq_mul_inv]
          rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hL)]
      _ ≤ ∫⁻ a, ν (Prod.mk a ⁻¹' B) ∂μ + D / L := by gcongr
  exact absurd hlt (not_lt.mpr hle)

/-- Markov and null-set exclusion inside a set `As` of measure exceeding that of
`Bs` plus `D / L`. -/
theorem exists_mem_avoiding_null_with_energy {K : ℝ → ℝ≥0∞} (hK : Measurable K)
    {D L : ℝ≥0∞} (hL0 : L ≠ 0) (hLt : L ≠ (∞ : ℝ≥0∞)) (hD : ∫⁻ t, K t ≤ D)
    {N As Bs : Set ℝ}
    (hN : volume N = 0) (hlt : volume Bs + D / L < volume As) :
    ∃ t ∈ As, t ∉ Bs ∧ t ∉ N ∧ K t < L := by
  have htail : volume {t | L ≤ K t} ≤ D / L :=
    (meas_ge_le_lintegral_div hK.aemeasurable hL0 hLt).trans (ENNReal.div_le_div_right hD L)
  have hsmall : volume (Bs ∪ (N ∪ {t | L ≤ K t})) < volume As := by
    calc volume (Bs ∪ (N ∪ {t | L ≤ K t})) ≤
          volume Bs + (volume N + volume {t | L ≤ K t}) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ volume Bs + D / L := by rw [hN, zero_add]; gcongr
      _ < volume As := hlt
  have hnsub : ¬ As ⊆ Bs ∪ (N ∪ {t | L ≤ K t}) := fun hs => (measure_mono hs).not_gt hsmall
  obtain ⟨t, ht, hn⟩ := Set.not_subset.mp hnsub
  exact ⟨t, ht, fun h => hn (Or.inl h), fun h => hn (Or.inr (Or.inl h)),
    lt_of_not_ge (fun h => hn (Or.inr (Or.inr h)))⟩

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 2))) H} [I.Boundaryless]

section OneRow
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (s : ℝ) : MeasurableSpace {x : M // f x = s} := borel _
private local instance (f : M → ℝ) (s : ℝ) : BorelSpace {x : M // f x = s} := ⟨rfl⟩

/-- One-row constructor inside a measurable attained set `A`: the selected
parameters lie in `A` and outside `B`, with fiber energy below `L`. -/
theorem exists_regularTimeTwoScalarFiber_in_attained
    (g : ℝ → SmoothRiemannianMetric I M) {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ}
    (hf : ∀ τ ∈ Ioo (T - 2) (T - 1), ContMDiff I 𝓘(ℝ, ℝ) ∞ (f τ))
    (hh : ∀ τ ∈ Ioo (T - 2) (T - 1), ContMDiff I 𝓘(ℝ, ℝ) ∞ (h τ))
    (hw : ∀ τ ∈ Ioo (T - 2) (T - 1), Measurable (w τ))
    {A B : Set (ℝ × (ℝ × ℝ))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : ∀ p ∈ A, p.1 ∈ Ioo (T - 2) (T - 1) ∧ p.2.1 ∈ Ioo (-1 : ℝ) 1 ∧
      p.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ ∃ x : M, f p.1 x = p.2.1 ∧ h p.1 x = p.2.2)
    {C : ℝ≥0} (henergy : (∫⁻ τ in Ioo (T - 2) (T - 1), ∫⁻ x, w τ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g τ)) ≤ C)
    {L : ℝ≥0∞} (hL0 : L ≠ 0) (hLt : L ≠ (∞ : ℝ≥0∞))
    (hlt : volume.prod (volume.prod volume) B + (C : ℝ≥0∞) / L <
      volume.prod (volume.prod volume) A) :
    ∃ z : RegularTimeTwoScalarFiber g f h w T L, (z.time, (z.first, z.second)) ∈ A ∧
      (z.time, (z.first, z.second)) ∉ B := by
  classical
  let J := Ioo (T - 2) (T - 1)
  let ν : Measure (ℝ × ℝ) := volume.prod volume
  have hrestr : (volume.restrict J).prod ν = (volume.prod ν).restrict (J ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ J
  have hAJ : (volume.restrict J).prod ν A = volume.prod ν A := by
    rw [hrestr, Measure.restrict_apply hA, inter_eq_left.mpr]
    intro p hp
    exact ⟨(hAsub p hp).1, mem_univ _⟩
  have hBJ : (volume.restrict J).prod ν B ≤ volume.prod ν B := by
    rw [hrestr]
    exact Measure.restrict_apply_le _ _
  obtain ⟨τ, -, hτ⟩ := exists_section_measure_gt_add_div (μ := volume.restrict J) (ν := ν)
    hA hB (H := fun τ => ∫⁻ x, w τ x ∂riemannianVolumeMeasure (I := I) (M := M) (g τ))
    (D := C) hL0 henergy (N := ∅) measure_empty
    (by rw [hAJ]; exact (add_le_add hBJ le_rfl).trans_lt hlt)
  obtain ⟨q, hq⟩ := nonempty_of_measure_ne_zero (ne_bot_of_gt hτ)
  have hτJ : τ ∈ J := (hAsub _ hq).1
  have hfτ := hf τ hτJ
  have hhτ := hh τ hτJ
  have hwτ := hw τ hτJ
  obtain ⟨hmH, heH⟩ := coarea_regular_points_inverse_gradient (g τ) hfτ hwτ
  have hH : (∫⁻ s : ℝ, ∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) (f τ) x ≠ 0} ∩ {x | f τ x = s},
      w τ x / ENNReal.ofReal (Real.sqrt ((g τ).inner x (gradientFun (g τ) (f τ) x)
        (gradientFun (g τ) (f τ) x))) ∂riemannianHausdorffMeasure (g τ) (n + 1)) ≤
      ∫⁻ x, w τ x ∂riemannianVolumeMeasure (I := I) (M := M) (g τ) :=
    heH.symm.le.trans (setLIntegral_le_lintegral _ _)
  obtain ⟨N, _, hN, _, _, hregular, _⟩ :=
    RicciFlow.Analysis.Manifold.exists_compact_null_regular_values hfτ
      (HasCompactSupport.of_compactSpace (f τ)) 0
  obtain ⟨s, hsN, hs⟩ := exists_section_measure_gt_add_div (μ := volume) (ν := volume)
    (measurable_prodMk_left hA) (measurable_prodMk_left hB) hL0 hH hN hτ
  let hreg := hregular s hsN
  let _ := regularLevelChartedSpace hfτ s hreg
  let _ := regularLevelIsManifold hfτ s hreg
  let _ : CompactSpace {x : M // f τ x = s} :=
    isCompact_iff_compactSpace.mp (isClosed_eq hfτ.continuous continuous_const).isCompact
  let gL := regularLevelMetric (g τ) hfτ s hreg
  have hlevel : (∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) (f τ) x ≠ 0} ∩ {x | f τ x = s},
      w τ x / ENNReal.ofReal (Real.sqrt ((g τ).inner x (gradientFun (g τ) (f τ) x)
        (gradientFun (g τ) (f τ) x))) ∂riemannianHausdorffMeasure (g τ) (n + 1)) =
      ∫⁻ x : {x : M // f τ x = s}, w τ x.1 / ENNReal.ofReal
        (Real.sqrt ((g τ).inner x.1 (gradientFun (g τ) (f τ) x.1)
          (gradientFun (g τ) (f τ) x.1)))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
          (M := {x : M // f τ x = s}) gL := by
    have hsub : {x | f τ x = s} ⊆ {x | mfderiv I 𝓘(ℝ, ℝ) (f τ) x ≠ 0} :=
      fun x hx => hreg x hx
    rw [inter_eq_right.mpr hsub]
    have hmweight : Measurable (fun x => w τ x / ENNReal.ofReal
        (Real.sqrt ((g τ).inner x (gradientFun (g τ) (f τ) x) (gradientFun (g τ) (f τ) x)))) :=
      hwτ.div (ENNReal.continuous_ofReal.comp
        (continuous_metricGradientNorm (g τ) hfτ)).measurable
    have hmap := map_regularLevel_volume_eq_hausdorff (g τ) hfτ s hreg
    rw [← hmap, lintegral_map hmweight continuous_subtype_val.measurable]
  let hL : {x : M // f τ x = s} → ℝ := h τ ∘ Subtype.val
  have hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) ∞ hL :=
    hhτ.comp (contMDiff_regularLevelInclusion hfτ s hreg)
  obtain ⟨hmK, heK⟩ := coarea_fixed_regular_level_inverse_spatial_gram (g τ) hfτ hhτ s hreg hwτ
  have hD : (∫⁻ t : ℝ, ∫⁻ x in {x : {x : M // f τ x = s} |
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) hL x ≠ 0} ∩ {x | hL x = t},
      w τ x.1 / ENNReal.ofReal (Real.sqrt (spatialTwoScalarGram (g τ) (f τ) (h τ) x.1).det)
        ∂riemannianHausdorffMeasure gL n) ≤
      ∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) (f τ) x ≠ 0} ∩ {x | f τ x = s},
        w τ x / ENNReal.ofReal (Real.sqrt ((g τ).inner x (gradientFun (g τ) (f τ) x)
          (gradientFun (g τ) (f τ) x))) ∂riemannianHausdorffMeasure (g τ) (n + 1) := by
    dsimp only [hL, gL]
    simp only [Function.comp_apply]
    rw [← heK, hlevel]
    exact setLIntegral_le_lintegral _ _
  obtain ⟨N', _, hN', _, _, htregular, _⟩ :=
    RicciFlow.Analysis.Manifold.exists_compact_null_regular_values hhL
      (HasCompactSupport.of_compactSpace hL) 0
  obtain ⟨t, htA, htB, htN, htK⟩ := exists_mem_avoiding_null_with_energy hmK hL0 hLt hD hN' hs
  obtain ⟨-, hs1, ht1, hne⟩ := hAsub (τ, (s, t)) htA
  refine ⟨⟨τ, hτJ, s, hs1, t, ht1, hfτ, hhτ, hreg, hne, htregular t htN, ?_⟩, htA, htB⟩
  have hsub : {x | hL x = t} ⊆ {x | mfderiv
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) hL x ≠ 0} :=
    fun x hx => htregular t htN x hx
  dsimp only [hL] at hsub
  simp only [Function.comp_apply] at hsub
  rw [inter_eq_right.mpr hsub] at htK
  exact htK

end OneRow

/-- With `L₀ = 2 (C + 1) / κ`, the energy share `C / (L₀ + 2)` is below `κ / 2`. -/
theorem energy_share_lt_half {C κ : ℝ≥0} (hκ : 0 < κ) :
    (C : ℝ≥0∞) / (((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) + 2) < (κ : ℝ≥0∞) / 2 := by
  have hL₀ : (2 * (C + 1) / κ : ℝ≥0) ≠ 0 := by positivity
  have hq : C / (2 * (C + 1) / κ) < κ / 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have hκr : (0 : ℝ) < κ := hκ
    have hC : (0 : ℝ) ≤ C := C.2
    rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (C : ℝ≥0∞) / (((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) + 2)
      ≤ (C : ℝ≥0∞) / ((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.div_le_div_left le_self_add _
    _ = ((C / (2 * (C + 1) / κ) : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_div hL₀).symm
    _ < ((κ / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hq
    _ = (κ : ℝ≥0∞) / 2 := by
        rw [ENNReal.coe_div (by norm_num)]
        norm_num

section AllRows
variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel _
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- A SINGLE regular, nonempty, bounded-energy fiber on EVERY row, selected
inside a measurable attained set of measure at least `κ`. Each fixed test
holds eventually on this same sequence, and every selected fiber meets the
fixed potential sublevel recorded by the attained set. -/
theorem exists_all_row_regular_fibers_eventually_good_of_area
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (M i))
    (f h potential : ∀ i, ℝ → M i → ℝ) (w : ∀ i, ℝ → M i → ℝ≥0∞)
    (T : ℕ → ℝ) (Good : ∀ i, ℕ → ℝ → M i → Prop) (F₀ : ℝ)
    (hf : ∀ i τ, τ ∈ Ioo (T i - 2) (T i - 1) → ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i τ))
    (hh : ∀ i τ, τ ∈ Ioo (T i - 2) (T i - 1) → ContMDiff I 𝓘(ℝ, ℝ) ∞ (h i τ))
    (hw : ∀ i τ, τ ∈ Ioo (T i - 2) (T i - 1) → Measurable (w i τ))
    (A : ℕ → Set (ℝ × (ℝ × ℝ))) (hA : ∀ i, MeasurableSet (A i))
    (hAsub : ∀ i p, p ∈ A i → p.1 ∈ Ioo (T i - 2) (T i - 1) ∧ p.2.1 ∈ Ioo (-1 : ℝ) 1 ∧
      p.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ ∃ x : M i, f i p.1 x = p.2.1 ∧ h i p.1 x = p.2.2 ∧
        potential i p.1 x ≤ F₀)
    {κ : ℝ≥0} (hκ : 0 < κ)
    (harea : ∀ i, (κ : ℝ≥0∞) ≤ (volume.prod (volume.prod volume)) (A i))
    (B : ℕ → ℕ → Set (ℝ × (ℝ × ℝ)))
    (hB : ∀ i m, MeasurableSet (B i m))
    (hsmall : ∀ m, Tendsto (fun i => (volume.prod (volume.prod volume)) (B i m))
      atTop (𝓝 0))
    (hbad : ∀ i m τ, τ ∈ Ioo (T i - 2) (T i - 1) → ∀ x,
      f i τ x ∈ Ioo (-1 : ℝ) 1 → h i τ x ∈ Ioo (-1 : ℝ) 1 →
      ¬ Good i m τ x → (τ, (f i τ x, h i τ x)) ∈ B i m)
    {C : ℝ≥0} (henergy : ∀ i, (∫⁻ τ in Ioo (T i - 2) (T i - 1), ∫⁻ x, w i τ x
      ∂riemannianVolumeMeasure (I := I) (M := M i) (g i τ)) ≤ C) :
    ∃ z : ∀ i, RegularTimeTwoScalarFiber (g i) (f i) (h i) (w i) (T i)
        (((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) + 2),
      (∀ i, ∃ x : M i, f i (z i).time x = (z i).first ∧
        h i (z i).time x = (z i).second ∧ potential i (z i).time x ≤ F₀) ∧
      ∀ m, ∀ᶠ i in atTop, ∀ x : M i,
        f i (z i).time x = (z i).first → h i (z i).time x = (z i).second →
          Good i m (z i).time x := by
  classical
  let μ : Measure (ℝ × (ℝ × ℝ)) := volume.prod (volume.prod volume)
  let L : ℝ≥0∞ := ((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) + 2
  have hL0 : L ≠ 0 := by simp [L]
  have hLt : L ≠ (∞ : ℝ≥0∞) := by simp [L]
  have hκ2 : (0 : ℝ≥0∞) < (κ : ℝ≥0∞) / 2 :=
    ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hκ.ne')
  have hCL : (C : ℝ≥0∞) / L < (κ : ℝ≥0∞) / 2 := energy_share_lt_half hκ
  have hfinite (j : ℕ) : ∀ᶠ i in atTop,
      (∑ m ∈ Finset.range (j + 1), μ (B i m)) < (κ : ℝ≥0∞) / 2 := by
    have ht := tendsto_finsetSum (Finset.range (j + 1)) (fun m _ => hsmall m)
    have ht' : Tendsto (fun i => ∑ m ∈ Finset.range (j + 1), μ (B i m))
        atTop (𝓝 0) := by simpa only [Finset.sum_const_zero] using ht
    exact ht'.eventually (isOpen_Iio.mem_nhds hκ2)
  obtain ⟨d, hd, hdi⟩ := RicciFlow.Analysis.exists_finite_test_depth_tendsto_atTop
    (fun j i => (∑ m ∈ Finset.range (j + 1), μ (B i m)) < (κ : ℝ≥0∞) / 2) hfinite
  let U (i : ℕ) := ⋃ m ∈ Finset.range (d i + 1), B i m
  have hUm (i : ℕ) : MeasurableSet (U i) :=
    MeasurableSet.biUnion (Finset.countable_toSet _) (fun m _ => hB i m)
  have hUi (i : ℕ) : μ (U i) ≤ ∑ m ∈ Finset.range (d i + 1), μ (B i m) :=
    measure_biUnion_finset_le _ _
  have hchoose (i : ℕ) (S : Set (ℝ × (ℝ × ℝ))) (hS : MeasurableSet S)
      (hSs : μ S < (κ : ℝ≥0∞) / 2) :=
    exists_regularTimeTwoScalarFiber_in_attained (g i) (hf i) (hh i) (hw i) (hA i) hS
      (fun p hp => by
        obtain ⟨h1, h2, h3, x, hx1, hx2, -⟩ := hAsub i p hp
        exact ⟨h1, h2, h3, x, hx1, hx2⟩)
      (henergy i) hL0 hLt
      (((ENNReal.add_lt_add hSs hCL).trans_eq (ENNReal.add_halves _)).trans_le (harea i))
  have hempty : μ ∅ < (κ : ℝ≥0∞) / 2 := by rw [measure_empty]; exact hκ2
  let z (i : ℕ) := if hi : μ (U i) < (κ : ℝ≥0∞) / 2
    then (hchoose i (U i) (hUm i) hi).choose
    else (hchoose i ∅ MeasurableSet.empty hempty).choose
  have hzA (i : ℕ) : ((z i).time, ((z i).first, (z i).second)) ∈ A i := by
    by_cases hi : μ (U i) < (κ : ℝ≥0∞) / 2
    · have he : z i = (hchoose i (U i) (hUm i) hi).choose := dite_eq_left hi
      rw [he]
      exact (hchoose i (U i) (hUm i) hi).choose_spec.1
    · have he : z i = (hchoose i ∅ MeasurableSet.empty hempty).choose := dite_eq_right hi
      rw [he]
      exact (hchoose i ∅ MeasurableSet.empty hempty).choose_spec.1
  refine ⟨z, ?_, ?_⟩
  · intro i
    obtain ⟨-, -, -, x, hx1, hx2, hx3⟩ := hAsub i _ (hzA i)
    exact ⟨x, hx1, hx2, hx3⟩
  · intro m
    have hg : ∀ᶠ i in atTop, μ (U i) < (κ : ℝ≥0∞) / 2 :=
      hdi.mono fun i hi => (hUi i).trans_lt (hi (d i) le_rfl)
    filter_upwards [hg, hd.eventually (eventually_ge_atTop m)] with i hi hmi x hx₁ hx₂
    have havoid : ((z i).time, ((z i).first, (z i).second)) ∉ U i := by
      have he : z i = (hchoose i (U i) (hUm i) hi).choose := dite_eq_left hi
      rw [he]
      exact (hchoose i (U i) (hUm i) hi).choose_spec.2
    by_contra hn
    apply havoid
    apply mem_iUnion₂.mpr
    refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
    simpa only [hx₁, hx₂] using hbad i m (z i).time (z i).time_mem x
      (by rw [hx₁]; exact (z i).first_mem) (by rw [hx₂]; exact (z i).second_mem) hn
end AllRows

end RicciFlow.Analysis.Manifold.Coarea
