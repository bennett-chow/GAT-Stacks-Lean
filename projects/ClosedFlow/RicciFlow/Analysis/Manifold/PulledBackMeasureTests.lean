/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.ParamDensityTransfer
import Mathlib.Topology.PartitionOfUnity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Test convergence of pulled back weighted volumes

Let `Fᵢ : N → Mᵢ` be `C¹` maps, measurable embeddings on open sets `Uᵢ ⊆ N` exhausting `N`, and
let `μᵢ = ρᵢ dvol_{gᵢ}` on `Mᵢ`. The pulled back measures `νᵢ = (Fᵢ|_{Uᵢ})^* μᵢ`, pushed into
`N`, converge on compactly supported continuous tests to `ρ₀ dvol_{g₀}` as soon as
`ρᵢ ∘ Fᵢ → ρ₀` locally uniformly and, in every chart `c` of `N`, the parametric densities
`√det((Fᵢ ∘ c⁻¹)^* gᵢ) → √det((c⁻¹)^* g₀)` locally uniformly
(`tendsto_integral_pullback_withDensity`).

The proof: a partition of unity subordinate to chart domains reduces to a test `h` supported in
one chart (`tendsto_integral_of_local`). There the area formula
(`integral_image_eq_integral_paramDensity_smul`) writes `∫ h dνᵢ` and `∫ h ρ₀ dvol_{g₀}` as
integrals over one compact coordinate set `T` (`integral_pullback_eq_chart`,
`integral_withDensity_eq_chart`), whose integrands converge uniformly on `T`.

The model space `E` of the `Mᵢ` and the model space `E'` of `N` are identified by
`modelEquiv`, which preserves the model Haar measures.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Manifold.ParamDensityTransfer
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Analysis.Manifold.PulledBackTests

/-! ## Uniform convergence and integrals -/

/-- **Uniform convergence on a set of finite measure gives convergence of the set integrals.** -/
theorem tendsto_setIntegral_of_tendstoUniformlyOn {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {T : Set α} (hT : μ T < ⊤) {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hu : TendstoUniformlyOn f f₀ atTop T) (hf : ∀ᶠ i in atTop, IntegrableOn (f i) T μ)
    (hf₀ : IntegrableOn f₀ T μ) :
    Tendsto (fun i => ∫ x in T, f i x ∂μ) atTop (𝓝 (∫ x in T, f₀ x ∂μ)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hC : 0 < μ.real T + 1 := by positivity
  have hδ : 0 < ε / (μ.real T + 1) := div_pos hε hC
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu _ hδ, hf] with i hi hfi
  rw [dist_eq_norm, ← integral_sub hfi hf₀]
  have hle : ‖∫ x in T, (f i x - f₀ x) ∂μ‖ ≤ ε / (μ.real T + 1) * μ.real T :=
    norm_setIntegral_le_of_norm_le_const hT fun x hx => by
      have h1 := hi x hx
      rw [dist_comm, dist_eq_norm] at h1
      exact h1.le
  have h2 : ε / (μ.real T + 1) * μ.real T < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hC]
    nlinarith [measureReal_nonneg (μ := μ) (s := T)]
  exact hle.trans_lt h2

/-- **Products of uniformly convergent families with bounded limits converge uniformly.** -/
theorem tendstoUniformlyOn_mul_of_bounded {α : Type*} {T : Set α} {a b : ℕ → α → ℝ}
    {a₀ b₀ : α → ℝ} (ha : TendstoUniformlyOn a a₀ atTop T)
    (hb : TendstoUniformlyOn b b₀ atTop T) {A B : ℝ} (hA : ∀ x ∈ T, |a₀ x| ≤ A)
    (hB : ∀ x ∈ T, |b₀ x| ≤ B) :
    TendstoUniformlyOn (fun i x => a i x * b i x) (fun x => a₀ x * b₀ x) atTop T := by
  rw [Metric.tendstoUniformlyOn_iff] at ha hb ⊢
  intro ε hε
  have hC0 : 0 < |A| + |B| + 2 := by positivity
  set δ := min 1 (ε / (|A| + |B| + 2)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hC0)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (|A| + |B| + 2) ≤ ε := by
    have h := min_le_right 1 (ε / (|A| + |B| + 2))
    calc δ * (|A| + |B| + 2) ≤ ε / (|A| + |B| + 2) * (|A| + |B| + 2) := by gcongr
      _ = ε := div_mul_cancel₀ _ hC0.ne'
  filter_upwards [ha _ hδ, hb _ hδ] with i hai hbi x hx
  have h1 := hai x hx
  have h2 := hbi x hx
  rw [Real.dist_eq] at h1 h2 ⊢
  have hAx : |a₀ x| ≤ |A| := (hA x hx).trans (le_abs_self A)
  have hBx : |b₀ x| ≤ |B| := (hB x hx).trans (le_abs_self B)
  have hai' : |a i x| ≤ |A| + 1 := by
    have := abs_sub_abs_le_abs_sub (a i x) (a₀ x)
    rw [abs_sub_comm] at this
    linarith
  have key : a₀ x * b₀ x - a i x * b i x =
      (a₀ x - a i x) * b₀ x + a i x * (b₀ x - b i x) := by ring
  rw [key]
  calc |(a₀ x - a i x) * b₀ x + a i x * (b₀ x - b i x)|
      ≤ |a₀ x - a i x| * |b₀ x| + |a i x| * |b₀ x - b i x| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ δ * |B| + (|A| + 1) * δ :=
        add_le_add (mul_le_mul h1.le hBx (abs_nonneg _) hδ.le)
          (mul_le_mul hai' h2.le (abs_nonneg _) (by positivity))
    _ < δ * (|A| + |B| + 2) := by nlinarith [abs_nonneg A, abs_nonneg B]
    _ ≤ ε := hδ2

/-- `|max r 0| ≤ |r|`. -/
theorem abs_max_zero_le (r : ℝ) : |max r 0| ≤ |r| := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, abs_zero]
    exact abs_nonneg r
  · rw [max_eq_left h]

/-! ## Localization by a partition of unity -/

/-- A continuous compactly supported function is integrable for a measure that is finite on
its support. -/
theorem integrable_of_measure_tsupport_lt_top {N : Type*} [TopologicalSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace N] {μ : Measure N} {φ : N → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hμ : μ (tsupport φ) < ⊤) :
    Integrable φ μ := by
  have : IsFiniteMeasure (μ.restrict (tsupport φ)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 : IntegrableOn φ (tsupport φ) μ := hφ.integrable_of_hasCompactSupport hc
  exact h1.integrable_of_forall_notMem_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport hx

/-- **Localization of test convergence.** If `∫ h dνᵢ → ∫ h dν₀` for every continuous
compactly supported test supported in one of the open sets `V x₀ ∋ x₀`, and the measures are
eventually finite on compacta, then the convergence holds for every continuous compactly
supported test (finite partition of unity subordinate to the `V x₀`). -/
theorem tendsto_integral_of_local {N : Type*} [TopologicalSpace N] [T2Space N]
    [LocallyCompactSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
    (V : N → Set N) (hV : ∀ x, IsOpen (V x)) (hxV : ∀ x, x ∈ V x)
    (ν : ℕ → Measure N) (ν₀ : Measure N) (hν₀ : ∀ K, IsCompact K → ν₀ K < ⊤)
    (hν : ∀ K, IsCompact K → ∀ᶠ i in atTop, ν i K < ⊤)
    (hloc : ∀ (x₀ : N) (h : N → ℝ), Continuous h → HasCompactSupport h → tsupport h ⊆ V x₀ →
      Tendsto (fun i => ∫ x, h x ∂ν i) atTop (𝓝 (∫ x, h x ∂ν₀)))
    (h : N → ℝ) (hh : Continuous h) (hc : HasCompactSupport h) :
    Tendsto (fun i => ∫ x, h x ∂ν i) atTop (𝓝 (∫ x, h x ∂ν₀)) := by
  have hK : IsCompact (tsupport h) := hc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV (fun x _ => mem_iUnion.2 ⟨x, hxV x⟩)
  let s : Fin t.card → Set N := fun j => V (t.equivFin.symm j)
  have hcover : tsupport h ⊆ ⋃ j, s j := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
    refine mem_iUnion.2 ⟨t.equivFin ⟨i, hi⟩, ?_⟩
    simp only [s, Equiv.symm_apply_apply]
    exact hyi
  obtain ⟨f, hfs, hf1, -, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun j => hV _) hK hcover
  have hsum : ∀ x, h x = ∑ j, f j x * h x := by
    intro x
    by_cases hx : x ∈ tsupport h
    · rw [← Finset.sum_mul]
      have h1 : ∑ j, f j x = 1 := by simpa using hf1 hx
      rw [h1, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hpiece : ∀ j, Continuous fun x => f j x * h x := fun j => (f j).continuous.mul hh
  have hpc : ∀ j, HasCompactSupport fun x => f j x * h x := fun j =>
    hc.mul_left (f := ⇑(f j))
  have hint : ∀ μ : Measure N, μ (tsupport h) < ⊤ →
      ∫ x, h x ∂μ = ∑ j, ∫ x, f j x * h x ∂μ := by
    intro μ hμ
    calc ∫ x, h x ∂μ = ∫ x, ∑ j, f j x * h x ∂μ := integral_congr_ae (Eventually.of_forall hsum)
      _ = ∑ j, ∫ x, f j x * h x ∂μ := integral_finsetSum _ fun j _ =>
        integrable_of_measure_tsupport_lt_top (hpiece j) (hpc j)
          ((measure_mono tsupport_mul_subset_right).trans_lt hμ)
  have hev : ∀ᶠ i in atTop, ∫ x, h x ∂ν i = ∑ j, ∫ x, f j x * h x ∂ν i := by
    filter_upwards [hν _ hc] with i hi
    exact hint _ hi
  rw [hint ν₀ (hν₀ _ hc)]
  exact (tendsto_finsetSum _ fun j _ => hloc (t.equivFin.symm j) _ (hpiece j) (hpc j)
    (tsupport_mul_subset_left.trans (hfs j))).congr' (EventuallyEq.symm hev)

/-! ## The chart formulas -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]
  [T2Space P] [SigmaCompactSpace P]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace E' := borel E'
private local instance : BorelSpace E' := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace P := borel P
private local instance : BorelSpace P := ⟨rfl⟩

omit [T2Space N] [SigmaCompactSpace N] [T2Space P] [SigmaCompactSpace P] in
/-- **Integrals against a pulled back measure.** For a measurable embedding `F|_U` and a
function `h` vanishing outside `S`, `∫ h d(F|_U)^* μ = ∫_{F(S)} h ∘ (F|_U)⁻¹ dμ`, with
the inverse extended by zero. -/
theorem integral_map_comap_eq {U : Set N} (hUm : MeasurableSet U) {F : N → P}
    (hemb : MeasurableEmbedding (U.domRestrict F)) (μ : Measure P) (h : N → ℝ)
    {S : Set N} (hS : ∀ x ∉ S, h x = 0) :
    ∫ x, h x ∂(Measure.map Subtype.val (μ.comap (U.domRestrict F))) =
      ∫ y in F '' S, Function.extend (U.domRestrict F) (fun x : U => h x) 0 y ∂μ := by
  set G := Function.extend (U.domRestrict F) (fun x : U => h x) 0 with hGdef
  have hG : ∀ x : U, G (U.domRestrict F x) = h x := fun x =>
    hemb.injective.extend_apply _ _ x
  have hout : ∀ y, y ∉ F '' S → G y = 0 := by
    intro y hy
    by_cases hr : ∃ x : U, U.domRestrict F x = y
    · obtain ⟨x, rfl⟩ := hr
      rw [hG]
      exact hS x fun hx => hy ⟨x, hx, rfl⟩
    · rw [hGdef, Function.extend_apply' _ _ _ hr, Pi.zero_apply]
  have hout' : ∀ y, y ∉ range (U.domRestrict F) → G y = 0 := by
    intro y hy
    rw [hGdef, Function.extend_apply' _ _ _ hy, Pi.zero_apply]
  rw [(MeasurableEmbedding.subtype_coe hUm).integral_map]
  calc ∫ x : U, h x ∂(μ.comap (U.domRestrict F))
      = ∫ x : U, G (U.domRestrict F x) ∂(μ.comap (U.domRestrict F)) := by simp only [hG]
    _ = ∫ y, G y ∂(Measure.map (U.domRestrict F) (μ.comap (U.domRestrict F))) :=
        (hemb.integral_map G).symm
    _ = ∫ y in range (U.domRestrict F), G y ∂μ := by rw [hemb.map_comap]
    _ = ∫ y in F '' S, G y ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hout').trans
          (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm

omit [FiniteDimensional ℝ E'] [T2Space N] [SigmaCompactSpace N] in
/-- **The chart formula for a pulled back weighted volume.** Let `F` be `C¹` on an open `U`,
with `F|_U` a measurable embedding, let `ρ` be measurable on `P` and let `h` be continuous and
vanish outside a compact `S ⊆ U` inside the chart domain of `c = chartAt x₀`. Then
`∫ h d(F|_U)^*(ρ dvol_g) = ∫_T √det((F ∘ c⁻¹ ∘ e)^* g) · ρ⁺(F(c⁻¹ e z)) h(c⁻¹ e z) dz`
over `T = e⁻¹(c(S))`, where `ρ⁺ = max ρ 0`. -/
theorem integral_pullback_eq_chart (g : SmoothRiemannianMetric 𝓘(ℝ, E) P) (ρ : P → ℝ)
    (hρ : Measurable ρ) {U : Set N} (hU : IsOpen U) {F : N → P}
    (hemb : MeasurableEmbedding (U.domRestrict F)) (hF : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) 1 F U)
    (e : E ≃L[ℝ] E') (x₀ : N) (h : N → ℝ) (hh : Continuous h) {S : Set N} (hS : IsCompact S)
    (hSU : S ⊆ U) (hSc : S ⊆ (chartAt E' x₀).source) (hhS : ∀ x ∉ S, h x = 0) :
    ∫ x, h x ∂(Measure.map Subtype.val
      (((riemannianVolumeMeasure 𝓘(ℝ, E) P g).withDensity
        fun y => ENNReal.ofReal (ρ y)).comap (U.domRestrict F))) =
      ∫ z in e ⁻¹' (chartAt E' x₀ '' S),
        paramDensity (I := 𝓘(ℝ, E)) g (F ∘ (chartAt E' x₀).symm ∘ e) z *
          (max (ρ (F ((chartAt E' x₀).symm (e z)))) 0 * h ((chartAt E' x₀).symm (e z)))
        ∂(modelHaar (E := E)) := by
  set c := chartAt E' x₀ with hc
  have hcS : IsCompact (c '' S) := hS.image_of_continuousOn (c.continuousOn.mono hSc)
  have hT : MeasurableSet (e ⁻¹' (c '' S)) := e.continuous.measurable hcS.isClosed.measurableSet
  have hTS : ∀ z ∈ e ⁻¹' (c '' S), c.symm (e z) ∈ S := by
    rintro z ⟨x, hx, hxz⟩
    rw [← hxz, c.left_inv (hSc hx)]
    exact hx
  have himg : (F ∘ c.symm ∘ e) '' (e ⁻¹' (c '' S)) = F '' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hTS z hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.symm (c x), ?_, ?_⟩
      · change e (e.symm (c x)) ∈ c '' S
        rw [e.apply_symm_apply]
        exact ⟨x, hx, rfl⟩
      · simp only [Function.comp_apply, e.apply_symm_apply, c.left_inv (hSc hx)]
  have hV : IsOpen (e ⁻¹' (c.target ∩ c.symm ⁻¹' U)) :=
    (c.isOpen_inter_preimage_symm hU).preimage e.continuous
  have hTV : e ⁻¹' (c '' S) ⊆ e ⁻¹' (c.target ∩ c.symm ⁻¹' U) := by
    rintro z ⟨x, hx, hxz⟩
    change e z ∈ c.target ∩ c.symm ⁻¹' U
    rw [← hxz]
    exact ⟨c.map_source (hSc hx), by rw [mem_preimage, c.left_inv (hSc hx)]; exact hSU hx⟩
  have hcs : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E') 1 c.symm c.target :=
    (contMDiffOn_chart_symm (n := ∞)).of_le (by simp)
  have he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') 1 e (e ⁻¹' (c.target ∩ c.symm ⁻¹' U)) :=
    e.contDiff.contMDiff.contMDiffOn
  have hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (F ∘ c.symm ∘ e)
      (e ⁻¹' (c.target ∩ c.symm ⁻¹' U)) :=
    hF.comp (hcs.comp he fun z hz => hz.1) fun z hz => hz.2
  have hinj : InjOn (F ∘ c.symm ∘ e) (e ⁻¹' (c '' S)) := by
    intro z₁ h₁ z₂ h₂ h12
    have hU₁ := hSU (hTS z₁ h₁)
    have hU₂ := hSU (hTS z₂ h₂)
    have h3 : c.symm (e z₁) = c.symm (e z₂) := congrArg Subtype.val (hemb.injective
      (show U.domRestrict F ⟨_, hU₁⟩ = U.domRestrict F ⟨_, hU₂⟩ from h12))
    have h4 : e z₁ = e z₂ := c.symm.injOn (by simpa using (hTV h₁).1)
      (by simpa using (hTV h₂).1) h3
    exact e.injective h4
  have hFS : MeasurableSet (F '' S) :=
    (hS.image_of_continuousOn (hF.continuousOn.mono hSU)).isClosed.measurableSet
  rw [integral_map_comap_eq hU.measurableSet hemb _ h hhS]
  set G := Function.extend (U.domRestrict F) (fun x : U => h x) 0 with hGdef
  have hGm : Measurable G :=
    hemb.measurable_extend (hh.measurable.comp measurable_subtype_coe) measurable_const
  have hw : (fun y => ENNReal.ofReal (ρ y)) = fun y => ((ρ y).toNNReal : ℝ≥0∞) := rfl
  rw [hw, setIntegral_withDensity_eq_setIntegral_smul₀ hρ.real_toNNReal.aemeasurable G hFS]
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']
  have key := integral_image_eq_integral_paramDensity_smul g hV hT hTV hf hinj
    (fun y => max (ρ y) 0 * G y)
    (((hρ.max measurable_const).mul hGm).aestronglyMeasurable)
  rw [himg] at key
  rw [key]
  refine setIntegral_congr_fun hT fun z hz => ?_
  have hz' := hSU (hTS z hz)
  have hGz : G (F (c.symm (e z))) = h (c.symm (e z)) :=
    hemb.injective.extend_apply (fun x : U => h x) 0 ⟨_, hz'⟩
  simp only [smul_eq_mul, Function.comp_apply, hGz]

/-- **The chart formula for a weighted volume.** For `h` continuous vanishing outside a compact
`S` in the chart domain of `c = chartAt x₀`, and a linear identification `e : E ≃ E'` preserving
the model Haar measures,
`∫ h ρ dvol_{g₀} = ∫_T √det((c⁻¹)^* g₀)(e z) · ρ⁺(c⁻¹ e z) h(c⁻¹ e z) dz`, `T = e⁻¹(c(S))`. -/
theorem integral_withDensity_eq_chart (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E') N) (ρ₀ : N → ℝ)
    (hρ₀ : Measurable ρ₀) (e : E ≃L[ℝ] E')
    (he : Measure.map e (modelHaar (E := E)) = modelHaar (E := E')) (x₀ : N) (h : N → ℝ)
    (hh : Continuous h) {S : Set N} (hS : IsCompact S) (hSc : S ⊆ (chartAt E' x₀).source)
    (hhS : ∀ x ∉ S, h x = 0) :
    ∫ x, h x ∂((riemannianVolumeMeasure 𝓘(ℝ, E') N g₀).withDensity
      fun x => ENNReal.ofReal (ρ₀ x)) =
      ∫ z in e ⁻¹' (chartAt E' x₀ '' S),
        paramDensity (I := 𝓘(ℝ, E')) g₀ (chartAt E' x₀).symm (e z) *
          (max (ρ₀ ((chartAt E' x₀).symm (e z))) 0 * h ((chartAt E' x₀).symm (e z)))
        ∂(modelHaar (E := E)) := by
  set c := chartAt E' x₀ with hc
  have hcS : IsCompact (c '' S) := hS.image_of_continuousOn (c.continuousOn.mono hSc)
  have hcSm : MeasurableSet (c '' S) := hcS.isClosed.measurableSet
  have hcsub : c '' S ⊆ c.target := image_subset_iff.2 fun x hx => c.map_source (hSc hx)
  have himg : c.symm '' (c '' S) = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [c.left_inv (hSc hy)]
      exact hy
    · intro hx
      exact ⟨c x, ⟨x, hx, rfl⟩, c.left_inv (hSc hx)⟩
  have hcs : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E') 1 c.symm c.target :=
    (contMDiffOn_chart_symm (n := ∞)).of_le (by simp)
  have hinj : InjOn c.symm (c '' S) :=
    c.symm.injOn.mono fun y hy => by simpa using hcsub hy
  have hw : (fun x => ENNReal.ofReal (ρ₀ x)) = fun x => ((ρ₀ x).toNNReal : ℝ≥0∞) := rfl
  rw [hw, integral_withDensity_eq_integral_smul hρ₀.real_toNNReal]
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']
  have hzero : ∀ x, x ∉ S → max (ρ₀ x) 0 * h x = 0 := fun x hx => by rw [hhS x hx, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have key := integral_image_eq_integral_paramDensity_smul g₀ c.open_target hcSm hcsub hcs hinj
    (fun x => max (ρ₀ x) 0 * h x)
    (((hρ₀.max measurable_const).mul hh.measurable).aestronglyMeasurable)
  rw [himg] at key
  have hembe : MeasurableEmbedding (e : E → E') := e.toHomeomorph.measurableEmbedding
  rw [key, ← he, hembe.setIntegral_map]
  simp only [smul_eq_mul]

end Chart

/-! ## Test convergence -/

section Tests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace E' := borel E'
private local instance : BorelSpace E' := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- **Test convergence of pulled back weighted volumes.** Let `Fᵢ : N → Mᵢ` be `C¹` on open
sets `Uᵢ` exhausting `N`, with `Fᵢ|_{Uᵢ}` measurable embeddings, and let `ρᵢ` be eventually
continuous. If `ρᵢ ∘ Fᵢ → ρ₀` uniformly on compacta and, in every chart `c` of `N`, the
parametric densities `√det((Fᵢ ∘ c⁻¹ ∘ e)^* gᵢ) → √det((c⁻¹)^* g₀) ∘ e` uniformly on compacta
of the chart target (`e = modelEquiv`), then the pulled back measures `(Fᵢ|_{Uᵢ})^*(ρᵢ dvol_{gᵢ})`
converge to `ρ₀ dvol_{g₀}` on every continuous compactly supported test. -/
theorem tendsto_integral_pullback_withDensity (hd : Module.finrank ℝ E = Module.finrank ℝ E')
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (ρ : ∀ i, M i → ℝ)
    (U : ℕ → Set N) (F : ∀ i, N → M i)
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E') N) (ρ₀ : N → ℝ) (hρ₀ : Continuous ρ₀)
    (hU : ∀ i, IsOpen (U i)) (hemb : ∀ i, MeasurableEmbedding ((U i).domRestrict (F i)))
    (hF : ∀ i, ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) 1 (F i) (U i))
    (hρ : ∀ᶠ i in atTop, Continuous (ρ i))
    (hexh : ∀ K : Set N, IsCompact K → ∀ᶠ i in atTop, K ⊆ U i)
    (hdens : ∀ K : Set N, IsCompact K →
      TendstoUniformlyOn (fun i x => ρ i (F i x)) ρ₀ atTop K)
    (hjac : ∀ x₀ : N, ∀ K ⊆ (chartAt E' x₀).target, IsCompact K →
      TendstoUniformlyOn
        (fun i z => paramDensity (I := 𝓘(ℝ, E)) (g i)
          (F i ∘ (chartAt E' x₀).symm ∘ modelEquiv hd) z)
        (fun z => paramDensity (I := 𝓘(ℝ, E')) g₀ (chartAt E' x₀).symm (modelEquiv hd z))
        atTop (modelEquiv hd ⁻¹' K))
    (h : N → ℝ) (hh : Continuous h) (hc : HasCompactSupport h) :
    Tendsto (fun i => ∫ x, h x ∂(Measure.map Subtype.val
      (((riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i)).withDensity
        fun y => ENNReal.ofReal (ρ i y)).comap ((U i).domRestrict (F i))))) atTop
      (𝓝 (∫ x, h x ∂((riemannianVolumeMeasure 𝓘(ℝ, E') N g₀).withDensity
        fun x => ENNReal.ofReal (ρ₀ x)))) := by
  have hvol : ∀ i, IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i)) :=
    fun i => riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
  have hvol₀ : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, E') N g₀) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g₀
  -- finiteness on compacta
  have hν₀ : ∀ K : Set N, IsCompact K → ((riemannianVolumeMeasure 𝓘(ℝ, E') N g₀).withDensity
      fun x => ENNReal.ofReal (ρ₀ x)) K < ⊤ := by
    intro K hK
    rw [withDensity_apply _ hK.isClosed.measurableSet]
    exact setLIntegral_lt_top_of_isCompact (hK.measure_lt_top).ne hK
      (continuous_real_toNNReal.comp hρ₀)
  have hν : ∀ K : Set N, IsCompact K → ∀ᶠ i in atTop, (Measure.map Subtype.val
      (((riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i)).withDensity
        fun y => ENNReal.ofReal (ρ i y)).comap ((U i).domRestrict (F i)))) K < ⊤ := by
    intro K hK
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hρ₀.continuousOn
    filter_upwards [hexh K hK, Metric.tendstoUniformlyOn_iff.1 (hdens K hK) 1 one_pos]
      with i hKU hi
    have hFK : IsCompact (F i '' K) := hK.image_of_continuousOn ((hF i).continuousOn.mono hKU)
    have hFKm : MeasurableSet (F i '' K) := hFK.isClosed.measurableSet
    calc (Measure.map Subtype.val
          (((riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i)).withDensity
            fun y => ENNReal.ofReal (ρ i y)).comap ((U i).domRestrict (F i)))) K
        = ((riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i)).withDensity
            fun y => ENNReal.ofReal (ρ i y)) ((U i).domRestrict (F i) '' (Subtype.val ⁻¹' K)) := by
          rw [Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet,
            (hemb i).comap_apply]
      _ ≤ ((riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i)).withDensity
            fun y => ENNReal.ofReal (ρ i y)) (F i '' K) :=
          measure_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
      _ = ∫⁻ y in F i '' K, ENNReal.ofReal (ρ i y)
            ∂(riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i)) := withDensity_apply _ hFKm
      _ ≤ ∫⁻ y in F i '' K, ENNReal.ofReal (C + 1)
            ∂(riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i)) := by
          refine setLIntegral_mono' hFKm ?_
          rintro _ ⟨x, hx, rfl⟩
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := hi x hx
          have h2 := hC x hx
          rw [Real.dist_eq] at h1
          rw [Real.norm_eq_abs] at h2
          linarith [(abs_lt.1 h1).1, le_abs_self (ρ₀ x)]
      _ = ENNReal.ofReal (C + 1) * riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i) (F i '' K) :=
          setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFK.measure_lt_top
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E')
  refine tendsto_integral_of_local (fun x => (chartAt E' x).source)
    (fun x => (chartAt E' x).open_source) (fun x => mem_chart_source E' x) _ _ hν₀ hν ?_ h hh hc
  clear h hh hc
  intro x₀ h hh hc hsupp
  -- the chart data
  set e := modelEquiv hd with he_def
  have he : Measure.map e (modelHaar (E := E)) = modelHaar (E := E') :=
    map_modelEquiv_modelHaar hd
  set c := chartAt E' x₀ with hc_def
  have hS : IsCompact (tsupport h) := hc
  have hhS : ∀ x ∉ tsupport h, h x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hcS : IsCompact (c '' tsupport h) := hS.image_of_continuousOn (c.continuousOn.mono hsupp)
  have hcsub : c '' tsupport h ⊆ c.target :=
    image_subset_iff.2 fun x hx => c.map_source (hsupp hx)
  have hT : IsCompact (e ⁻¹' (c '' tsupport h)) := e.toHomeomorph.isCompact_preimage.2 hcS
  have hTS : ∀ z ∈ e ⁻¹' (c '' tsupport h), c.symm (e z) ∈ tsupport h := by
    rintro z ⟨x, hx, hxz⟩
    rw [← hxz, c.left_inv (hsupp hx)]
    exact hx
  have hTt : ∀ z ∈ e ⁻¹' (c '' tsupport h), e z ∈ c.target := fun z hz => hcsub hz
  have hcs : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E') 1 c.symm c.target :=
    (contMDiffOn_chart_symm (n := ∞)).of_le (by simp)
  have hcsc : ContinuousOn (fun z => c.symm (e z)) (e ⁻¹' (c '' tsupport h)) :=
    c.continuousOn_symm.comp e.continuous.continuousOn fun z hz => hTt z hz
  rw [integral_withDensity_eq_chart g₀ ρ₀ hρ₀.measurable e he x₀ h hh hS hsupp hhS]
  have hev : ∀ᶠ i in atTop, ∫ x, h x ∂(Measure.map Subtype.val
      (((riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i)).withDensity
        fun y => ENNReal.ofReal (ρ i y)).comap ((U i).domRestrict (F i)))) =
      ∫ z in e ⁻¹' (c '' tsupport h),
        paramDensity (I := 𝓘(ℝ, E)) (g i) (F i ∘ c.symm ∘ e) z *
          (max (ρ i (F i (c.symm (e z)))) 0 * h (c.symm (e z))) ∂(modelHaar (E := E)) := by
    filter_upwards [hexh _ hS, hρ] with i hSU hρi
    exact integral_pullback_eq_chart (g i) (ρ i) hρi.measurable (hU i) (hemb i) (hF i) e x₀ h hh
      hS hSU hsupp hhS
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  -- bounds of the limit
  have hP₀c : ContinuousOn (fun z => paramDensity (I := 𝓘(ℝ, E')) g₀ c.symm (e z))
      (e ⁻¹' (c '' tsupport h)) :=
    (continuousOn_paramDensity g₀ c.open_target hcs).comp e.continuous.continuousOn
      fun z hz => hTt z hz
  have hB₀c : ContinuousOn (fun z => max (ρ₀ (c.symm (e z))) 0 * h (c.symm (e z)))
      (e ⁻¹' (c '' tsupport h)) :=
    ((continuous_id.max continuous_const).comp_continuousOn
      (hρ₀.comp_continuousOn hcsc)).mul
      (hh.comp_continuousOn hcsc)
  obtain ⟨A, hA⟩ := hT.exists_bound_of_continuousOn hP₀c
  obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn hB₀c
  obtain ⟨R, hR⟩ := hT.exists_bound_of_continuousOn (hρ₀.comp_continuousOn hcsc)
  obtain ⟨H, hH⟩ := hT.exists_bound_of_continuousOn (hh.comp_continuousOn hcsc)
  -- uniform convergence of the integrands
  have hjac' := hjac x₀ _ hcsub hcS
  have hdens' : TendstoUniformlyOn (fun i z => max (ρ i (F i (c.symm (e z)))) 0 *
      h (c.symm (e z))) (fun z => max (ρ₀ (c.symm (e z))) 0 * h (c.symm (e z))) atTop
      (e ⁻¹' (c '' tsupport h)) := by
    have h1 := ((hdens _ hS).comp fun z => c.symm (e z)).mono fun z hz => hTS z hz
    have h2 : TendstoUniformlyOn (fun i z => max (ρ i (F i (c.symm (e z)))) 0)
        (fun z => max (ρ₀ (c.symm (e z))) 0) atTop (e ⁻¹' (c '' tsupport h)) :=
      (LipschitzWith.id.max_const 0).uniformContinuous.comp_tendstoUniformlyOn h1
    have h3 : TendstoUniformlyOn (fun (_ : ℕ) z => h (c.symm (e z))) (fun z => h (c.symm (e z)))
        atTop (e ⁻¹' (c '' tsupport h)) :=
      Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ z _ => by
        rw [dist_self]
        exact hε
    refine tendstoUniformlyOn_mul_of_bounded h2 h3 (A := R) (B := H) ?_ ?_
    · intro z hz
      exact (abs_max_zero_le _).trans (by simpa [Real.norm_eq_abs] using hR z hz)
    · intro z hz
      simpa [Real.norm_eq_abs] using hH z hz
  have hunif := tendstoUniformlyOn_mul_of_bounded hjac' hdens' (A := A) (B := B)
    (fun z hz => by simpa [Real.norm_eq_abs] using hA z hz)
    (fun z hz => by simpa [Real.norm_eq_abs] using hB z hz)
  refine tendsto_setIntegral_of_tendstoUniformlyOn hT.measure_lt_top hunif ?_
    (ContinuousOn.integrableOn_compact hT (hP₀c.mul hB₀c))
  filter_upwards [hexh _ hS, hρ] with i hSU hρi
  have hV : IsOpen (e ⁻¹' (c.target ∩ c.symm ⁻¹' U i)) :=
    (c.isOpen_inter_preimage_symm (hU i)).preimage e.continuous
  have hTV : e ⁻¹' (c '' tsupport h) ⊆ e ⁻¹' (c.target ∩ c.symm ⁻¹' U i) :=
    fun z hz => ⟨hTt z hz, hSU (hTS z hz)⟩
  have hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (F i ∘ c.symm ∘ e)
      (e ⁻¹' (c.target ∩ c.symm ⁻¹' U i)) :=
    (hF i).comp (hcs.comp e.contDiff.contMDiff.contMDiffOn fun z hz => hz.1) fun z hz => hz.2
  have hFi : ContinuousOn (fun z => F i (c.symm (e z))) (e ⁻¹' (c '' tsupport h)) :=
    (hF i).continuousOn.comp hcsc fun z hz => hSU (hTS z hz)
  exact ContinuousOn.integrableOn_compact hT
    (((continuousOn_paramDensity (g i) hV hf).mono hTV).mul
      (((continuous_id.max continuous_const).comp_continuousOn
        (hρi.comp_continuousOn hFi)).mul
        (hh.comp_continuousOn hcsc)))

end Tests

/-! ## The Gram child -/

universe uE uE' uN uM

/-- **Child (generic): Gram convergence on unit vectors gives parametric density convergence.**
Let `c = chartAt x₀` be a chart of `N` (model `E'`), `K ⊆ c.target` compact, and let
`Fᵢ : N → Mᵢ` (model `E`, `dim E = dim E'`). If the pulled back metrics
`gᵢ(d(Fᵢ ∘ c⁻¹) v, d(Fᵢ ∘ c⁻¹) w)` converge to `g₀(dc⁻¹ v, dc⁻¹ w)` uniformly for `y ∈ K` and
`‖v‖, ‖w‖ ≤ 1`, then the parametric densities `√det((Fᵢ ∘ c⁻¹ ∘ e)^* gᵢ)` converge to
`√det((c⁻¹)^* g₀) ∘ e` uniformly on `e⁻¹ K`, where `e = modelEquiv`.

Why it is true: `e` is a continuous linear equivalence, so
`mfderiv (G ∘ e) z = mfderiv G (e z) ∘ e` (both sides vanish where `G` is not differentiable)
and `e` carries the model basis of `E` to the model basis of `E'` (`modelEquiv_basis`). Hence
the Gram matrix of `Fᵢ ∘ c⁻¹ ∘ e` at `z` is the reindexed Gram matrix of `Fᵢ ∘ c⁻¹` at `e z` on
the model basis of `E'`, and likewise for the limit. By bilinearity, uniform convergence on
unit vectors gives uniform convergence of the Gram entries on the (nonzero) basis vectors. The
limit Gram matrix is continuous on the compact `K` (`g₀`, `c⁻¹` smooth), so its values lie in a
compact set of matrices, on a compact neighbourhood of which `√det` is uniformly continuous. -/
def ChartGramParamDensityStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (E' : Type uE') [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]
    (M : ℕ → Type uM) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
    (hd : Module.finrank ℝ E = Module.finrank ℝ E')
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (F : ∀ i, N → M i)
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E') N) (x₀ : N) (K : Set E'),
    K ⊆ (chartAt E' x₀).target → IsCompact K →
    TendstoUniformlyOn
      (fun i (q : E' × E' × E') => (g i).inner (F i ((chartAt E' x₀).symm q.1))
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) (F i ∘ (chartAt E' x₀).symm) q.1 q.2.1)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) (F i ∘ (chartAt E' x₀).symm) q.1 q.2.2))
      (fun q => g₀.inner ((chartAt E' x₀).symm q.1)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (chartAt E' x₀).symm q.1 q.2.1)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (chartAt E' x₀).symm q.1 q.2.2))
      atTop (K ×ˢ (Metric.closedBall (0 : E') 1 ×ˢ Metric.closedBall (0 : E') 1)) →
    TendstoUniformlyOn
      (fun i z => paramDensity (I := 𝓘(ℝ, E)) (g i)
        (F i ∘ (chartAt E' x₀).symm ∘ modelEquiv hd) z)
      (fun z => paramDensity (I := 𝓘(ℝ, E')) g₀ (chartAt E' x₀).symm (modelEquiv hd z))
      atTop (modelEquiv hd ⁻¹' K)

end RicciFlow.Analysis.Manifold.PulledBackTests
