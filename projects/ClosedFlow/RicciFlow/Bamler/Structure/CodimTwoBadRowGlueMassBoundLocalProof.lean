/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowGlueMassBound
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMassLocal
import RicciFlow.Bamler.MetricFlow.SliceMetric
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # The local glue mass bound (Lane C)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a), (f),
l.5430).

`codimTwoBadRowGlueMassBoundLocal : CodimTwoBadRowGlueMassBoundLocalStatement E n`, with no
children; hence `codimTwoBadRowGlueMassBound : CodimTwoBadRowGlueMassBoundStatement E n`.

Proof. Write `z₀ = φ(a₀, -a)` for a regular chart `φ` (`exists_eq_toSliceManifold`), take the
chart `c'` of `φ` at `a₀` and a closed ball `B̄ = B̄(c' a₀, r) ⊆ c'.target`, and
`O = ι_φ(c'⁻¹(B))`. For a Borel `A ⊆ O` let `L = B ∩ c'⁻¹⁻¹(ι_φ⁻¹ A)` (Borel) and `e : E ≃ ℝ^d`
the model identification (`modelEquiv`).

* Limit side. `ι_φ` is an injective local isometry
  (`riemannianVolumeMeasure_image_eq_of_injective_local_isometry`,
  `inner_sliceMetric_toSliceManifold`), so `∫_A ρ dg^∞ = ∫_{e⁻¹L} √det G^∞ · ρ ∘ ι_φ ∘ c'⁻¹ ∘ e`
  (`lintegral_image_eq_lintegral_paramDensity_mul`).
* Row side. `ψᵢ(A) = fᵢ(e⁻¹L)` with `fᵢ = ψᵢ ∘ φ(c'⁻¹ e ·, -a)` injective and smooth near `e⁻¹B̄`
  (`exhausts`, `injOn`, `slice_smooth`); its image is Borel (Lusin–Souslin), so
  `νᵢ(ψᵢ(A)) = ∫_{e⁻¹L} √det Gᵢ · Kᵢ ∘ fᵢ`.
* Comparison. On `e⁻¹B̄`, `√det Gᵢ → √det G^∞` uniformly (`slice_metric`,
  `exists_sqrtDet_close`) and `Kᵢ ∘ fᵢ → v^∞` uniformly (`limitRowGlueSliceKernel_tendsto`), with
  `ρ = v^∞` on `ℛ_{-a}` (`badRowSliceDensity_rowSliceGlueLimitPotentialGen`). The integrands
  differ by at most `η` with `η · Haar(e⁻¹B̄) ≤ ε`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open Topology
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Elementary facts -/

/-- **The pointwise integrand bound.** If `0 ≤ a ≤ Λ`, `b ≤ V`, `|x - a| ≤ δ₁` and
`|y - b| ≤ δ₂ ≤ 1`, then `x⁺ y⁺ ≤ a b + δ₁ (V + 1) + Λ δ₂`. -/
theorem ofReal_mul_le_add_of_close {x y a b Λ V δ₁ δ₂ : ℝ} (ha : 0 ≤ a) (haΛ : a ≤ Λ)
    (hbV : b ≤ V) (hx : |x - a| ≤ δ₁) (hy : |y - b| ≤ δ₂) (hδ₂ : δ₂ ≤ 1) :
    ENNReal.ofReal x * ENNReal.ofReal y ≤
      ENNReal.ofReal a * ENNReal.ofReal b + ENNReal.ofReal (δ₁ * (V + 1) + Λ * δ₂) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [ENNReal.ofReal_of_nonpos hx0, zero_mul]
    simp
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [ENNReal.ofReal_of_nonpos hy0, mul_zero]
    simp
  rw [← ENNReal.ofReal_mul hx0.le, ← ENNReal.ofReal_mul ha]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have hx1 := (abs_le.mp hx).2
  have hy1 := (abs_le.mp hy).2
  have hδ₁0 : 0 ≤ δ₁ := (abs_nonneg _).trans hx
  have hδ₂0 : 0 ≤ δ₂ := (abs_nonneg _).trans hy
  have h1 : x * y ≤ (a + δ₁) * (b + δ₂) :=
    mul_le_mul (by linarith) (by linarith) hy0.le (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hδ₂ hδ₁0, mul_le_mul_of_nonneg_right haΛ hδ₂0,
    mul_le_mul_of_nonneg_left hbV hδ₁0]

/-- A Borel set pulled back by a map continuous on a Borel set, intersected with it. -/
theorem measurableSet_inter_preimage_of_continuousOn {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {f : α → β} {s : Set α} (hf : ContinuousOn f s) (hs : MeasurableSet s)
    {t : Set β} (ht : MeasurableSet t) : MeasurableSet (s ∩ f ⁻¹' t) := by
  have hm : Measurable (s.domRestrict f) := hf.domRestrict.measurable
  have h := (MeasurableEmbedding.subtype_coe hs).measurableSet_image' (ht.preimage hm)
  convert h using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, domRestrict_apply,
    exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2⟩

/-- **Pulling a density back along a measurable embedding**:
`(f dμ).comap g = (f ∘ g) d(μ.comap g)`. -/
theorem comap_withDensity_of_measurableEmbedding' {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {g : α → β} (hg : MeasurableEmbedding g) (μ : Measure β)
    (f : β → ℝ≥0∞) : (μ.withDensity f).comap g = (μ.comap g).withDensity fun x => f (g x) := by
  ext s hs
  rw [hg.comap_apply, withDensity_apply _ (hg.measurableSet_image.2 hs), withDensity_apply _ hs,
    hg.restrict_comap, ← hg.lintegral_map (μ := (μ.restrict (g '' s)).comap g) f, hg.map_comap,
    Measure.restrict_restrict hg.measurableSet_range,
    inter_eq_right.2 (image_subset_range g s)]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance (d : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel _
private local instance (d : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩

attribute [local instance] borelOf

/-! ## The local bound -/

/-- **The local glue mass bound** (`CodimTwoBadRowGlueMassBoundLocalStatement`). See the module
docstring. -/
theorem codimTwoBadRowGlueMassBoundLocal {n : ℕ} :
    CodimTwoBadRowGlueMassBoundLocalStatement.{u} E n := by
  classical
  intro _ hdim Y X htol φ R C hRC a ha w M hwa hlt hS hI hIn hcompat κ hκ D hmem
  have hsc := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
  intro z₀
  have hZ : IsLimitRowSlabLimit (fun i => (X i).toLimitRow) φ R C :=
    isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  have hR : R.times = Iic 0 := hRC.2.1
  have ha0 : 0 < a := by linarith [ha.1]
  obtain ⟨φc, ⟨ht, hn⟩, a0, rfl⟩ := z₀.exists_eq_toSliceManifold
  have := borelSpace_borelOf φc.Carrier
  have := borelSpace_borelOf (MetricFlow.SliceManifold R.flow (-a) n)
  set ι0 : φc.Carrier → MetricFlow.SliceManifold R.flow (-a) n := φc.toSliceManifold ht hn
    with hι0
  have hι0emb : IsOpenEmbedding ι0 := φc.isOpenEmbedding_toSliceManifold ht hn
  have hι0c : Continuous ι0 := hι0emb.continuous
  set c' := chartAt (EuclideanSpace ℝ (Fin φc.dim)) a0 with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim)) φc.Carrier := chart_mem_atlas _ a0
  set q₀ := c' a0 with hq₀
  have hq₀t : q₀ ∈ c'.target := c'.map_source (mem_chart_source _ a0)
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c'.open_target.mem_nhds hq₀t)
  have hbt : Metric.ball q₀ r ⊆ c'.target := Metric.ball_subset_closedBall.trans hrt
  set τ : φc.times := ⟨-a, ht.1⟩ with hτ
  set σ : EuclideanSpace ℝ (Fin φc.dim) → MetricFlow.SliceManifold R.flow (-a) n :=
    fun q => ι0 (c'.symm q) with hσ
  set ι : EuclideanSpace ℝ (Fin φc.dim) → R.flow.SpaceTime :=
    fun q => φc.toSpaceTime (c'.symm q, τ) with hιdef
  refine ⟨ι0 '' (c'.symm '' Metric.ball q₀ r),
    hι0emb.isOpenMap _ (c'.isOpen_image_symm_of_subset_target Metric.isOpen_ball hbt),
    ⟨a0, ⟨q₀, Metric.mem_ball_self hr, c'.left_inv (mem_chart_source _ a0)⟩, rfl⟩,
    fun ε hε => ?_⟩
  -- the limit density `v^∞ = (4πa)^{-n/2} e^{-f∞}` on the chart
  have hpos : ∀ z, 0 < limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n z) :=
    fun z => limitRowStarDensityPos Y (fun i => (X i).toLimitRow) htol φ R C hZ w M hlt hS hI
      hIn hcompat _ (hmem z)
  have hfc : Continuous (rowSliceGlueLimitPotentialGen R hR a n) :=
    (contMDiff_rowSliceGlueLimitPotentialGen R hR ha0 n hpos).continuous
  set vR : EuclideanSpace ℝ (Fin φc.dim) → ℝ := fun q =>
    Real.exp (-rowSliceGlueLimitPotentialGen R hR a n (σ q)) / (4 * Real.pi * a) ^ ((n : ℝ) / 2)
    with hvR
  have hvR0 : ∀ q, 0 ≤ vR q := fun q => by positivity
  have hvid : ∀ q, limitRowStarDensity R hR (ι q) = vR q := by
    intro q
    have h := badRowSliceDensity_rowSliceGlueLimitPotentialGen htol hRC ha (σ q)
    rw [badRowSliceDensity] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (hpos (σ q)).le (hvR0 q)).1 h.symm
  have hσc : ContinuousOn σ c'.target := hι0c.comp_continuousOn c'.continuousOn_symm
  have hvRc : ContinuousOn vR c'.target :=
    (Real.continuous_exp.comp_continuousOn (hfc.comp_continuousOn hσc).neg).div_const _
  -- the model identification `e` and the scale `sc`
  have hd : φc.dim = Module.finrank ℝ E := hn.trans hdim.symm
  have hfr : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin φc.dim)) := by
    rw [finrank_euclideanSpace_fin, hd]
  set e : E ≃L[ℝ] EuclideanSpace ℝ (Fin φc.dim) :=
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.modelEquiv hfr with he
  have hHaar : Measure.map e (modelHaar (E := E)) =
      modelHaar (E := EuclideanSpace ℝ (Fin φc.dim)) :=
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.map_modelEquiv_modelHaar hfr
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let β := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  set sc : ℝ := (1 + ∑ i, ‖e (β i)‖)⁻¹ with hsc
  have hsc0 : 0 < sc := by positivity
  have heβ (i) : sc • e (β i) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hsc0.le, hsc,
      inv_mul_le_iff₀ (by positivity)]
    have := Finset.single_le_sum (f := fun i => ‖e (β i)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  set Bc := Metric.closedBall q₀ r with hBcdef
  have hBcc : IsCompact Bc := isCompact_closedBall q₀ r
  set B : Set E := e ⁻¹' Bc with hB
  have hBc : IsCompact B := e.toHomeomorph.isCompact_preimage.mpr hBcc
  have hBfin : modelHaar (E := E) B ≠ (∞ : ℝ≥0∞) := hBc.measure_lt_top.ne
  -- the limit Gram matrices, reindexed to `Fin (dim E)`
  set J : EuclideanSpace ℝ (Fin φc.dim) → ℝ :=
    paramDensity (I := 𝓡 φc.dim) (φc.metric (-a)) c'.symm with hJ
  set σi : Fin (Module.finrank ℝ E) ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φc.dim))) :=
    finCongr hfr with hσi
  have heβ' (i) : e (β i) = DifferentialGeometry.Tensor.Coordinates.chartModelBasis
      (EuclideanSpace ℝ (Fin φc.dim)) (σi i) :=
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.modelEquiv_basis hfr i
  set H : E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun w i j => paramGramMatrix (I := 𝓡 φc.dim) (φc.metric (-a)) c'.symm (e w) (σi i) (σi j)
    with hH
  have hJH (w : E) : J (e w) = Real.sqrt (Matrix.of (H w)).det := by
    rw [hJ, paramDensity_apply, ← Matrix.det_submatrix_equiv_self σi]
    rfl
  have hHs (w : E) (i j) :
      H w i j = sliceMetricCoord (φc.metric (-a)) c' (e w, e (β i), e (β j)) := by
    rw [heβ', heβ']
    rfl
  have hext : ∀ q ∈ c'.target, q ∈ (extChartAt (𝓡 φc.dim) a0).target := fun q hq => by
    rw [extChartAt_target]
    exact ⟨hq, mem_range_self q⟩
  have hCc : ContinuousOn (chartCoeff (φc.metric (-a)) a0) (extChartAt (𝓡 φc.dim) a0).target :=
    (contDiffOn_chartCoeff (φc.metric (-a)) (by simp) a0).continuousOn
  have hHc : ContinuousOn H B := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have h1 : ContinuousOn (fun w => chartCoeff (φc.metric (-a)) a0 (e w)) B :=
      hCc.comp e.continuous.continuousOn (fun w hw => hext _ (hrt hw))
    exact (h1.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hSc : IsCompact (H '' B) := hBc.image_of_continuousOn hHc
  -- bounds for `J` and `v^∞` on `B̄`
  have hcs : ContMDiffOn (𝓡 φc.dim) (𝓡 φc.dim) ∞ c'.symm c'.target := contMDiffOn_chart_symm
  have hJc : ContinuousOn J c'.target :=
    continuousOn_paramDensity (φc.metric (-a)) c'.open_target (hcs.of_le (by simp))
  have hJ0 : ∀ q, 0 ≤ J q := fun q =>
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.paramDensity_nonneg _ _ q
  obtain ⟨Λ, hΛ⟩ := hBcc.exists_bound_of_continuousOn (hJc.mono hrt)
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ q₀ (Metric.mem_closedBall_self hr.le))
  obtain ⟨V, hV⟩ := hBcc.exists_bound_of_continuousOn (hvRc.mono hrt)
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV q₀ (Metric.mem_closedBall_self hr.le))
  -- the parameters
  set HB : ℝ := (modelHaar (E := E) B).toReal with hHB
  have hHB0 : 0 ≤ HB := ENNReal.toReal_nonneg
  set δ : ℝ := min 1 (ε / ((V + Λ + 2) * (HB + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (mul_pos (by linarith) (by linarith)))
  obtain ⟨ρ, hρ, hρc⟩ := exists_sqrtDet_close hSc hδ0
  have hιc : ContinuousOn ι Bc :=
    φc.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      ((c'.continuousOn_symm.mono hrt).prodMk continuousOn_const)
  have hιK : IsCompact (ι '' Bc) := hBcc.image_of_continuousOn hιc
  have hιR : ι '' Bc ⊆ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat := by
    rintro _ ⟨q, -, rfl⟩
    exact hmem (σ q)
  obtain ⟨k0, hk0⟩ := D.slice_metric φc (-a) ht.1 c' hc' Bc hrt hBcc (fun z _ => hmem (σ z)) 0
    (ρ * (sc * sc)) (by positivity)
  obtain ⟨k1, hk1⟩ := limitRowGlueSliceKernel_tendsto (Z := fun i => (X i).toLimitRow) htol hZ
    hlt hS hκ D ha0 hwa φc ht hc' (fun y _ => hmem (σ y)) Bc hBcc hrt 0 δ hδ0
  filter_upwards [D.exhausts _ hιK hιR, eventually_ge_atTop k0, eventually_ge_atTop k1,
    hκ.tendsto_atTop.eventually (eventually_ge_atTop M)] with i hdom hik0 hik1 hiM
  intro A hA hAO
  -- the parameter set `L ⊆ B` with `σ(L) = A`
  have hSAm : MeasurableSet (ι0 ⁻¹' A) := hι0c.measurable hA
  set L := Metric.ball q₀ r ∩ c'.symm ⁻¹' (ι0 ⁻¹' A) with hL
  have hLm : MeasurableSet L :=
    measurableSet_inter_preimage_of_continuousOn (c'.continuousOn_symm.mono hbt)
      measurableSet_ball hSAm
  have hLB : L ⊆ Bc := inter_subset_left.trans Metric.ball_subset_closedBall
  have hσL : σ '' L = A := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact hq.2
    · intro z hz
      obtain ⟨y, ⟨q, hq, rfl⟩, rfl⟩ := hAO hz
      exact ⟨q, ⟨hq, hz⟩, rfl⟩
  set BA : Set E := e ⁻¹' L with hBA
  have hBAm : MeasurableSet BA := e.continuous.measurable hLm
  have hBAB : BA ⊆ B := fun w hw => hLB hw
  have hci : InjOn c'.symm Bc := c'.symm.injOn.mono (by rw [c'.symm_source]; exact hrt)
  -- the limit side
  have hcomap : (riemannianVolumeMeasure (𝓡 n) (MetricFlow.SliceManifold R.flow (-a) n)
      (MetricFlow.SliceManifold.metric R.flow (-a) n)).comap ι0 =
      riemannianVolumeMeasure (𝓡 φc.dim) φc.Carrier (φc.metric (-a)) := by
    ext S hS
    rw [hι0emb.measurableEmbedding.comap_apply]
    exact (Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
      (φc.metric (-a)) (MetricFlow.SliceManifold.metric R.flow (-a) n) ι0
      (φc.isLocalDiffeomorph_toSliceManifold ht hn) (φc.injective_toSliceManifold ht hn)
      (fun x v w => (φc.inner_sliceMetric_toSliceManifold ht hn x v w).symm) hS).symm
  set S' := c'.symm '' L with hS'
  have hS'm : MeasurableSet S' :=
    hLm.image_of_continuousOn_injOn (c'.continuousOn_symm.mono (hLB.trans hrt)) (hci.mono hLB)
  have hAS : A = ι0 '' S' := by rw [← hσL, hS', image_image]
  have hρm : Measurable fun x : φc.Carrier =>
      badRowSliceDensity n a (rowSliceGlueLimitPotentialGen R hR a n) (ι0 x) :=
    (ENNReal.continuous_ofReal.comp ((Real.continuous_exp.comp
      (hfc.comp hι0c).neg).div_const _)).measurable
  have hlim : (riemannianVolumeMeasure (𝓡 n) (MetricFlow.SliceManifold R.flow (-a) n)
      (MetricFlow.SliceManifold.metric R.flow (-a) n)).withDensity
      (badRowSliceDensity n a (rowSliceGlueLimitPotentialGen R hRC.2.1 a n)) A =
      ∫⁻ w in BA, ENNReal.ofReal (J (e w)) * ENNReal.ofReal (vR (e w)) ∂modelHaar (E := E) := by
    rw [hAS, ← hι0emb.measurableEmbedding.comap_apply, comap_withDensity_of_measurableEmbedding'
      hι0emb.measurableEmbedding, hcomap, withDensity_apply _ hS'm,
      lintegral_image_eq_lintegral_paramDensity_mul (φc.metric (-a)) c'.open_target hLm
        (hLB.trans hrt) (hcs.of_le (by simp)) (hci.mono hLB) _ hρm.aemeasurable,
      ← hHaar, hemb.restrict_map, hemb.lintegral_map]
    rfl
  -- the row side
  have htt : (X (φ (κ i))).T - a < (X (φ (κ i))).T := by linarith
  have hTa : (X (φ (κ i))).T - a = (X (φ (κ i))).T + -a := sub_eq_add_neg _ _
  set W := c'.target ∩ c'.symm ⁻¹' {y | φc.toSpaceTime (y, τ) ∈ D.domain i} with hW
  have hWo : IsOpen W :=
    c'.isOpen_inter_preimage_symm ((D.domain_open i).preimage
      (φc.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)))
  have hhs : ContMDiffOn (𝓡 φc.dim) 𝓘(ℝ, E) ∞
      (fun q => D.map i (φc.toSpaceTime (c'.symm q, τ))) W :=
    (D.slice_smooth φc i (-a) ht.1).comp (hcs.mono inter_subset_left) (fun q hq => hq.2)
  set fk : E → (X (φ (κ i))).M := fun w => D.map i (ι (e w)) with hfk
  have hfks : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fk (e ⁻¹' W) :=
    hhs.comp e.contDiff.contMDiff.contMDiffOn (fun w hw => hw)
  have hBW : B ⊆ e ⁻¹' W := fun w hw => ⟨hrt hw, hdom ⟨e w, hw, rfl⟩⟩
  have hinj : InjOn fk B := by
    intro w₁ h₁ w₂ h₂ h12
    have h := D.injOn i _ (hdom ⟨e w₁, h₁, rfl⟩) _ (hdom ⟨e w₂, h₂, rfl⟩) rfl h12
    have h' := congrArg Prod.fst (φc.injective_toSpaceTime h)
    exact e.injective (hci h₁ h₂ h')
  have himg : (fun z => D.map i (sliceManifoldInclusion R.flow (-a) n z)) '' A = fk '' BA := by
    have h2 : fk '' BA = (fun q => D.map i (ι q)) '' (e '' BA) :=
      (image_image (fun q => D.map i (ι q)) e BA).symm
    rw [h2, hBA, image_preimage_eq L e.surjective, ← hσL, image_image]
    rfl
  have hmeas : MeasurableSet (fk '' BA) :=
    hBAm.image_of_continuousOn_injOn (hfks.continuousOn.mono (hBAB.trans hBW)) (hinj.mono hBAB)
  have hks : splittingStart (X (φ (κ i))).toLimitRow.T (X (φ (κ i))).toLimitRow.tolerance 1
      ≤ (X (φ (κ i))).toLimitRow.T + -a := by
    have h1 := hlt (κ i - M)
    rw [Nat.sub_add_cancel hiM, LimitRow.shiftStart_eq] at h1
    linarith
  have hK : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : (X (φ (κ i))).M =>
      (X (φ (κ i))).K (X (φ (κ i))).p (X (φ (κ i))).T x ((X (φ (κ i))).T + -a)) :=
    ((X (φ (κ i))).toLimitRow.heatKernel.smooth.contMDiff_spatial hks
      (by linarith) le_rfl).comp (contMDiff_const.prodMk contMDiff_id)
  have hKm : Measurable fun x : (X (φ (κ i))).M => ENNReal.ofReal
      ((X (φ (κ i))).K (X (φ (κ i))).p (X (φ (κ i))).T x ((X (φ (κ i))).T - a)) := by
    rw [hTa]
    exact ENNReal.measurable_ofReal.comp hK.continuous.measurable
  have hrow : (X (φ (κ i))).sliceMeasure ((X (φ (κ i))).T - a) (fk '' BA) =
      ∫⁻ w in BA, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E))
          ((X (φ (κ i))).S.base.metric ((X (φ (κ i))).T - a)) fk w) *
        ENNReal.ofReal ((X (φ (κ i))).K (X (φ (κ i))).p (X (φ (κ i))).T (fk w)
          ((X (φ (κ i))).T - a)) ∂modelHaar (E := E) := by
    rw [CodimTwoBadRowGen.sliceMeasure, conjugateKernelMeasure_of_lt _ _ htt,
      withDensity_apply _ hmeas, sliceVolume]
    exact lintegral_image_eq_lintegral_paramDensity_mul _ (hWo.preimage e.continuous) hBAm
      (hBAB.trans hBW) (hfks.of_le (by simp)) (hinj.mono hBAB) _ hKm.aemeasurable
  -- the Gram matrices of `fk`
  have hP : ∀ w ∈ B, ∀ i' j', paramGramMatrix (I := 𝓘(ℝ, E))
      ((X (φ (κ i))).S.base.metric ((X (φ (κ i))).T - a)) fk w i' j' =
      rowSliceMetricCoord ((X (φ (κ i))).S.base.metric ((X (φ (κ i))).T - a))
        (fun y => D.map i (φc.toSpaceTime (y, τ))) c' (e w, e (β i'), e (β j')) := by
    intro w hw i' j'
    have hw' : w ∈ e ⁻¹' W := hBW hw
    have hh : MDifferentiableAt (𝓡 φc.dim) 𝓘(ℝ, E)
        (fun q => D.map i (φc.toSpaceTime (c'.symm q, τ))) (e w) :=
      (hhs.contMDiffAt (hWo.mem_nhds hw')).mdifferentiableAt (by simp)
    have hem : MDifferentiableAt 𝓘(ℝ, E) (𝓡 φc.dim) e w :=
      (e.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hd' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) fk w =
        (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (fun q => D.map i (φc.toSpaceTime (c'.symm q, τ)))
          (e w)).comp (e : E →L[ℝ] EuclideanSpace ℝ (Fin φc.dim)) := by
      have h0 := mfderiv_comp w hh hem
      rw [mfderiv_eq_fderiv, e.fderiv] at h0
      refine h0.trans ?_
      ext v
      rfl
    rw [paramGramMatrix_apply, hd']
    rfl
  -- the pointwise comparison on `BA`
  have hss : 0 < sc * sc := by positivity
  have hpt : ∀ w ∈ BA, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E))
        ((X (φ (κ i))).S.base.metric ((X (φ (κ i))).T - a)) fk w) *
      ENNReal.ofReal ((X (φ (κ i))).K (X (φ (κ i))).p (X (φ (κ i))).T (fk w)
        ((X (φ (κ i))).T - a)) ≤
      ENNReal.ofReal (J (e w)) * ENNReal.ofReal (vR (e w)) +
        ENNReal.ofReal (δ * (V + 1) + Λ * δ) := by
    intro w hwA
    have hw : w ∈ B := hBAB hwA
    have hwB : e w ∈ Bc := hw
    refine ofReal_mul_le_add_of_close (hJ0 _) ((le_abs_self _).trans (hΛ _ hwB))
      ((le_abs_self _).trans (hV _ hwB)) ?_ ?_ (min_le_left _ _)
    · rw [hJH w, paramDensity_apply]
      refine hρc (H w) ⟨w, hw, rfl⟩ _ fun i' j' => ?_
      have hPw := hP w hw i' j'
      rw [paramGramMatrix_apply] at hPw
      rw [hPw, hHs w i' j']
      have h1 := hk0 i hik0 0 le_rfl (e w, sc • e (β i'), sc • e (β j')) ⟨hwB, heβ i', heβ j'⟩
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      rw [rowSliceMetricCoord_smul, sliceMetricCoord_smul, ← mul_sub, abs_mul,
        abs_of_pos hss] at h1
      refine le_of_mul_le_mul_left ?_ hss
      rw [mul_comm (sc * sc) ρ, hTa]
      exact h1
    · have h1 := hk1 i hik1 0 le_rfl (e w) hwB
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      rw [← hvid, hTa]
      exact h1
  -- integration
  have hη0 : 0 ≤ δ * (V + 1) + Λ * δ :=
    add_nonneg (mul_nonneg hδ0.le (by linarith)) (mul_nonneg hΛ0 hδ0.le)
  have hfin : (X (φ (κ i))).sliceMeasure ((X (φ (κ i))).T - a) (fk '' BA) ≤
      (riemannianVolumeMeasure (𝓡 n) (MetricFlow.SliceManifold R.flow (-a) n)
        (MetricFlow.SliceManifold.metric R.flow (-a) n)).withDensity
        (badRowSliceDensity n a (rowSliceGlueLimitPotentialGen R hRC.2.1 a n)) A +
        ENNReal.ofReal ε := by
    rw [hlim, hrow]
    calc _ ≤ ∫⁻ w in BA, (ENNReal.ofReal (J (e w)) * ENNReal.ofReal (vR (e w)) +
            ENNReal.ofReal (δ * (V + 1) + Λ * δ)) ∂modelHaar (E := E) :=
          setLIntegral_mono' hBAm hpt
      _ = (∫⁻ w in BA, ENNReal.ofReal (J (e w)) * ENNReal.ofReal (vR (e w))
            ∂modelHaar (E := E)) +
            ENNReal.ofReal (δ * (V + 1) + Λ * δ) * modelHaar (E := E) BA := by
          rw [lintegral_add_right' _ aemeasurable_const, setLIntegral_const]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          calc ENNReal.ofReal (δ * (V + 1) + Λ * δ) * modelHaar (E := E) BA
              ≤ ENNReal.ofReal (δ * (V + 1) + Λ * δ) * modelHaar (E := E) B :=
                mul_le_mul_of_nonneg_left (measure_mono hBAB) (by positivity)
            _ = ENNReal.ofReal ((δ * (V + 1) + Λ * δ) * HB) := by
                rw [ENNReal.ofReal_mul hη0, hHB, ENNReal.ofReal_toReal hBfin]
            _ ≤ ENNReal.ofReal ε := by
                refine ENNReal.ofReal_le_ofReal ?_
                have h1 : δ ≤ ε / ((V + Λ + 2) * (HB + 1)) := min_le_right _ _
                rw [le_div_iff₀ (by nlinarith)] at h1
                nlinarith [mul_nonneg hδ0.le hHB0, mul_nonneg hδ0.le hV0, mul_nonneg hδ0.le hΛ0]
  exact (congrArg ((X (φ (κ i))).sliceMeasure ((X (φ (κ i))).T - a)) himg).trans_le hfin

end RicciFlow.Bamler.Structure
