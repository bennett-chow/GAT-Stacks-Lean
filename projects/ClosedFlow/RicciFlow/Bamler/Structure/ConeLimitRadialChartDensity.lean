/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRadialChartConvergence
import RicciFlow.Analysis.Manifold.ParamDensityTransfer
import RicciFlow.Analysis.Heat.SmoothKernelContract
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients

/-! # The pulled back row measures in a chart of the limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830). We prove `RadialChartDensityStatement` of
`ConeLimitRadialChartConvergence.lean` (`radialChartDensity`).

Fix a chart `c` of the limit, a compact `K' ⊆ c.target`, and a linear identification
`e : E ≃ ℝ⁴` carrying model Haar measure to model Haar measure. On a row whose chart domain
contains `S = c⁻¹(K')`, the map `f = chart ∘ c.symm ∘ e` is a `C¹` injective
parametrization of `chart '' S`. By the area formula on both sides
(`ParamDensityTransfer.setLIntegral_image_eq_of_paramDensity`), the pulled back conjugate
measure restricted to `S` is the limit volume with density
`ρ = K(chart x) · √det(f^* g)(e⁻¹ c x) / √det((c⁻¹)^* g∞)(c x)`
(`pullbackMeasure_restrict_eq`).

Writing `K = (4π(τ - σ))⁻² e^{-f}` (positive kernel, dimension four,
`inv_sq_mul_exp_neg_kernelPotential`), `ρ` is a fixed continuous function `Φ` of the age,
the kernel potential and the two Gram matrices. These converge uniformly on
`[σ₀, σ₁] × K'` (the window convergence of `RadialWindow`), and `Φ` is uniformly continuous
near the compact image of the limit data (`UConv.comp`), so `ρ` converges uniformly to the
limit Gaussian density.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.ParamDensityTransfer DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
namespace RadialChartDensity

/-! ## Uniform convergence on a set -/

section Uniform
variable {P Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Uniform convergence `F i → G` on `B`, as a sequence. -/
def UConv (F : ℕ → P → Y) (G : P → Y) (B : Set P) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ p ∈ B, dist (F i p) (G p) ≤ η

theorem UConv.const (G : P → Y) (B : Set P) : UConv (fun _ => G) G B :=
  fun η hη => Eventually.of_forall fun _ p _ => by rw [dist_self]; exact hη.le

theorem UConv.prodMk {F : ℕ → P → Y} {G : P → Y} {F' : ℕ → P → Z} {G' : P → Z}
    {B : Set P} (h : UConv F G B) (h' : UConv F' G' B) :
    UConv (fun i p => (F i p, F' i p)) (fun p => (G p, G' p)) B := by
  intro η hη
  filter_upwards [h η hη, h' η hη] with i hi hi' p hp
  rw [Prod.dist_eq]
  exact max_le (hi p hp) (hi' p hp)

theorem UConv.pi {ι : Type*} [Fintype ι] {Y' : ι → Type*} [∀ j, PseudoMetricSpace (Y' j)]
    {F : ℕ → P → ∀ j, Y' j} {G : P → ∀ j, Y' j} {B : Set P}
    (h : ∀ j, UConv (fun i p => F i p j) (fun p => G p j) B) : UConv F G B := by
  intro η hη
  filter_upwards [Filter.eventually_all.mpr fun j => h j η hη] with i hi p hp
  exact (dist_pi_le_iff hη.le).mpr fun j => hi j p hp

/-- Composition with a function continuous at the points of a compact set containing the
limit values. -/
theorem UConv.comp {F : ℕ → P → Y} {G : P → Y} {B : Set P} (h : UConv F G B) {C : Set Y}
    (hC : IsCompact C) (hGC : ∀ p ∈ B, G p ∈ C) {φ : Y → Z}
    (hφ : ∀ y ∈ C, ContinuousAt φ y) :
    UConv (fun i p => φ (F i p)) (fun p => φ (G p)) B := by
  intro η hη
  have hu := hC.uniformContinuousAt_of_continuousAt φ hφ (Metric.dist_mem_uniformity hη)
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_uniformity_dist.mp hu
  filter_upwards [h (δ / 2) (half_pos hδ)] with i hi p hp
  have h1 : dist (G p) (F i p) < δ := by
    rw [dist_comm]
    exact (hi p hp).trans_lt (half_lt_self hδ)
  have h2 : dist (φ (G p)) (φ (F i p)) < η := hδu h1 (hGC p hp)
  rw [dist_comm]
  exact h2.le

theorem UConv.of_tendsto {a : ℕ → Y} {a₀ : Y} (ha : Tendsto a atTop (𝓝 a₀)) (B : Set P) :
    UConv (fun i (_ : P) => a i) (fun _ => a₀) B := by
  intro η hη
  filter_upwards [Metric.tendsto_nhds.mp ha η hη] with i hi p _
  exact hi.le

end Uniform

/-- Truncation at zero does not increase the distance to a nonnegative number. -/
theorem abs_max_zero_sub_le {a d : ℝ} (hd : 0 ≤ d) : |max a 0 - d| ≤ |a - d| := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, zero_sub, abs_neg, abs_of_nonneg hd, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha]

/-! ## The kernel through its potential -/

section Kernel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In dimension four, a positive kernel is `(4π(T - s))⁻² e^{-f}` with its potential `f`. -/
theorem inv_sq_mul_exp_neg_kernelPotential (hdim : Module.finrank ℝ E = 4)
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {s T : ℝ} {p q : M}
    (hK : 0 < K p T q s) (hT : 0 < T - s) :
    (4 * Real.pi * (T - s))⁻¹ ^ 2 * Real.exp (-kernelPotential g K s T p q) = K p T q s := by
  have hx : 0 < 4 * Real.pi * (T - s) := by positivity
  have e1 : -kernelPotential g K s T p q =
      Real.log (K p T q s) + Real.log ((4 * Real.pi * (T - s)) ^ 2) := by
    rw [kernelPotential, hdim, Real.log_pow]
    push_cast
    ring
  rw [e1, Real.exp_add, Real.exp_log hK, Real.exp_log (by positivity)]
  field_simp

end Kernel

/-! ## The density in a chart -/

section Chart
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
  {t : ℕ → ℝ}

/-- The row parametrization `chart j ∘ c.symm ∘ e` on the model space `E`. -/
def rowParam (L : SplitStaticLimit k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4)))
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) (j : ℕ) : E → (X (L.subsequence j)).data.M :=
  fun w => L.chart j (c.symm (e w))

/-- The coordinate density `K(chart (c⁻¹ z)) · √det(f^* g)(e⁻¹ z) / √det((c⁻¹)^* g∞)(z)`
of the pulled back row measure at time `s`. -/
def coordDensity (L : SplitStaticLimit k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4)))
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) (j : ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    ℝ :=
  (X (L.subsequence j)).kernel (X (L.subsequence j)).data.basepoint (X (L.subsequence j)).time
      (L.chart j (c.symm z)) s *
    (paramDensity (I := 𝓘(ℝ, E)) ((X (L.subsequence j)).data.S.base.metric s)
        (rowParam L c e j) (e.symm z) /
      paramDensity (I := 𝓡 4) L.metric c.symm z)

open scoped Classical in
/-- The density on the limit: the coordinate density read through `c` on `c⁻¹(K')`,
truncated at zero, and zero elsewhere. -/
def chartDensity (L : SplitStaticLimit k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4)))
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) (K' : Set (EuclideanSpace ℝ (Fin 4))) (j : ℕ)
    (s : ℝ) : L.Limit → ℝ :=
  (c.symm '' K').piecewise (fun x => max (coordDensity L c e j s (c x)) 0) 0

/-- Restricting the pullback of a measure through a measurable embedding `chart|_D` to a
measurable `S ⊆ D` evaluates as the measure of the chart image. -/
theorem map_comap_restrict_apply {N M : Type*} [MeasurableSpace N] [MeasurableSpace M]
    {D S A : Set N} {φ : N → M} (hφ : MeasurableEmbedding (D.domRestrict φ)) (μ : Measure M)
    (hSD : S ⊆ D) (hS : MeasurableSet S) (hA : MeasurableSet A) :
    (Measure.map Subtype.val (μ.comap (D.domRestrict φ))).restrict S A = μ (φ '' (A ∩ S)) := by
  rw [Measure.restrict_apply hA, Measure.map_apply measurable_subtype_coe (hA.inter hS),
    hφ.comap_apply]
  congr 1
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hSD hx.2⟩, hx, rfl⟩

/-- **The pulled back row measure in a chart.** On a row whose chart domain contains
`c⁻¹(K')`, at a time `s` of the kernel slab before the pole, the pulled back conjugate
measure restricted to `c⁻¹(K')` is the limit volume with the measurable nonnegative density
`chartDensity`. -/
theorem pullbackMeasure_restrict_eq (L : SplitStaticLimit k X y t)
    {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit) {K' : Set (EuclideanSpace ℝ (Fin 4))}
    (hK'c : IsCompact K') (hKt : K' ⊆ c.target)
    (hd : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) (j : ℕ) (s : ℝ)
    (hdom : c.symm '' K' ⊆ L.domain j) (hks : (X (L.subsequence j)).kernelStart ≤ s)
    (hsT : s < (X (L.subsequence j)).time) :
    letI : MeasurableSpace L.Limit := borel L.Limit
    Measurable (chartDensity L c (modelEquiv hd) K' j s) ∧
      (∀ x, 0 ≤ chartDensity L c (modelEquiv hd) K' j s x) ∧
      (L.pullbackMeasure j s).restrict (c.symm '' K') =
        ((riemannianVolumeMeasure (𝓡 4) L.Limit L.metric).restrict (c.symm '' K')).withDensity
          fun x => ENNReal.ofReal (chartDensity L c (modelEquiv hd) K' j s x) := by
  classical
  set e := modelEquiv hd with he_def
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have _ : BorelSpace L.Limit := ⟨rfl⟩
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 4)) := borel _
  have _ : BorelSpace (EuclideanSpace ℝ (Fin 4)) := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set Xj := X (L.subsequence j) with hXj
  set S := c.symm '' K' with hSdef
  have hScpt : IsCompact S := hK'c.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  have hSm : MeasurableSet S := hScpt.isClosed.measurableSet
  have hSsrc : S ⊆ c.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_target (hKt hz)
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  set W := c.target ∩ c.symm ⁻¹' L.domain j with hW
  have hWo : IsOpen W := c.isOpen_inter_preimage_symm (L.domain_open j)
  have hK'W : K' ⊆ W := fun z hz => ⟨hKt hz, hdom ⟨z, hz, rfl⟩⟩
  have hhs : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (fun q => L.chart j (c.symm q)) W :=
    (L.chart_smooth j).comp (hcs.mono inter_subset_left) (fun q hq => hq.2)
  have hfs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (rowParam L c e j) (e ⁻¹' W) :=
    hhs.comp e.contDiff.contMDiff.contMDiffOn (fun w hw => hw)
  have hUo : IsOpen (e ⁻¹' W) := hWo.preimage e.continuous
  have hpdg : ContinuousOn (paramDensity (I := 𝓘(ℝ, E)) (Xj.data.S.base.metric s)
      (rowParam L c e j)) (e ⁻¹' W) :=
    continuousOn_paramDensity _ hUo (hfs.of_le (by simp))
  have hpdh : ContinuousOn (paramDensity (I := 𝓡 4) L.metric c.symm) c.target :=
    continuousOn_paramDensity _ c.open_target (hcs.of_le (by simp))
  have hpos (z : EuclideanSpace ℝ (Fin 4)) (hz : z ∈ c.target) :
      0 < paramDensity (I := 𝓡 4) L.metric c.symm z :=
    paramDensity_pos_of_injective _ _ (hmd.symm.mfderiv_injective hz)
  have hKc : Continuous fun q : Xj.data.M => Xj.kernel Xj.data.basepoint Xj.time q s :=
    (RicciFlow.Analysis.Heat.SmoothKernel.continuous_of_kernelSmoothOn Xj.isKernel.smooth hks
      hsT le_rfl).comp (continuous_const.prodMk continuous_id)
  have hKpos (q : Xj.data.M) : 0 < Xj.kernel Xj.data.basepoint Xj.time q s :=
    Xj.isKernel.positive s Xj.time hks hsT le_rfl _ _
  have hF : ContinuousOn (coordDensity L c e j s) W := by
    refine (hKc.comp_continuousOn hhs.continuousOn).mul ?_
    refine ContinuousOn.div ?_ (hpdh.mono inter_subset_left) fun z hz => (hpos z hz.1).ne'
    refine hpdg.comp e.symm.continuous.continuousOn fun z hz => ?_
    simpa using hz
  have hF0 (z : EuclideanSpace ℝ (Fin 4)) : 0 ≤ coordDensity L c e j s z :=
    mul_nonneg (hKpos _).le (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hρS (x : L.Limit) (hx : x ∈ S) :
      chartDensity L c e K' j s x = coordDensity L c e j s (c x) := by
    simp only [chartDensity, ← hSdef, piecewise_eq_of_mem _ _ _ hx, max_eq_left (hF0 _)]
  have hmeas : Measurable (chartDensity L c e K' j s) := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hSm
    have hmaps : MapsTo c S W := by
      rintro _ ⟨z, hz, rfl⟩
      rw [c.right_inv (hKt hz)]
      exact hK'W hz
    exact (continuous_id.max continuous_const).comp_continuousOn
      (hF.comp (c.continuousOn.mono hSsrc) hmaps)
  have hnn (x : L.Limit) : 0 ≤ chartDensity L c e K' j s x := by
    by_cases hx : x ∈ S
    · rw [hρS x hx]
      exact hF0 _
    · simp only [chartDensity, ← hSdef, piecewise_eq_of_notMem _ _ _ hx, Pi.zero_apply,
        le_refl]
  refine ⟨hmeas, hnn, ?_⟩
  have he : Measure.map e (modelHaar (E := E)) = modelHaar (E := EuclideanSpace ℝ (Fin 4)) :=
    map_modelEquiv_modelHaar hd
  ext A hA
  set TA := K' ∩ c.symm ⁻¹' A with hTA
  have hTAm : MeasurableSet TA := by
    have hpw : Measurable (K'.piecewise c.symm fun _ => c.symm 0) :=
      ContinuousOn.measurable_piecewise (c.continuousOn_symm.mono hKt) continuousOn_const
        hK'c.measurableSet
    convert hK'c.measurableSet.inter (hpw hA) using 1
    ext z
    constructor
    · rintro ⟨hz, hzA⟩
      exact ⟨hz, by simpa [piecewise_eq_of_mem _ _ _ hz] using hzA⟩
    · rintro ⟨hz, hzA⟩
      exact ⟨hz, by simpa [piecewise_eq_of_mem _ _ _ hz] using hzA⟩
  have hTAt : TA ⊆ c.target := fun z hz => hKt hz.1
  have hTAW : e ⁻¹' TA ⊆ e ⁻¹' W := fun w hw => hK'W hw.1
  have hAS : A ∩ S = c.symm '' TA := by
    ext x
    constructor
    · rintro ⟨hxA, z, hz, rfl⟩
      exact ⟨z, ⟨hz, hxA⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzA⟩, rfl⟩
      exact ⟨hzA, z, hz, rfl⟩
  have hemb : MeasurableEmbedding ((L.domain j).domRestrict (L.chart j)) := L.chart_embedding j
  have hfinj : InjOn (rowParam L c e j) (e ⁻¹' TA) := by
    intro w₁ hw₁ w₂ hw₂ h12
    have h1 : c.symm (e w₁) = c.symm (e w₂) := congrArg Subtype.val
      (hemb.injective (a₁ := ⟨_, hdom ⟨e w₁, hw₁.1, rfl⟩⟩) (a₂ := ⟨_, hdom ⟨e w₂, hw₂.1, rfl⟩⟩)
        h12)
    exact e.injective (c.symm.injOn (by rw [c.symm_source]; exact hTAt hw₁)
      (by rw [c.symm_source]; exact hTAt hw₂) h1)
  have himg : L.chart j '' (A ∩ S) = rowParam L c e j '' (e ⁻¹' TA) := by
    rw [hAS, image_image,
      show rowParam L c e j = (fun z => L.chart j (c.symm z)) ∘ e from rfl, image_comp,
      Set.image_preimage_eq TA e.surjective]
  have hTAe : MeasurableSet (e ⁻¹' TA) := e.continuous.measurable hTAm
  have hBm : MeasurableSet (rowParam L c e j '' (e ⁻¹' TA)) :=
    hTAe.image_of_continuousOn_injOn (hfs.continuousOn.mono hTAW) hfinj
  rw [withDensity_apply _ hA, Measure.restrict_restrict hA, hAS]
  unfold SplitStaticLimit.pullbackMeasure
  rw [map_comap_restrict_apply hemb _ hdom hSm hA, himg]
  simp only [ClosedUnitRicciSource.rowMeasure]
  rw [conjugateKernelMeasure_of_lt _ _ hsT, withDensity_apply _ hBm]
  refine setLIntegral_image_eq_of_paramDensity e he (Xj.data.S.base.metric s) L.metric hUo
    c.open_target hTAm hTAW hTAt (hfs.of_le (by simp)) (hcs.of_le (by simp)) hfinj
    (c.symm.injOn.mono (by rw [c.symm_source]; exact hTAt)) _
    hKc.measurable.ennreal_ofReal.aemeasurable _ hmeas.ennreal_ofReal.aemeasurable
    fun z hz => ?_
  have hzS : c.symm (e z) ∈ S := ⟨e z, hz.1, rfl⟩
  rw [hρS _ hzS, c.right_inv (hTAt hz), coordDensity, e.symm_apply_apply,
    ← ENNReal.ofReal_mul (paramDensity_nonneg _ _ _),
    ← ENNReal.ofReal_mul (paramDensity_nonneg _ _ _)]
  congr 1
  have := (hpos _ (hTAt hz)).ne'
  change _ = _ * (_ * (_ / _))
  field_simp
  rw [mul_comm]
  rfl

/-! ## Coordinate expressions of the Gram matrices -/

omit [FiniteDimensional ℝ E] in
/-- The row metric coordinates are bilinear in the two vectors. -/
theorem rowMetricCoord_smul {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (t₀ : ℝ) (φ : N → M)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))) (σ : ℝ)
    (z v w : EuclideanSpace ℝ (Fin m)) (a b : ℝ) :
    rowMetricCoord g t₀ φ c (σ, z, a • v, b • w) =
      a * b * rowMetricCoord g t₀ φ c (σ, z, v, w) := by
  change pullbackMetricCoefficients (g (t₀ + σ)) (φ ∘ c.symm) z (a • v) (b • w) =
    a * b * pullbackMetricCoefficients (g (t₀ + σ)) (φ ∘ c.symm) z v w
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- The limit metric coordinates are bilinear in the two vectors. -/
theorem limitMetricCoord_smul {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 m) N)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))) (σ : ℝ)
    (z v w : EuclideanSpace ℝ (Fin m)) (a b : ℝ) :
    limitMetricCoord g c (σ, z, a • v, b • w) = a * b * limitMetricCoord g c (σ, z, v, w) := by
  change pullbackMetricCoefficients g c.symm z (a • v) (b • w) =
    a * b * pullbackMetricCoefficients g c.symm z v w
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- A nonzero vector is its norm times a vector of the closed unit ball. -/
theorem eq_norm_smul_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : V}
    (hv : v ≠ 0) : v = ‖v‖ • (‖v‖⁻¹ • v) ∧ ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : V) 1 := by
  have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨by rw [smul_smul, mul_inv_cancel₀ h, one_smul], ?_⟩
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- Through `e = modelEquiv`, the parametric Gram matrix of `chart j ∘ c.symm ∘ e` at `w`
is the coordinate Gram matrix of `chart j ∘ c.symm` at `e w` in the model basis. -/
theorem paramGramMatrix_rowParam (L : SplitStaticLimit k X y t)
    {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit)
    (hd : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) (j : ℕ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) (X (L.subsequence j)).data.M) {w : E}
    (hz : modelEquiv hd w ∈ c.target) (hzd : c.symm (modelEquiv hd w) ∈ L.domain j)
    (a b : Fin (Module.finrank ℝ E)) :
    paramGramMatrix (I := 𝓘(ℝ, E)) g (rowParam L c (modelEquiv hd) j) w a b =
      g.inner (L.chart j (c.symm (modelEquiv hd w)))
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart j ∘ c.symm) (modelEquiv hd w)
          (Tensor.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin 4)) (finCongr hd a)))
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart j ∘ c.symm) (modelEquiv hd w)
          (Tensor.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin 4)) (finCongr hd b))) := by
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hWo : IsOpen (c.target ∩ c.symm ⁻¹' L.domain j) :=
    c.isOpen_inter_preimage_symm (L.domain_open j)
  have hhs : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (fun q => L.chart j (c.symm q))
      (c.target ∩ c.symm ⁻¹' L.domain j) :=
    (L.chart_smooth j).comp (hcs.mono inter_subset_left) (fun q hq => hq.2)
  have hh : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) (fun q => L.chart j (c.symm q))
      (modelEquiv hd w) :=
    (hhs.contMDiffAt (hWo.mem_nhds ⟨hz, hzd⟩)).mdifferentiableAt (by simp)
  have hem : MDifferentiableAt 𝓘(ℝ, E) (𝓡 4) (modelEquiv hd) w :=
    ((modelEquiv hd).contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hd' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (rowParam L c (modelEquiv hd) j) w =
      (mfderiv (𝓡 4) 𝓘(ℝ, E) (fun q => L.chart j (c.symm q)) (modelEquiv hd w)).comp
        (modelEquiv hd : E →L[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    rw [show rowParam L c (modelEquiv hd) j = (fun q => L.chart j (c.symm q)) ∘ modelEquiv hd
      from rfl, mfderiv_comp w hh hem, mfderiv_eq_fderiv, (modelEquiv hd).fderiv]
    ext v
    rfl
  have hpt (v : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (rowParam L c (modelEquiv hd) j) w v =
      mfderiv (𝓡 4) 𝓘(ℝ, E) (fun q => L.chart j (c.symm q)) (modelEquiv hd w)
        (modelEquiv hd v) := by
    rw [hd']
    rfl
  rw [paramGramMatrix_apply, hpt, hpt, modelEquiv_basis, modelEquiv_basis]
  rfl

/-! ## Uniform convergence of the density -/

/-- **Uniform convergence of the chart densities** to the limit Gaussian density on
`[σ₀, σ₁] × c⁻¹(K')`. -/
theorem chartDensity_uconv (hdim : Module.finrank ℝ E = 4) (L : SplitStaticLimit k X y t)
    {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit) {K : Set (EuclideanSpace ℝ (Fin 4))}
    (R : RadialWindow L c K) {σ₀ σ₁ : ℝ} (h0 : -R.width < σ₀) (h1 : σ₁ < R.width)
    {K' : Set (EuclideanSpace ℝ (Fin 4))} (hK' : K' ⊆ R.nbhd) (hK'c : IsCompact K')
    (hd : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))
    (hslab : ∀ i, ∀ σ ∈ Icc σ₀ σ₁,
      (X (L.subsequence (R.subsequence i))).kernelStart ≤ t (L.subsequence (R.subsequence i)) + σ ∧
        t (L.subsequence (R.subsequence i)) + σ < (X (L.subsequence (R.subsequence i))).time)
    (hdom : ∀ᶠ i in atTop, c.symm '' K' ⊆ L.domain (R.subsequence i)) (hage1 : 1 ≤ L.age) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁, ∀ x ∈ c.symm '' K',
      |chartDensity L c (modelEquiv hd) K' (R.subsequence i)
          (t (L.subsequence (R.subsequence i)) + σ) x - R.density σ x| ≤ η := by
  classical
  have hw := R.width_le
  have hKt : K' ⊆ c.target := hK'.trans R.nbhd_subset
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  let B : Set (ℝ × EuclideanSpace ℝ (Fin 4)) := Icc σ₀ σ₁ ×ˢ K'
  have hBc : IsCompact B := isCompact_Icc.prod hK'c
  have hBsub : B ⊆ Ioo (-R.width) R.width ×ˢ R.nbhd := prod_mono (Icc_subset_Ioo h0 h1) hK'
  let b4 := Tensor.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin 4))
  let GRow : ℕ → ℝ × EuclideanSpace ℝ (Fin 4) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ := fun i p a b =>
    rowMetricCoord (X (L.subsequence (R.subsequence i))).data.S.base.metric
      (t (L.subsequence (R.subsequence i))) (L.chart (R.subsequence i)) c
      (p.1, p.2, b4 (finCongr hd a), b4 (finCongr hd b))
  let GLim : ℝ × EuclideanSpace ℝ (Fin 4) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ := fun p a b =>
    limitMetricCoord L.metric c (p.1, p.2, b4 (finCongr hd a), b4 (finCongr hd b))
  let kP : ℕ → ℝ × EuclideanSpace ℝ (Fin 4) → ℝ := fun i p =>
    kernelPotential (X (L.subsequence (R.subsequence i))).data.S.base.metric
      (X (L.subsequence (R.subsequence i))).kernel (t (L.subsequence (R.subsequence i)) + p.1)
      (X (L.subsequence (R.subsequence i))).time
      (X (L.subsequence (R.subsequence i))).data.basepoint
      (L.chart (R.subsequence i) (c.symm p.2))
  let fL : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ := fun p => R.potential p.1 (c.symm p.2)
  let ag : ℕ → ℝ := fun i =>
    (X (L.subsequence (R.subsequence i))).time - t (L.subsequence (R.subsequence i))
  -- the Gram matrices converge
  have hGI : UConv GRow (fun p => GLim p) B := by
    refine UConv.pi fun a => UConv.pi fun b => ?_
    intro η hη
    have hva : b4 (finCongr hd a) ≠ 0 := b4.ne_zero _
    have hvb : b4 (finCongr hd b) ≠ 0 := b4.ne_zero _
    obtain ⟨ea, ua⟩ := eq_norm_smul_unit hva
    obtain ⟨eb, ub⟩ := eq_norm_smul_unit hvb
    have hC0 : 0 < ‖b4 (finCongr hd a)‖ * ‖b4 (finCongr hd b)‖ :=
      mul_pos (norm_pos_iff.mpr hva) (norm_pos_iff.mpr hvb)
    obtain ⟨k0, hk0⟩ := R.metric_converges K' hK' hK'c 0 _ (div_pos hη hC0)
    refine eventually_atTop.mpr ⟨k0, fun i hi p hp => ?_⟩
    have h := hk0 i hi 0 le_rfl (p.1, p.2, ‖b4 (finCongr hd a)‖⁻¹ • b4 (finCongr hd a),
      ‖b4 (finCongr hd b)‖⁻¹ • b4 (finCongr hd b))
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2, ua, ub⟩
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have e1 := rowMetricCoord_smul (X (L.subsequence (R.subsequence i))).data.S.base.metric
      (t (L.subsequence (R.subsequence i))) (L.chart (R.subsequence i)) c p.1 p.2
      (‖b4 (finCongr hd a)‖⁻¹ • b4 (finCongr hd a)) (‖b4 (finCongr hd b)‖⁻¹ • b4 (finCongr hd b))
      ‖b4 (finCongr hd a)‖ ‖b4 (finCongr hd b)‖
    have e2 := limitMetricCoord_smul L.metric c p.1 p.2
      (‖b4 (finCongr hd a)‖⁻¹ • b4 (finCongr hd a)) (‖b4 (finCongr hd b)‖⁻¹ • b4 (finCongr hd b))
      ‖b4 (finCongr hd a)‖ ‖b4 (finCongr hd b)‖
    rw [← ea, ← eb] at e1 e2
    rw [Real.dist_eq]
    change |rowMetricCoord (X (L.subsequence (R.subsequence i))).data.S.base.metric
      (t (L.subsequence (R.subsequence i))) (L.chart (R.subsequence i)) c
      (p.1, p.2, b4 (finCongr hd a), b4 (finCongr hd b)) -
      limitMetricCoord L.metric c (p.1, p.2, b4 (finCongr hd a), b4 (finCongr hd b))| ≤ η
    rw [e1, e2, ← mul_sub, abs_mul, abs_of_pos hC0]
    calc _ ≤ ‖b4 (finCongr hd a)‖ * ‖b4 (finCongr hd b)‖ *
          (η / (‖b4 (finCongr hd a)‖ * ‖b4 (finCongr hd b)‖)) := by gcongr
      _ = η := mul_div_cancel₀ _ hC0.ne'
  -- the potentials converge
  have hkP : UConv kP fL B := by
    intro η hη
    obtain ⟨k0, hk0⟩ := R.potential_converges B hBc hBsub 0 η hη
    refine eventually_atTop.mpr ⟨k0, fun i hi p hp => ?_⟩
    have h := hk0 i hi 0 le_rfl p hp
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    rw [Real.dist_eq]
    exact h
  have hag : UConv (fun i (_ : ℝ × EuclideanSpace ℝ (Fin 4)) => ag i) (fun _ => L.age) B :=
    UConv.of_tendsto (L.age_converges.comp R.strictMono.tendsto_atTop) B
  have hV : UConv (fun i p => (p.1, ag i, kP i p, GRow i p, GLim p))
      (fun p => (p.1, L.age, fL p, GLim p, GLim p)) B :=
    (UConv.const (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => p.1) B).prodMk
      (hag.prodMk (hkP.prodMk (hGI.prodMk (UConv.const GLim B))))
  -- the limit Gram matrix
  have hGLdet (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
      (Matrix.of (GLim p)).det = (paramGramMatrix (I := 𝓡 4) L.metric c.symm p.2).det := by
    have e : Matrix.of (GLim p) = (paramGramMatrix (I := 𝓡 4) L.metric c.symm p.2).submatrix
        (finCongr hd) (finCongr hd) := by
      ext a b
      rfl
    rw [e, Matrix.det_submatrix_equiv_self]
  have hGLpos (p : ℝ × EuclideanSpace ℝ (Fin 4)) (hp : p.2 ∈ c.target) :
      0 < (Matrix.of (GLim p)).det := by
    rw [hGLdet p]
    exact (paramGramMatrix_posDef_of_injective _ _ (hmd.symm.mfderiv_injective hp)).det_pos
  have hGLc : ContinuousOn GLim B := by
    have hP := (contDiffOn_pullback_metric_coefficients L.metric c.open_target hcs).continuousOn
    have hP2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
        pullbackMetricCoefficients L.metric c.symm p.2) B :=
      hP.comp continuous_snd.continuousOn fun p hp => hKt hp.2
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    exact (hP2.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hfLc : ContinuousOn fL B := R.potential_smooth.continuousOn.mono hBsub
  have hVc : ContinuousOn (fun p => (p.1, L.age, fL p, GLim p, GLim p)) B :=
    continuousOn_fst.prodMk (continuousOn_const.prodMk (hfLc.prodMk (hGLc.prodMk hGLc)))
  -- the density as a function of the data
  let Φ : ℝ × ℝ × ℝ × (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) ×
      (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) → ℝ := fun q =>
    (4 * Real.pi * (q.2.1 - q.1))⁻¹ ^ 2 * Real.exp (-q.2.2.1) *
      (Real.sqrt (Matrix.of q.2.2.2.1).det / Real.sqrt (Matrix.of q.2.2.2.2).det)
  have hdetc : Continuous fun G : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ =>
      (Matrix.of G).det :=
    continuous_id.matrix_det
  have hΦc : ∀ q ∈ (fun p => (p.1, L.age, fL p, GLim p, GLim p)) '' B, ContinuousAt Φ q := by
    rintro _ ⟨p, hp, rfl⟩
    have hne : L.age - p.1 ≠ 0 := by
      have := hp.1.2
      linarith
    have hdp := hGLpos p (hKt hp.2)
    refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
    · exact ((continuousAt_const.mul ((continuous_fst.comp continuous_snd).continuousAt.sub
        continuous_fst.continuousAt)).inv₀ (mul_ne_zero (by positivity) hne)).pow 2
    · exact (Real.continuous_exp.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).neg).continuousAt
    · refine ContinuousAt.div ?_ ?_ (Real.sqrt_pos.mpr hdp).ne'
      · exact (Real.continuous_sqrt.comp (hdetc.comp (continuous_fst.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))).continuousAt
      · exact (Real.continuous_sqrt.comp (hdetc.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))).continuousAt
  have hU := hV.comp (hBc.image_of_continuousOn hVc) (fun p hp => mem_image_of_mem _ hp) hΦc
  intro η hη
  filter_upwards [hU η hη, hdom] with i hi hidom σ hσ x hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hzt := hKt hz
  have h := hi (σ, z) ⟨hσ, hz⟩
  rw [Real.dist_eq] at h
  have hlim : Φ (σ, L.age, fL (σ, z), GLim (σ, z), GLim (σ, z)) = R.density σ (c.symm z) := by
    have := (Real.sqrt_pos.mpr (hGLpos (σ, z) hzt)).ne'
    change (4 * Real.pi * (L.age - σ))⁻¹ ^ 2 * Real.exp (-R.potential σ (c.symm z)) *
      (Real.sqrt (Matrix.of (GLim (σ, z))).det / Real.sqrt (Matrix.of (GLim (σ, z))).det) = _
    rw [div_self this, mul_one]
    rfl
  have hrow : Φ (σ, ag i, kP i (σ, z), GRow i (σ, z), GLim (σ, z)) =
      coordDensity L c (modelEquiv hd) (R.subsequence i)
        (t (L.subsequence (R.subsequence i)) + σ) z := by
    obtain ⟨hks, hsT⟩ := hslab i σ hσ
    have hK := (X (L.subsequence (R.subsequence i))).isKernel.positive _ _ hks hsT le_rfl
      (X (L.subsequence (R.subsequence i))).data.basepoint
      (L.chart (R.subsequence i) (c.symm z))
    have hgap : 0 < (X (L.subsequence (R.subsequence i))).time -
        (t (L.subsequence (R.subsequence i)) + σ) := by linarith
    have hker := inv_sq_mul_exp_neg_kernelPotential hdim
      (X (L.subsequence (R.subsequence i))).data.S.base.metric
      (X (L.subsequence (R.subsequence i))).kernel hK hgap
    have e1 : (4 * Real.pi * (ag i - σ))⁻¹ ^ 2 * Real.exp (-kP i (σ, z)) =
        (X (L.subsequence (R.subsequence i))).kernel
          (X (L.subsequence (R.subsequence i))).data.basepoint
          (X (L.subsequence (R.subsequence i))).time (L.chart (R.subsequence i) (c.symm z))
          (t (L.subsequence (R.subsequence i)) + σ) := by
      have hagσ : ag i - σ = (X (L.subsequence (R.subsequence i))).time -
          (t (L.subsequence (R.subsequence i)) + σ) := by
        change (X (L.subsequence (R.subsequence i))).time -
          t (L.subsequence (R.subsequence i)) - σ = _
        ring
      rw [hagσ]
      exact hker
    have hpdh : Real.sqrt (Matrix.of (GLim (σ, z))).det =
        paramDensity (I := 𝓡 4) L.metric c.symm z := by
      rw [paramDensity_apply, hGLdet]
    have hpdg : Real.sqrt (Matrix.of (GRow i (σ, z))).det =
        paramDensity (I := 𝓘(ℝ, E))
          ((X (L.subsequence (R.subsequence i))).data.S.base.metric
            (t (L.subsequence (R.subsequence i)) + σ))
          (rowParam L c (modelEquiv hd) (R.subsequence i)) ((modelEquiv hd).symm z) := by
      rw [paramDensity_apply]
      congr 2
      ext a b
      have hzd := hidom ⟨z, hz, rfl⟩
      obtain ⟨w, rfl⟩ : ∃ w, z = modelEquiv hd w :=
        ⟨(modelEquiv hd).symm z, ((modelEquiv hd).apply_symm_apply z).symm⟩
      rw [(modelEquiv hd).symm_apply_apply, paramGramMatrix_rowParam L hc hd _ _ hzt hzd]
      rfl
    change (4 * Real.pi * (ag i - σ))⁻¹ ^ 2 * Real.exp (-kP i (σ, z)) *
      (Real.sqrt (Matrix.of (GRow i (σ, z))).det / Real.sqrt (Matrix.of (GLim (σ, z))).det) = _
    rw [e1, hpdg, hpdh]
    rfl
  have hx' : c.symm z ∈ c.symm '' K' := ⟨z, hz, rfl⟩
  have hdens0 : 0 ≤ R.density σ (c.symm z) := by
    unfold RadialWindow.density
    positivity
  unfold chartDensity
  rw [piecewise_eq_of_mem _ _ _ hx', c.right_inv hzt]
  calc _ ≤ |coordDensity L c (modelEquiv hd) (R.subsequence i)
          (t (L.subsequence (R.subsequence i)) + σ) z - R.density σ (c.symm z)| :=
        abs_max_zero_sub_le hdens0
    _ = |Φ (σ, ag i, kP i (σ, z), GRow i (σ, z), GLim (σ, z)) -
          Φ (σ, L.age, fL (σ, z), GLim (σ, z), GLim (σ, z))| := by rw [hrow, hlim]
    _ ≤ η := h

/-! ## The density statement -/

/-- **The pulled back row measures in a chart of the limit** (`RadialChartDensityStatement`). -/
theorem radialChartDensity {k : ℕ} : RadialChartDensityStatement.{u} E k := by
  intro hdim A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c
  have hd : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [finrank_euclideanSpace_fin, hdim]
  have hKt : K' ⊆ c.target := hK'.trans R.nbhd_subset
  have hScpt : IsCompact (c.symm '' K') :=
    hK'c.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  have hw := R.width_le
  have hslab : ∀ i, ∀ σ ∈ Icc σ₀ σ₁,
      (X (L.subsequence (R.subsequence i))).kernelStart ≤ t (L.subsequence (R.subsequence i)) + σ ∧
        t (L.subsequence (R.subsequence i)) + σ < (X (L.subsequence (R.subsequence i))).time := by
    intro i σ hσ
    have hk := hrows.kernel_start (L.subsequence (R.subsequence i))
    have h4 : 4 ≤ (δ (L.subsequence (R.subsequence i)))⁻¹ := by
      have h := one_div_le_one_div_of_le (hrows.tolerance_pos (L.subsequence (R.subsequence i)))
        (hrows.tolerance_le (L.subsequence (R.subsequence i)))
      simpa using h
    simp only [splittingStart, one_pow, mul_one] at hk
    have ha := hage (L.subsequence (R.subsequence i))
    constructor <;> linarith [hσ.1, hσ.2, ha.1, ha.2]
  have hdom : ∀ᶠ i in atTop, c.symm '' K' ⊆ L.domain (R.subsequence i) :=
    R.strictMono.tendsto_atTop.eventually (L.exhausts _ hScpt)
  refine ⟨fun i σ => chartDensity L c (modelEquiv hd) K' (R.subsequence i)
    (t (L.subsequence (R.subsequence i)) + σ),
    chartDensity_uconv hdim L hc R h0 h1 hK' hK'c hd hslab hdom
      (ge_of_tendsto L.age_converges (Eventually.of_forall fun i => (hage _).1)), ?_⟩
  filter_upwards [hdom] with i hi σ hσ
  exact pullbackMeasure_restrict_eq L hc hK'c hKt hd _ _ hi (hslab i σ hσ).1 (hslab i σ hσ).2

end Chart

end RadialChartDensity
end RicciFlow.Bamler.Structure
