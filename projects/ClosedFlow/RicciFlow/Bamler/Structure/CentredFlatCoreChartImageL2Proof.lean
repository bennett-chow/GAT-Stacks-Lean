/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreJetBoundsProof
import RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhood
import RicciFlow.Analysis.Manifold.PulledBackGramDensity
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.DensityComparison

/-! # The local `L²` bound of the centred coordinates on chart images

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX line 6454, proof l.6465–6489) and its use with `HKCorPnbhdinPstar` (HK paper
arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(a), l.1916–1925) in the proof of
`Lem_almost_eucl_slice_loc` (l.6512).

`centredChartImageL2Bound_of_children` closes `CentredChartImageL2BoundStatement`
(`CentredFlatCoreJetBoundsProof.lean`) over two children:

* `CentredPolePStarCoordBoundStatement` — `Lem_splitting_map_HE_control_beyond` at the pole:
  the centred coordinates are eventually bounded on the `P*`-neighbourhood
  `P*(pᵢ, Tᵢ; Λ, -1/8, 1/8)` of the supplied kernel, for every `Λ`;
* `CentredChartWindowPStarStatement` — `Cor_P_sub_Pvar`(a): under the flat window convergence,
  `χᵢ(B̄(0, ρ)) × [Tᵢ - 1/8, Tᵢ + 1/8]` eventually lies in such a `P*`-neighbourhood.

The volume part is proved here (`eventually_volume_chartImage_le`): the pulled-back metrics are
eventually `≤ 2 δ` on `[a, b] × B̄(0, ρ)`, so the area formula
(`riemannianVolumeMeasure_image_le_of_isCompact`, `paramDensity_le_rpow_mul_sqrt_det`) bounds
the volume of `χᵢ(B̄(0, ρ))` at every time of the window by a fixed constant.

No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer, all-`Δ` or `WorkingAssumptionStatement`
input enters the children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child: `Lem_splitting_map_HE_control_beyond` at the pole** (TeX line 6454). Rows as in
`CentredChartImageL2BoundStatement`, with pole times `Tᵢ`: for every spatial `P*`-radius `Λ`,
the centred coordinates `Yᵢ = Bᵢ (yᵢ - yᵢ(pᵢ, Tᵢ))` are eventually bounded, uniformly in `i`, on
the two-sided `P*`-neighbourhood `P*(pᵢ, Tᵢ; Λ, -1/8, 1/8)` of the supplied kernel.

*Why true.* (Units `r = 1`, `t₀ = Tᵢ`.) By monotonicity of `W₁` under the conjugate heat flow,
`P*(pᵢ, Tᵢ; Λ, -1/8, 1/8) ⊆ P*(pᵢ, Tᵢ; r')` with `r' = Λ + 1`. `Yᵢ` solves the heat equation on
`[Tᵢ - δᵢ⁻¹, Tᵢ + 1]`, is a strong `(2, δᵢ, 1)`-splitting map at `(pᵢ, Tᵢ)`, and
`N_{pᵢ, Tᵢ}(δᵢ⁻¹) ≥ -A`; so for `δᵢ ≤ ε̄(ζ)`, `ζ = 1/r'`, i.e. eventually,
`Lem_splitting_map_HE_control_beyond` gives `|Yᵢ| ≤ C(A) r'` on `P*(pᵢ, Tᵢ; r')` (only the
times `≤ Tᵢ + 1/8` are used, so the reproduction `Yᵢ(x₁, t₁) = ∫ Yᵢ dν_{x₁, t₁; s}` stays inside
the heat band). The proof (l.6476–6489): `dν¹_s ≤ C(Y, α) e^{α f₀} dν⁰_s`
(`Prop_inheriting_bounds`), Cauchy–Schwarz against `∫ Y² dν⁰_s ≤ C` (strong splitting) and
`∫ e^{2α f₀} dν⁰_s ≤ C` (`Prop_int_ealphaf`). -/
def CentredPolePStarCoordBoundStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  (∀ i, Icc (splittingStart (T i) (δ i) 1) (T i + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (T i) (δ i) 1) →
  (∀ i, T i + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (T i) (δ i) 1) (T i + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (T i) (δ i) 1) (T i + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (T i) (δ i) 1) (T i + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (T i) (δ i) 1) (T i) (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (T i)) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (T i) (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (T i) (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (T i) (δ i) 1 (p i)) →
  ∀ (Λ : ℝ≥0) (j : Fin 2), ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ w ∈ kernelParabolicNeighborhood (X i).isKernel (p i, T i) Λ (1 / 8) (1 / 8),
      |splittingLinearAction (B i) (poleShiftedCoordinates (y i) (T i) (p i)) j w.2 w.1| ≤ C

variable (E) in
/-- **Child: the chart window lies in a `P*`-neighbourhood** (`HKCorPnbhdinPstar`, HK paper
`Cor_P_sub_Pvar`(a), l.1916–1925). If the charts `χᵢ` (centred at `pᵢ`) pull the metrics
`g(Tᵢ + σ)`, `σ ∈ [-1/8, 1/8]`, back to metrics converging smoothly to the Euclidean one on
compacta, then for every `ρ` there is `Λ` with `(χᵢ x, Tᵢ + σ) ∈ P*(pᵢ, Tᵢ; Λ, -1/8, 1/8)`
eventually, for all `|x| ≤ ρ` and `σ ∈ [-1/8, 1/8]`.

*Why true.* The pulled-back metrics are eventually `≥ ½ δ` and `≤ 2 δ` on `B̄(0, R)`,
`R = 3(2ρ + 1)`, and `χᵢ` is injective with open image there, so a time-`Tᵢ` curve from `pᵢ`
of length `< 2ρ + 1` cannot leave `χᵢ(B(0, R))`: `B(pᵢ, Tᵢ, 2ρ + 1) ⊆ χᵢ(B(0, R))`, and the
segment gives `d_{Tᵢ}(pᵢ, χᵢ x) ≤ √2 ρ < 2ρ + 1`. The `C²` convergence gives `|Ric| ≤ 1` on
`χᵢ(B̄(0, R)) × [Tᵢ - 1/8, Tᵢ + 1/8] ⊇ P(pᵢ, Tᵢ; 2ρ + 1, -1/8, 1/8)` eventually, so
`Cor_P_sub_Pvar`(a) (with `r = 1`, `A = 2ρ + 1`, `K = 1`, `T^± = 1/8`; the kernel slab
contains `[Tᵢ - 100, Tᵢ + 100]`) gives
`P(pᵢ, Tᵢ; 2ρ + 1, -1/8, 1/8) ⊆ P*(pᵢ, Tᵢ; A', -1/8, 1/8)`; take `Λ = A'`. -/
def CentredChartWindowPStarStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set E4) (χ : ∀ i, E4 → (X i).data.M),
  (∀ i, Icc (T i - 100) (T i + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ T i - 100) → (∀ i, T i + 100 ≤ (X i).time) →
  CentredChartsRegular X p U χ → FlatWindowConverges X T χ (-1 / 8) (1 / 8) →
  ∀ ρ : ℝ, ∃ Λ : ℝ≥0, ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8),
    ∀ x ∈ Metric.closedBall (0 : E4) ρ,
      (χ i x, T i + σ) ∈ kernelParabolicNeighborhood (X i).isKernel (p i, T i) Λ (1 / 8) (1 / 8)

/-! ## The volume of the chart images -/

/-- **Chart images have eventually bounded volume** (proved). Under flat window convergence on
`[a, b]`, the time-`(Sᵢ + σ)` volume of `χᵢ(B̄(0, ρ))` is eventually bounded, uniformly in
`σ ∈ [a, b]`: the pulled-back metric is `≤ 2 δ` there, so the parametric density of `χᵢ` (read
through a linear isometry `E ≃ ℝ⁴`) is at most `2² √det`, and the area inequality applies. -/
theorem eventually_volume_chartImage_le (hdim : Module.finrank ℝ E = 4)
    {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {U : ℕ → Set E4} {χ : ∀ i, E4 → (X i).data.M}
    (hch : CentredChartsRegular X p U χ) {a b : ℝ} (hflat : FlatWindowConverges X S χ a b)
    (ρ : ℝ) :
    ∃ V : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Icc a b,
      riemannianVolumeMeasure 𝓘(ℝ, E) (X i).data.M ((X i).data.S.base.metric (S i + σ))
        (χ i '' Metric.closedBall 0 ρ) ≤ ENNReal.ofReal V := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set e : E ≃ₗᵢ[ℝ] E4 := ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  set e' : E ≃L[ℝ] E4 := e.toContinuousLinearEquiv
  set K : Set E4 := Metric.closedBall 0 ρ
  have hK : IsCompact K := isCompact_closedBall 0 ρ
  set K' : Set E := e' ⁻¹' K with hK'def
  have hK' : IsCompact K' := e'.toHomeomorph.isCompact_preimage.mpr hK
  set c₁ : ℝ := (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    Real.sqrt (LinearMap.BilinForm.toMatrix
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (innerₗ E)).det
  have hc₁0 : 0 ≤ c₁ := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hfin : modelHaar (E := E) K' ≠ ⊤ := hK'.measure_lt_top.ne
  refine ⟨c₁ * (modelHaar (E := E) K').toReal, ?_⟩
  obtain ⟨k0, hk0⟩ := hflat K hK 0 1 one_pos
  filter_upwards [hch.2.1 K hK, eventually_ge_atTop k0] with i hKU hi σ hσ
  set g := (X i).data.S.base.metric
  -- the pulled-back metric is at most twice the Euclidean one on `K`
  have hunit : ∀ y ∈ K, ∀ u : E4, ‖u‖ ≤ 1 →
      chartMetricFamily g (S i) (χ i) (σ, y, u, u) ≤ 2 := by
    intro y hy u hu
    have hmem : ((σ, y, u, u) : ℝ × E4 × E4 × E4) ∈ Icc a b ×ˢ
        (K ×ˢ (Metric.closedBall (0 : E4) 1 ×ˢ Metric.closedBall (0 : E4) 1)) :=
      ⟨hσ, hy, mem_closedBall_zero_iff.mpr hu, mem_closedBall_zero_iff.mpr hu⟩
    have hd : |chartMetricFamily g (S i) (χ i) (σ, y, u, u) - inner ℝ u u| ≤ 1 := by
      have h := hk0 i hi 0 le_rfl _ hmem
      rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h
    have hin : inner ℝ u u ≤ (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq]
      nlinarith [norm_nonneg u]
    have h3 := le_abs_self (chartMetricFamily g (S i) (χ i) (σ, y, u, u) - inner ℝ u u)
    linarith
  have hup : ∀ y ∈ K, ∀ w : E4,
      chartMetricFamily g (S i) (χ i) (σ, y, w, w) ≤ 2 * ‖w‖ ^ 2 := by
    intro y hy w
    by_cases hw : w = 0
    · subst hw
      have h0 := chartMetricFamily_smul g (S i) (χ i) σ y 0 0 0 0
      rw [smul_zero, zero_mul, zero_mul] at h0
      rw [h0, norm_zero]
      norm_num
    · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hu : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have hw' : ‖w‖ • (‖w‖⁻¹ • w) = w := by
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have hs := chartMetricFamily_smul g (S i) (χ i) σ y (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) ‖w‖ ‖w‖
      rw [hw'] at hs
      rw [hs]
      have h2 := hunit y hy _ hu
      have hnn : 0 ≤ ‖w‖ * ‖w‖ := by positivity
      nlinarith
  -- the parametric density of `χᵢ ∘ e'` is at most `c₁` on `K'`
  have hpd : ∀ x ∈ K', paramDensity (I := 𝓘(ℝ, E)) (g (S i + σ)) (χ i ∘ e') x ≤ c₁ := by
    intro x hx
    refine paramDensity_le_rpow_mul_sqrt_det (I := 𝓘(ℝ, E)) (g (S i + σ)) (χ i ∘ e') x
      (B := innerₗ E) (fun u v => real_inner_comm v u) (by norm_num : (0 : ℝ) ≤ 2)
      (fun v => ?_)
    have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (χ i ∘ e') x v =
        mfderiv (𝓡 4) 𝓘(ℝ, E) (χ i) (e' x) (e' v) :=
      RicciFlow.Analysis.Manifold.PulledBackTests.mfderiv_comp_comp_equiv (χ i) id e' x v
    have hnorm : innerₗ E v v = ‖e' v‖ ^ 2 := by
      rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq]
      exact (congrArg (· ^ 2) (e.norm_map v)).symm
    rw [hd, hnorm]
    exact hup (e' x) hx (e' v)
  -- the area inequality
  have hU' : IsOpen (e' ⁻¹' U i) := ((hch.1 i).1).preimage e'.continuous
  have hKU' : K' ⊆ e' ⁻¹' U i := preimage_mono hKU
  have hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (χ i ∘ e') (e' ⁻¹' U i) :=
    ((hch.2.2 i).1.of_le (by exact_mod_cast le_top)).comp e'.contDiff.contMDiff.contMDiffOn
      (fun x hx => hx)
  have hvol := riemannianVolumeMeasure_image_le_of_isCompact (I := 𝓘(ℝ, E))
    (g (S i + σ)) hU' hK' hKU' hF
  have himg : (χ i ∘ e') '' K' = χ i '' K := by
    rw [image_comp, hK'def, e'.surjective.image_preimage]
  rw [himg] at hvol
  calc riemannianVolumeMeasure 𝓘(ℝ, E) (X i).data.M (g (S i + σ)) (χ i '' K)
      ≤ ∫⁻ x in K', ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) (g (S i + σ)) (χ i ∘ e') x)
          ∂(modelHaar (E := E)) := hvol
    _ ≤ ∫⁻ _ in K', ENNReal.ofReal c₁ ∂(modelHaar (E := E)) :=
        setLIntegral_mono' hK'.isClosed.measurableSet fun x hx =>
          ENNReal.ofReal_le_ofReal (hpd x hx)
    _ = ENNReal.ofReal c₁ * modelHaar (E := E) K' := setLIntegral_const _ _
    _ = ENNReal.ofReal (c₁ * (modelHaar (E := E) K').toReal) := by
        rw [ENNReal.ofReal_mul hc₁0, ENNReal.ofReal_toReal hfin]

/-! ## The assembly -/

/-- **`CentredChartImageL2BoundStatement` over its two children.** For `ρ` and `j`: the window
child gives `Λ` with the chart window inside `P*(pᵢ, Tᵢ; Λ, -1/8, 1/8)`, the pole child bounds
`|Y| ≤ C` there, the chart images have volume `≤ V`, so the integral is at most `C² V`. -/
theorem centredChartImageL2Bound_of_children
    (hpole : CentredPolePStarCoordBoundStatement.{u} E)
    (hwin : CentredChartWindowPStarStatement.{u} E) :
    CentredChartImageL2BoundStatement.{u} E := by
  intro hdim _ A X _ y _ _ _ z p B δ _ hδ0 hδ hδ1 _ _ hreg hks hXt hy hheat hent hrad hsplit
    hstatic _ φ hφ U χ hch hflat ρ j
  set T : ℕ → ℝ := fun i => (z i).time
  have h100 : ∀ i, splittingStart (T i) (δ i) 1 ≤ T i - 100 := fun i =>
    splittingStart_le_sub_hundred (hδ0 i) (hδ1 i)
  obtain ⟨Λ, hΛ⟩ := hwin hdim (fun i => X (φ i)) (fun i => T (φ i)) (fun i => p (φ i)) U χ
    (fun i => fun t ht => hreg (φ i) ⟨(h100 (φ i)).trans ht.1, ht.2⟩)
    (fun i => (hks (φ i)).trans (h100 (φ i))) (fun i => hXt (φ i)) hch hflat ρ
  obtain ⟨C, hC⟩ := hpole hdim A X y T p B δ hδ0 hδ hδ1 hreg hks hXt hy hheat hent hrad hsplit
    hstatic Λ j
  obtain ⟨V, hV⟩ := eventually_volume_chartImage_le hdim hch hflat ρ
  refine ⟨C ^ 2 * V, ?_⟩
  filter_upwards [hΛ, hφ.tendsto_atTop.eventually hC, hV, hch.2.1 _ (isCompact_closedBall
    (0 : E4) ρ)] with i hΛi hCi hVi hKU σ hσ
  have hmeas : MeasurableSet (χ i '' Metric.closedBall 0 ρ) :=
    ((isCompact_closedBall (0 : E4) ρ).image_of_continuousOn
      ((hch.2.2 i).1.continuousOn.mono hKU)).isClosed.measurableSet
  have hpt : ∀ x ∈ χ i '' Metric.closedBall 0 ρ,
      ENNReal.ofReal (centredCoords B y (fun i => (z i).time) p φ i j
        ((z (φ i)).time + σ) x ^ 2) ≤ ENNReal.ofReal (C ^ 2) := by
    rintro _ ⟨x, hx, rfl⟩
    have h := hCi (χ i x, T (φ i) + σ) (hΛi σ hσ x hx)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc ∫⁻ x in χ i '' Metric.closedBall 0 ρ,
        ENNReal.ofReal (centredCoords B y (fun i => (z i).time) p φ i j
          ((z (φ i)).time + σ) x ^ 2)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
          ((X (φ i)).data.S.base.metric ((z (φ i)).time + σ))
      ≤ ∫⁻ _ in χ i '' Metric.closedBall 0 ρ, ENNReal.ofReal (C ^ 2)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
          ((X (φ i)).data.S.base.metric ((z (φ i)).time + σ)) :=
        setLIntegral_mono' hmeas hpt
    _ = ENNReal.ofReal (C ^ 2) * riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
          ((X (φ i)).data.S.base.metric ((z (φ i)).time + σ))
          (χ i '' Metric.closedBall 0 ρ) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (C ^ 2) * ENNReal.ofReal V := by
        exact mul_le_mul_of_nonneg_left (hVi σ hσ) (by positivity)
    _ = ENNReal.ofReal (C ^ 2 * V) := (ENNReal.ofReal_mul (sq_nonneg C)).symm

end RicciFlow.Bamler.Structure
