/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueRicciBoundsProof
import RicciFlow.Bamler.Structure.AlmostStatic
import RicciFlow.Analysis.Manifold.PulledBackGramDensity
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.InjectiveAreaInequality
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.DensityComparison
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # The `L²` decay of the row Ricci coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561 (the rows are almost static
at scale one), with Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence`
(Theorem 9.31) for the glued maps.

`rowSliceGlueRicciL2Decay` proves `RowSliceGlueRicciL2DecayStatementGen E n k Δ`
(`RowSliceGenGlueRicciDecayProof.lean`) with no new child.

*Scale.* The rows are `(δᵢ, 1)`-static in the literal sense (`SplitStaticRows.static`,
`IsAlmostStatic … 1`), so `∫_{-δᵢ⁻¹}^{-δᵢ} ∫ |Ric|² dν_t dt ≤ δᵢ` at scale `r = 1`; no
scale-normalized staticity enters.

*Proof.* Write `Φᵢ = ψᵢ(φ(c'⁻¹ ·, -a))`, `gᵢ(t)` the row metrics and `Rᵢ = rowRicciCoord`.
As in `rowSliceGlueRicciBounds`, Shi's chart bound `ricciFlowChartMetricFamilyBound` gives, on
`(-r², r²) × U` with `K ⊆ U`, eventual uniform bounds of the coordinate metrics
`Hᵢ(σ, z, v, w) = gᵢ(-a + σ)(dΦᵢ v, dΦᵢ w)` and uniform ellipticity `λ |v|² ≤ Hᵢ(σ, z, v, v)`.
`density_lower` gives a kernel floor `c₀` on `Φᵢ(K)` at the times `-a + σ`, `|σ| ≤ η`.

* Pointwise (`ricciTensor_sq_le_normSq`, polarization of `|Ric(u, u)| ≤ n |Ric| g(u, u)`):
  `Rᵢ² ≤ n² C₀² |Ric|²(Φᵢ z)` on `[-η, η] × K × B̄_ρ × B̄_ρ`, `C₀` the bound of `Hᵢ` there.
* Area (`setLIntegral_comp_le_chartAreaConst`): an injective `C¹` map with
  `λ |v|² ≤ |dΦ v|²` satisfies `∫_K f(Φ z) dz ≤ C(λ) ∫_{Φ(K)} f dvol_g`
  (`lintegral_paramDensity_mul_le_lintegral_image`, `rpow_mul_sqrt_det_le_paramDensity`).
* Kernel floor (`setLIntegral_le_inv_mul_withDensity`): `∫_{Φ(K)} f dvol ≤ c₀⁻¹ ∫ f dν_t`.
* Tonelli inequality (`lintegral_prod_le`) and the translation `σ ↦ -a + σ` reduce the
  integral to `C ∫_{-a-η}^{-a+η} ∫ |Ric|² dν_t dt ≤ C δᵢ → 0` (`η ≤ 1/8`, `δᵢ ≤ 1/4`).

No measurability of the integrands is used: all integral steps are inequalities valid for
arbitrary `ℝ≥0∞`-valued functions.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.ParabolicInterior
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Generic estimates -/

/-- **Polarized Ricci bound.** `Ric(v, w)² ≤ n² |Ric|² (g(v, v) + g(w, w))² / 4`. -/
theorem ricciTensor_sq_le_normSq {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [SigmaCompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    ricciTensor g x v w ^ 2 ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
      normSq0S g x 2 (metricRicciAt g x) * (g.inner x v v + g.inner x w w) ^ 2 / 4 := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set N : ℝ := Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) with hN
  have hq : ∀ u : TangentSpace 𝓘(ℝ, E) x, |ricciTensor g x u u| ≤ n * N * g.inner x u u := by
    intro u
    have h := tensor02_quadForm_abs_le_normSq0S g (metricRicciAt g x) u
    rw [metricRicciAt_apply_eq_ricciTensor] at h
    exact h
  have hs := ricciTensor_symm g x w v
  have hR : ricciTensor g x (v + w) (v + w) - ricciTensor g x (v - w) (v - w) =
      4 * ricciTensor g x v w := by
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
    linarith
  have hG : g.inner x (v + w) (v + w) + g.inner x (v - w) (v - w) =
      2 * (g.inner x v v + g.inner x w w) := by
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
    ring
  have hsum : n * N * g.inner x (v + w) (v + w) + n * N * g.inner x (v - w) (v - w) =
      2 * (n * N * (g.inner x v v + g.inner x w w)) := by
    rw [← mul_add, hG]
    ring
  obtain ⟨h1l, h1u⟩ := abs_le.1 (hq (v + w))
  obtain ⟨h2l, h2u⟩ := abs_le.1 (hq (v - w))
  have key : |ricciTensor g x v w| ≤ n * N * (g.inner x v v + g.inner x w w) / 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hNN : N ^ 2 = normSq0S g x 2 (metricRicciAt g x) :=
    Real.sq_sqrt (normSq0S_nonneg g x 2 _)
  rw [← hNN]
  calc ricciTensor g x v w ^ 2 = |ricciTensor g x v w| ^ 2 := (sq_abs _).symm
    _ ≤ (n * N * (g.inner x v v + g.inner x w w) / 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) key 2
    _ = n ^ 2 * N ^ 2 * (g.inner x v v + g.inner x w w) ^ 2 / 4 := by ring

/-- **A kernel floor bounds the volume integral by the kernel integral.** -/
theorem setLIntegral_le_inv_mul_withDensity {α : Type*} [TopologicalSpace α] [T2Space α]
    (μ : @Measure α (borel α)) {S : Set α} (hS : IsCompact S) {k : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hk : ∀ y ∈ S, c ≤ k y) (f : α → ℝ≥0∞) :
    ∫⁻ y in S, f y ∂μ ≤ (ENNReal.ofReal c)⁻¹ *
      ∫⁻ y, f y ∂(μ.withDensity fun y => ENNReal.ofReal (k y)) := by
  let : MeasurableSpace α := borel α
  have : BorelSpace α := ⟨rfl⟩
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hle : ENNReal.ofReal c • μ.restrict S ≤ μ.withDensity fun y => ENNReal.ofReal (k y) := by
    rw [← withDensity_const, ← withDensity_indicator hSm]
    refine withDensity_mono (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · simp only [indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (hk y hy)
    · simp only [indicator_of_notMem hy]
      exact zero_le
  calc ∫⁻ y in S, f y ∂μ
      = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * ∫⁻ y in S, f y ∂μ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    _ = (ENNReal.ofReal c)⁻¹ * ∫⁻ y, f y ∂(ENNReal.ofReal c • μ.restrict S) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ _ := mul_le_mul_right (lintegral_mono' hle le_rfl) _

/-- **Tonelli's inequality on a product set**, for arbitrary integrands. -/
theorem setLIntegral_prod_le_iter {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] (s : Set α) (t : Set β)
    (f : α × β → ℝ≥0∞) :
    ∫⁻ q in s ×ˢ t, f q ≤ ∫⁻ x in s, ∫⁻ y in t, f (x, y) := by
  rw [Measure.volume_eq_prod α β, ← Measure.prod_restrict]
  exact lintegral_prod_le f

variable (E) in
/-- The constant of the chart area bound: `(λ^{n/2} √det B · s)⁻¹`, `B` the Gram matrix of the
model basis and `s` the scalar factor of the model Haar measure against volume. -/
def chartAreaConst (lam : ℝ) : ℝ≥0∞ :=
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  (ENNReal.ofReal (lam ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.sqrt (LinearMap.BilinForm.toMatrix
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (innerₗ E)).det) *
    (Measure.addHaarScalarFactor (modelHaar (E := E)) (volume : Measure E) : ℝ≥0∞))⁻¹

/-- **Chart area lower bound.** For `F` injective and `C¹` near a compact `K` with
`λ |v|² ≤ g(dF v, dF v)` on `K`, `∫_K f(F z) dz ≤ C(λ) ∫_{F(K)} f dvol_g`. -/
theorem setLIntegral_comp_le_chartAreaConst {m : ℕ} (hm : Module.finrank ℝ E = m) {lam : ℝ}
    (hlam : 0 < lam) {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (F : EuclideanSpace ℝ (Fin m) → M)
    {U K : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContMDiffOn (𝓡 m) 𝓘(ℝ, E) 1 F U) (hinj : InjOn F K)
    (hlow : ∀ z ∈ K, ∀ v, lam * ‖v‖ ^ 2 ≤ g.inner (F z) (mfderiv (𝓡 m) 𝓘(ℝ, E) F z v)
      (mfderiv (𝓡 m) 𝓘(ℝ, E) F z v)) (f : M → ℝ≥0∞) :
    ∫⁻ z in K, f (F z) ≤
      chartAreaConst E lam * ∫⁻ y in F '' K, f y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set b := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E with hb
  set c₁ : ℝ := lam ^ ((Module.finrank ℝ E : ℝ) / 2) *
    Real.sqrt (LinearMap.BilinForm.toMatrix b (innerₗ E)).det with hc₁
  have hgram : LinearMap.BilinForm.toMatrix b (innerₗ E) = Matrix.gram ℝ b := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, Matrix.gram]
  have hdet : 0 < (LinearMap.BilinForm.toMatrix b (innerₗ E)).det := by
    rw [hgram]
    exact (Matrix.posDef_gram_of_linearIndependent b.linearIndependent).det_pos
  have hc₁0 : 0 < c₁ := mul_pos (Real.rpow_pos_of_pos hlam _) (Real.sqrt_pos.2 hdet)
  have hs0 : (Measure.addHaarScalarFactor (modelHaar (E := E)) (volume : Measure E) : ℝ≥0∞)
      ≠ 0 := by
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (modelHaar (E := E))
      (volume : Measure E)).ne'
  set a : ℝ≥0∞ := ENNReal.ofReal c₁ *
    (Measure.addHaarScalarFactor (modelHaar (E := E)) (volume : Measure E) : ℝ≥0∞) with ha
  have ha0 : a ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 hc₁0).ne' hs0
  have haT : a ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  have hC : chartAreaConst E lam = a⁻¹ := rfl
  set e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hm)).repr with he
  set e' : E ≃L[ℝ] EuclideanSpace ℝ (Fin m) := e.toContinuousLinearEquiv with he'
  set Ψ : E → M := F ∘ e' with hΨ
  have hU' : IsOpen (e' ⁻¹' U) := hU.preimage e'.continuous
  have hK' : MeasurableSet (e' ⁻¹' K) := (hK.isClosed.preimage e'.continuous).measurableSet
  have hKU' : e' ⁻¹' K ⊆ e' ⁻¹' U := preimage_mono hKU
  have hΨs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 Ψ (e' ⁻¹' U) :=
    hF.comp e'.contDiff.contMDiff.contMDiffOn (fun x hx => hx)
  have hinj' : InjOn Ψ (e' ⁻¹' K) := fun x hx y hy hxy => e'.injective (hinj hx hy hxy)
  have harea := lintegral_paramDensity_mul_le_lintegral_image (I := 𝓘(ℝ, E)) g hU' hK' hKU'
    hΨs hinj' f
  have himg : Ψ '' (e' ⁻¹' K) = F '' K := by
    rw [hΨ, image_comp, e'.surjective.image_preimage]
  rw [himg] at harea
  have hd : ∀ x u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x u = mfderiv (𝓡 m) 𝓘(ℝ, E) F (e' x) (e' u) :=
    fun x u => RicciFlow.Analysis.Manifold.PulledBackTests.mfderiv_comp_comp_equiv F id e' x u
  have hpd : ∀ x ∈ e' ⁻¹' K, c₁ ≤ paramDensity (I := 𝓘(ℝ, E)) g Ψ x := by
    intro x hx
    refine rpow_mul_sqrt_det_le_paramDensity g Ψ x (B := innerₗ E)
      (fun u v => real_inner_comm v u) (fun u => real_inner_self_nonneg) hlam.le (fun u => ?_)
    have hnorm : innerₗ E u u = ‖e' u‖ ^ 2 := by
      rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq]
      exact (congrArg (· ^ 2) (e.norm_map u)).symm
    rw [hnorm, hd x u]
    exact hlow (e' x) hx (e' u)
  have hlhs : ∫⁻ x in e' ⁻¹' K, f (Ψ x) ∂(modelHaar (E := E)) =
      (Measure.addHaarScalarFactor (modelHaar (E := E)) (volume : Measure E) : ℝ≥0∞) *
        ∫⁻ z in K, f (F z) := by
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul (modelHaar (E := E)) (volume : Measure E)]
    rw [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    congr 1
    exact (e.measurePreserving).setLIntegral_comp_preimage_emb
      e.toHomeomorph.measurableEmbedding (fun z => f (F z)) K
  have key : a * ∫⁻ z in K, f (F z) ≤
      ∫⁻ y in F '' K, f y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
    calc a * ∫⁻ z in K, f (F z)
        = ENNReal.ofReal c₁ * ∫⁻ x in e' ⁻¹' K, f (Ψ x) ∂(modelHaar (E := E)) := by
          rw [hlhs, ha, mul_assoc]
      _ = ∫⁻ x in e' ⁻¹' K, ENNReal.ofReal c₁ * f (Ψ x) ∂(modelHaar (E := E)) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in e' ⁻¹' K, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g Ψ x) * f (Ψ x)
            ∂(modelHaar (E := E)) :=
          setLIntegral_mono' hK' fun x hx =>
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (hpd x hx)) _
      _ ≤ _ := harea
  rw [hC]
  calc ∫⁻ z in K, f (F z) = a⁻¹ * (a * ∫⁻ z in K, f (F z)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 haT, one_mul]
    _ ≤ _ := mul_le_mul_right key _

/-- The chart area constant is finite. -/
theorem chartAreaConst_ne_top {lam : ℝ} (hlam : 0 < lam) : chartAreaConst E lam ≠ ⊤ := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set b := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E with hb
  have hgram : LinearMap.BilinForm.toMatrix b (innerₗ E) = Matrix.gram ℝ b := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, Matrix.gram]
  have hdet : 0 < (LinearMap.BilinForm.toMatrix b (innerₗ E)).det := by
    rw [hgram]
    exact (Matrix.posDef_gram_of_linearIndependent b.linearIndependent).det_pos
  have hc₁0 : 0 < lam ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.sqrt (LinearMap.BilinForm.toMatrix b (innerₗ E)).det :=
    mul_pos (Real.rpow_pos_of_pos hlam _) (Real.sqrt_pos.2 hdet)
  have hs0 : (Measure.addHaarScalarFactor (modelHaar (E := E)) (volume : Measure E) : ℝ≥0∞)
      ≠ 0 := by
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (modelHaar (E := E))
      (volume : Measure E)).ne'
  exact ENNReal.inv_ne_top.2 (mul_ne_zero (ENNReal.ofReal_pos.2 hc₁0).ne' hs0)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## The `L²` decay child -/

/-- **`RowSliceGlueRicciL2DecayStatementGen`, proved** (almost staticity at scale one, the
kernel floor, the chart area bound and Shi's chart bounds). See the module docstring. -/
theorem rowSliceGlueRicciL2Decay {n k Δ : ℕ} :
    RowSliceGlueRicciL2DecayStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv a
    ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKc hK
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hdE : φc.dim = Module.finrank ℝ E := hn.trans hdim.symm
  obtain ⟨U, hUo, hKU, hUt, hUc⟩ :=
    exists_open_between_and_isCompact_closure hK c'.open_target hKc
  have hcont : Continuous fun y : φc.Carrier => φc.toSpaceTime (y, ⟨-a, ht.1⟩) :=
    φc.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  set Kst := (fun z => φc.toSpaceTime (c'.symm z, ⟨-a, ht.1⟩)) '' closure U with hKstdef
  have hKst : IsCompact Kst :=
    hUc.image_of_continuousOn (hcont.comp_continuousOn (c'.continuousOn_symm.mono hUt))
  have hKstar : Kst ⊆ limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b
      hI hIn hcompat := by
    rintro _ ⟨z, _, rfl⟩
    exact hmem (φc.toSliceManifold ht hn (c'.symm z))
  have hdom := D.exhausts Kst hKst hKstar
  obtain ⟨r₀, hr₀, hrad⟩ := D.radius_lower Kst hKst hKstar
  set r : ℝ := min (r₀ / 2) (1 / 2) with hrdef
  have hr : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hrr : r ≤ r₀ / 2 := min_le_left _ _
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  have hr2 : 0 < r ^ 2 := by positivity
  have hrsq : r ^ 2 ≤ 1 / 4 := by nlinarith
  set Φ : ∀ i, EuclideanSpace ℝ (Fin φc.dim) → (hrows.limitRow (φ (κ i))).M :=
    fun i w => D.map i (φc.toSpaceTime (c'.symm w, ⟨-a, ht.1⟩)) with hΦ
  have hD : ∀ᶠ i in atTop, Icc (-a - r ^ 2) (-a + r ^ 2) ⊆
      (hrows.limitRow (φ (κ i))).D.carrier := by
    refine Eventually.of_forall fun i σ hσ => ?_
    have h4 := hrows.four_le_slab_length (φ (κ i))
    have h0 := htime (φ (κ i))
    change σ ∈ Icc (X (φ (κ i))).kernelStart (X (φ (κ i))).time
    rw [h0] at h4 ⊢
    exact ⟨by linarith [hσ.1, ha.2], by linarith [hσ.2, ha.1]⟩
  have hsm : ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, E) ∞ (Φ i) z := by
    filter_upwards [hdom] with i hi z hz
    have hzt : z ∈ c'.target := hUt hz
    have hO : IsOpen {y : φc.Carrier | φc.toSpaceTime (y, ⟨-a, ht.1⟩) ∈ D.domain i} :=
      (D.domain_open i).preimage hcont
    have hFat : ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, E) ∞
        (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) (c'.symm z) :=
      (D.slice_smooth φc i (-a) ht.1).contMDiffAt (hO.mem_nhds (hi (mem_image_of_mem _ hz)))
    have hsymm : ContMDiffAt (𝓡 φc.dim) (𝓡 φc.dim) ∞ c'.symm z :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
        (c'.open_target.mem_nhds hzt)
    exact hFat.comp z hsymm
  have hinj : ∀ᶠ i in atTop, InjOn (Φ i) (closure U) := by
    filter_upwards [hdom] with i hi z₁ hz₁ z₂ hz₂ he
    have h := D.injOn i (φc.toSpaceTime (c'.symm z₁, ⟨-a, ht.1⟩))
      (hi (mem_image_of_mem _ hz₁)) (φc.toSpaceTime (c'.symm z₂, ⟨-a, ht.1⟩))
      (hi (mem_image_of_mem _ hz₂)) rfl he
    have h2 := φc.isOpenEmbedding_toSpaceTime.injective h
    have h3 : c'.symm z₁ = c'.symm z₂ := congrArg Prod.fst h2
    rw [← c'.right_inv (hUt hz₁), ← c'.right_inv (hUt hz₂), h3]
  have hcurv : ∃ A' : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ∀ σ ∈ Icc (-a - r ^ 2) (-a + r ^ 2),
        Real.sqrt (normSq0S ((hrows.limitRow (φ (κ i))).S.base.metric σ) (Φ i z) 4
          ((hrows.limitRow (φ (κ i))).S.base.rm04 σ (Φ i z))) ≤ A' := by
    refine ⟨(r₀ / 2)⁻¹ ^ 2, ?_⟩
    filter_upwards [hrad, hD] with i hi hiD z hz σ hσ
    have hle := hi (φc.toSpaceTime (c'.symm z, ⟨-a, ht.1⟩)) (mem_image_of_mem _ hz)
    have h := isCurvatureRadius_of_lt (hrows.limitRow (φ (κ i))).S (half_pos hr₀)
      (((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (half_lt_self hr₀)).trans_le hle)
    rw [show (X (φ (κ i))).time = 0 from htime (φ (κ i)), zero_add] at h
    have hcr : IsCurvatureRadius (hrows.limitRow (φ (κ i))).S (Φ i z) (-a) (r₀ / 2) := h
    have hρsqr : r ^ 2 ≤ (r₀ / 2) ^ 2 := pow_le_pow_left₀ hr.le hrr 2
    have hσ2 : |σ - -a| ≤ (r₀ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    exact hcr.2 σ (hiD hσ) hσ2 _ ((le_of_eq (riemannianEDistOf_self _ _)).trans_lt
      (ENNReal.ofReal_pos.mpr (half_pos hr₀)))
  have hmetconv : ∀ p : ℕ, MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) 1)) p
      (fun i q => ((hrows.limitRow (φ (κ i))).S.base.metric (-a)).inner (Φ i q.1)
        (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) q.1 q.2.1)
        (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      (sliceMetricCoord (φc.metric (-a)) c') := by
    intro p
    have h := D.slice_metric φc (-a) ht.1 c' hc' (closure U) hUt hUc
      (fun z hz => hKstar (mem_image_of_mem _ hz)) p
    simp only [htime, zero_add] at h
    exact h
  obtain ⟨hmet, hell⟩ := ricciFlowChartMetricFamilyBound E A
    (fun i => hrows.limitRow (φ (κ i)))
    (fun _ => -a) r φc.dim Φ U c'.target (sliceMetricCoord (φc.metric (-a)) c') hdE hr hUo
    hUc c'.open_target hUt hD hsm hinj (sliceMetricCoord_contDiffOn _ hc')
    (fun z hz v hv => sliceMetricCoord_pos _ hc' hz hv) hmetconv hcurv
  -- the kernel floor
  obtain ⟨ηd, hηd, c₀, hc₀, hden⟩ := D.density_lower Kst hKst hKstar
  set η : ℝ := min (r ^ 2 / 2) ηd with hηdef
  have hη : 0 < η := lt_min (by positivity) hηd
  have hηr : η ≤ r ^ 2 / 2 := min_le_left _ _
  have hηd' : η ≤ ηd := min_le_right _ _
  have hη8 : η ≤ 1 / 8 := by linarith
  -- uniform ellipticity on `[-η, η] × K`
  have hQ₁c : IsCompact (Icc (-η) η ×ˢ K) := isCompact_Icc.prod hK
  have hQ₁W : Icc (-η) η ×ˢ K ⊆ Ioo (-r ^ 2) (r ^ 2) ×ˢ U := by
    rintro q ⟨hσ, hz⟩
    exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, hKU hz⟩
  obtain ⟨lam, hlam, hellK⟩ := hell _ hQ₁c hQ₁W
  refine ⟨η, hη, fun ρ => ?_⟩
  set B2 : Set (EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) ρ ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) ρ with hB2
  -- the upper metric bound on `[-η, η] × K × B̄_ρ × B̄_ρ`
  set Q₂ : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim)) := Icc (-η) η ×ˢ (K ×ˢ B2) with hQ₂
  have hQ₂c : IsCompact Q₂ := isCompact_Icc.prod (hK.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hQ₂W : Q₂ ⊆ Ioo (-r ^ 2) (r ^ 2) ×ˢ (U ×ˢ univ) := by
    rintro q ⟨hσ, hz, -⟩
    exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, hKU hz, mem_univ _⟩
  obtain ⟨C₀, hC₀⟩ := hmet.2 Q₂ hQ₂c hQ₂W 0
  -- the constants
  set cR : ℝ≥0∞ := ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2 * C₀ ^ 2) with hcR
  set vB : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim))) B2 with hvBdef
  have hvB : vB ≠ ⊤ :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).measure_lt_top.ne
  set K2 : ℝ≥0∞ := vB * (chartAreaConst E lam * (ENNReal.ofReal c₀)⁻¹) with hK2
  have hK2T : K2 ≠ ⊤ := ENNReal.mul_ne_top hvB (ENNReal.mul_ne_top (chartAreaConst_ne_top hlam)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc₀).ne'))
  -- the per-row bound
  have hbound : ∀ᶠ i in atTop, ∫⁻ q in Icc (-η) η ×ˢ (K ×ˢ B2),
      ENNReal.ofReal ((rowRicciCoord (X (φ (κ i))) (-a)
        (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c') q ^ 2) ≤
      cR * (K2 * ENNReal.ofReal (δ (φ (κ i)))) := by
    filter_upwards [hsm, hinj, hellK, hC₀, hden] with i hsmi hinji helli hC₀i hdeni
    set g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (X (φ (κ i))).data.M :=
      (X (φ (κ i))).data.S.base.metric with hg
    have hT : (X (φ (κ i))).time = 0 := htime (φ (κ i))
    -- the energy integrand and the Ricci density
    set hf : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ENNReal.ofReal (normSq0S (g t) x 2
      (metricRicciAt (g t) x)) ∂conjugateKernelMeasure g (X (φ (κ i))).kernel
        (X (φ (κ i))).time (X (φ (κ i))).data.basepoint t with hhf
    set G : ℝ → EuclideanSpace ℝ (Fin φc.dim) → ℝ≥0∞ := fun σ z =>
      ENNReal.ofReal (normSq0S (g (-a + σ)) (Φ i z) 2 (metricRicciAt (g (-a + σ)) (Φ i z)))
      with hG
    -- pointwise
    have hpt : ∀ q ∈ Icc (-η) η ×ˢ (K ×ˢ B2),
        ENNReal.ofReal ((rowRicciCoord (X (φ (κ i))) (-a)
          (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c') q ^ 2) ≤
        cR * G q.1 q.2.1 := by
      rintro ⟨σ, z, v, w⟩ ⟨hσ, hz, hv, hw⟩
      have hup : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) ρ,
          |(g (-a + σ)).inner (Φ i z) (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z u)
            (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z u)| ≤ C₀ := by
        intro u hu
        have h := hC₀i (σ, z, u, u) ⟨hσ, hz, hu, hu⟩
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
        exact h
      have hlo : ∀ u, 0 ≤ (g (-a + σ)).inner (Φ i z)
          (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z u) (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z u) := by
        intro u
        have h : lam * ‖u‖ ^ 2 ≤ (g (-a + σ)).inner (Φ i z)
            (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z u) (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z u) :=
          helli (σ, z) ⟨hσ, hz⟩ u
        exact le_trans (mul_nonneg hlam.le (sq_nonneg _)) h
      have hRic := ricciTensor_sq_le_normSq (g (-a + σ)) (Φ i z)
        (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z v) (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z w)
      obtain ⟨h1l, h1u⟩ := abs_le.1 (hup v hv)
      obtain ⟨h2l, h2u⟩ := abs_le.1 (hup w hw)
      have h3 := hlo v
      have h4 := hlo w
      set p := (g (-a + σ)).inner (Φ i z)
          (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z v) (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z v)
      set p' := (g (-a + σ)).inner (Φ i z)
          (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z w) (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z w)
      set Nr := normSq0S (g (-a + σ)) (Φ i z) 2 (metricRicciAt (g (-a + σ)) (Φ i z))
      have hNr : 0 ≤ Nr := normSq0S_nonneg _ _ 2 _
      have hpp : (p + p') ^ 2 ≤ (2 * C₀) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hval : rowRicciCoord (X (φ (κ i))) (-a)
          (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c' (σ, z, v, w) =
          ricciTensor (g (-a + σ)) (Φ i z) (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z v)
            (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z w) := rfl
      rw [hval]
      have hreal : ricciTensor (g (-a + σ)) (Φ i z) (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z v)
            (mfderiv (𝓡 φc.dim) 𝓘(ℝ, E) (Φ i) z w) ^ 2 ≤
            (Module.finrank ℝ E : ℝ) ^ 2 * C₀ ^ 2 * Nr := by
        refine hRic.trans ?_
        have := mul_le_mul_of_nonneg_left hpp
          (mul_nonneg (sq_nonneg (Module.finrank ℝ E : ℝ)) hNr)
        nlinarith
      calc _ ≤ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2 * C₀ ^ 2 * Nr) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = cR * G σ z := ENNReal.ofReal_mul (by positivity)
    -- the slice estimate at each time
    have hslice : ∀ σ ∈ Icc (-η) η, ∫⁻ z in K, G σ z ≤
        chartAreaConst E lam * ((ENNReal.ofReal c₀)⁻¹ * hf (-a + σ)) := by
      intro σ hσ
      have hsmU : ContMDiffOn (𝓡 φc.dim) 𝓘(ℝ, E) 1 (Φ i) U := fun z hz =>
        ((hsmi z (subset_closure hz)).of_le (by simp)).contMDiffWithinAt
      have hcontK : ContinuousOn (Φ i) K := hsmU.continuousOn.mono hKU
      have harea := setLIntegral_comp_le_chartAreaConst (hdE.symm) hlam (g (-a + σ)) (Φ i)
        hUo hK hKU hsmU (hinji.mono (hKU.trans subset_closure))
        (fun z hz v => helli (σ, z) ⟨hσ, hz⟩ v)
        (fun y => ENNReal.ofReal (normSq0S (g (-a + σ)) y 2 (metricRicciAt (g (-a + σ)) y)))
      have hlt0 : -a + σ < (X (φ (κ i))).time := by
        rw [hT]
        linarith [hσ.2, ha.1]
      have hk : ∀ y ∈ Φ i '' K, c₀ ≤ (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint
          (X (φ (κ i))).time y (-a + σ) := by
        rintro _ ⟨z, hz, rfl⟩
        have hx : φc.toSpaceTime (c'.symm z, ⟨-a, ht.1⟩) ∈ Kst :=
          mem_image_of_mem _ (subset_closure (hKU hz))
        have h := hdeni σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ _ hx
        change c₀ ≤ (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
          (Φ i z) ((X (φ (κ i))).time + -a + σ) at h
        rw [hT, zero_add] at h
        rw [hT]
        exact h
      have hker := setLIntegral_le_inv_mul_withDensity
        (riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ (κ i))).data.M (g (-a + σ)))
        (hK.image_of_continuousOn hcontK) hc₀ hk
        (fun y => ENNReal.ofReal (normSq0S (g (-a + σ)) y 2 (metricRicciAt (g (-a + σ)) y)))
      have hmeas : conjugateKernelMeasure g (X (φ (κ i))).kernel (X (φ (κ i))).time
          (X (φ (κ i))).data.basepoint (-a + σ) =
          (riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ (κ i))).data.M (g (-a + σ))).withDensity
            fun y => ENNReal.ofReal ((X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint
              (X (φ (κ i))).time y (-a + σ)) :=
        conjugateKernelMeasure_of_lt g (X (φ (κ i))).kernel hlt0 _
      have hfσ : hf (-a + σ) = ∫⁻ y, ENNReal.ofReal (normSq0S (g (-a + σ)) y 2
          (metricRicciAt (g (-a + σ)) y)) ∂((riemannianVolumeMeasure 𝓘(ℝ, E)
            (X (φ (κ i))).data.M (g (-a + σ))).withDensity
            fun y => ENNReal.ofReal ((X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint
              (X (φ (κ i))).time y (-a + σ))) := by
        change ∫⁻ x, ENNReal.ofReal (normSq0S (g (-a + σ)) x 2 (metricRicciAt (g (-a + σ)) x))
          ∂conjugateKernelMeasure g (X (φ (κ i))).kernel (X (φ (κ i))).time
            (X (φ (κ i))).data.basepoint (-a + σ) = _
        rw [hmeas]
      rw [hfσ]
      exact harea.trans (mul_le_mul_right hker _)
    -- the energy bound
    have hE := (hrows.static (φ (κ i))).ricci_energy
    simp only [staticRicciEnergy, one_pow, ENNReal.ofReal_one, one_mul] at hE
    have hδ0 := hrows.tolerance_pos (φ (κ i))
    have hδ4 := hrows.tolerance_le (φ (κ i))
    have hinv : 4 ≤ (δ (φ (κ i)))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hδ0]
      linarith
    have hsub : Icc (-a - η) (-a + η) ⊆ Icc (splittingStart (X (φ (κ i))).time (δ (φ (κ i))) 1)
        (splittingEnd (X (φ (κ i))).time (δ (φ (κ i))) 1) := by
      simp only [splittingStart, splittingEnd, one_pow, mul_one, hT]
      exact Icc_subset_Icc (by linarith [ha.2]) (by linarith [ha.1])
    have hEn : ∫⁻ t in Icc (-a - η) (-a + η), hf t ≤ ENNReal.ofReal (δ (φ (κ i))) :=
      (lintegral_mono_set hsub).trans hE
    have hshift : ∫⁻ σ in Icc (-η) η, hf (-a + σ) = ∫⁻ t in Icc (-a - η) (-a + η), hf t := by
      have hpre : (fun σ : ℝ => -a + σ) ⁻¹' Icc (-a - η) (-a + η) = Icc (-η) η := by
        ext σ
        simp only [mem_preimage, mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [← hpre]
      exact (measurePreserving_add_left volume (-a)).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addLeft (-a)) hf _
    -- the integral chain
    calc ∫⁻ q in Icc (-η) η ×ˢ (K ×ˢ B2), ENNReal.ofReal ((rowRicciCoord (X (φ (κ i))) (-a)
          (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c') q ^ 2)
        ≤ ∫⁻ q in Icc (-η) η ×ˢ (K ×ˢ B2), cR * G q.1 q.2.1 :=
          setLIntegral_mono' (measurableSet_Icc.prod (hK.measurableSet.prod
            (Metric.isClosed_closedBall.measurableSet.prod
              Metric.isClosed_closedBall.measurableSet))) hpt
      _ = cR * ∫⁻ q in Icc (-η) η ×ˢ (K ×ˢ B2), G q.1 q.2.1 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ cR * ∫⁻ σ in Icc (-η) η, ∫⁻ y in K ×ˢ B2, G σ y.1 :=
          mul_le_mul_right (setLIntegral_prod_le_iter (α := ℝ)
            (β := EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
              EuclideanSpace ℝ (Fin φc.dim)) (Icc (-η) η) (K ×ˢ B2)
            (fun q => G q.1 q.2.1)) _
      _ ≤ cR * ∫⁻ σ in Icc (-η) η, K2 * hf (-a + σ) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Icc fun σ hσ => ?_) _
          calc ∫⁻ y in K ×ˢ B2, G σ y.1
              ≤ ∫⁻ z in K, ∫⁻ _ in B2, G σ z := setLIntegral_prod_le_iter _ _ _
            _ = (∫⁻ z in K, G σ z) * vB := by
                simp only [setLIntegral_const]
                exact lintegral_mul_const' _ _ hvB
            _ ≤ (chartAreaConst E lam * ((ENNReal.ofReal c₀)⁻¹ * hf (-a + σ))) * vB :=
                mul_le_mul_left (hslice σ hσ) _
            _ = K2 * hf (-a + σ) := by rw [hK2]; ring
      _ = cR * (K2 * ∫⁻ t in Icc (-a - η) (-a + η), hf t) := by
          rw [lintegral_const_mul' _ _ hK2T, hshift]
      _ ≤ cR * (K2 * ENNReal.ofReal (δ (φ (κ i)))) :=
          mul_le_mul_right (mul_le_mul_right hEn _) _
  -- the limit
  have hδ : Tendsto (fun i => δ (φ (κ i))) atTop (𝓝 0) :=
    hrows.tolerance_tendsto.comp (hφ.comp hκ).tendsto_atTop
  have hδ' : Tendsto (fun i => ENNReal.ofReal (δ (φ (κ i)))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hδ
    rwa [ENNReal.ofReal_zero] at h
  have hlim : Tendsto (fun i => cR * (K2 * ENNReal.ofReal (δ (φ (κ i))))) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul hδ' (Or.inr hK2T)
    rw [mul_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := cR) h1 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h2
    exact h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) hbound

end RicciFlow.Bamler.Structure
