/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.PulledBackGramDensity
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.InjectiveAreaInequality
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.DensityComparison
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Transferring chart integrals to conjugate kernel integrals

Generic measure-theoretic steps used to compare Lebesgue integrals in a chart with integrals
against a kernel measure `vol_g.withDensity K`:

* `setLIntegral_le_inv_mul_withDensity`: a kernel floor `K ≥ c > 0` on a compact set `S`
  gives `∫_S f dvol ≤ c⁻¹ ∫ f d(vol.withDensity K)`.
* `setLIntegral_prod_le_iter`: Tonelli's inequality on a product set, for arbitrary
  (not necessarily measurable) integrands.
* `setLIntegral_comp_le_chartAreaConst`: an injective `C¹` map `F` with
  `λ |v|² ≤ g(dF v, dF v)` on a compact `K` satisfies `∫_K f(F z) dz ≤ C(λ) ∫_{F(K)} f dvol_g`
  (injective area inequality and the parametric density lower bound).

These are the same statements as the identically named lemmas of
`RicciFlow.Bamler.Structure.RowSliceGenGlueRicciL2DecayProof`, restated here in a generic
module so that consumers need not import that row file.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Analysis.Manifold.ChartKernelTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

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
    (hlow : ∀ z ∈ K, ∀ v : EuclideanSpace ℝ (Fin m),
      lam * ‖v‖ ^ 2 ≤ g.inner (F z) (mfderiv (𝓡 m) 𝓘(ℝ, E) F z v)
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

end RicciFlow.Analysis.Manifold.ChartKernelTransfer
