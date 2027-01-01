import IndexTheory.Geometry.CollarModeGreen
import IndexTheory.Analysis.APSModeProfile
import IndexTheory.Geometry.CollarNeckVolume
import IndexTheory.Geometry.CollarNeckPush

/-!
# The weak heat equation for a single collar mode

For one cut-off collar mode and a test form in the positive signature complex, the time
derivative of their slab pairing, with the commutator and boundary terms written out, and its
form under the mode-wise APS conditions, where the boundary term vanishes.
-/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section ProfileIntegral

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y)

private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

/-- **Differentiating a profile integral over a slab**: if `a τ s` is differentiable in `τ` with
`∂_τ a` jointly continuous for `τ > 0`, then for `H` continuous on the closed slab,
`d/dτ ∫_{Y × (-R, 0]} a(τ, s) H = ∫ ∂_τ a(τ, s) H`. -/
theorem hasDerivAt_setIntegral_profile {a a' : ℝ → ℝ → ℝ}
    (ha' : ContinuousOn (fun z : ℝ × ℝ => a' z.1 z.2) {z | 0 < z.1})
    (hda : ∀ τ : ℝ, 0 < τ → ∀ s, HasDerivAt (fun τ => a τ s) (a' τ s) τ)
    (hac : ∀ τ : ℝ, 0 < τ → Continuous (a τ)) {R : ℝ} {H : Y × ℝ → ℝ}
    (hH : ContinuousOn H ((univ : Set Y) ×ˢ Icc (-R) 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0, a τ p.2 * H p
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h))
      (∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0, a' t p.2 * H p
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)) t := by
  set μP := riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)
  set A := (univ : Set Y) ×ˢ Icc (-R) 0
  set B := (univ : Set Y) ×ˢ Ioc (-R) 0
  have hBA : B ⊆ A := prod_mono subset_rfl Ioc_subset_Icc_self
  have hAc : IsCompact A := isCompact_univ.prod isCompact_Icc
  have hBm : MeasurableSet B := by
    have : B = Prod.snd ⁻¹' Ioc (-R) 0 := by ext p; simp [B]
    rw [this]
    exact continuous_snd.measurable measurableSet_Ioc
  have : IsFiniteMeasureOnCompacts μP := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hfin : IsFiniteMeasure (μP.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hBA).trans_lt hAc.measure_lt_top⟩
  -- bounds
  obtain ⟨CH, hCH⟩ := hAc.exists_bound_of_continuousOn hH
  have hKc : IsCompact (Icc (t / 2) (2 * t) ×ˢ Icc (-R) 0) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Ca, hCa⟩ := hKc.exists_bound_of_continuousOn (ha'.mono fun z hz => by
    show 0 < z.1
    linarith [hz.1.1])
  have hnhds : Icc (t / 2) (2 * t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μP.restrict B)
    (F := fun τ (p : Y × ℝ) => a τ p.2 * H p) (F' := fun τ (p : Y × ℝ) => a' τ p.2 * H p)
    (bound := fun _ => Ca * CH) hnhds ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact (((hac τ hτ).comp continuous_snd).continuousOn.mul (hH.mono hBA)).aestronglyMeasurable hBm
  · exact ((((hac t ht).comp continuous_snd).continuousOn.mul hH).integrableOn_compact
      hAc).mono_set hBA
  · refine (ContinuousOn.mul ?_ (hH.mono hBA)).aestronglyMeasurable hBm
    exact (ha'.comp ((continuous_const.prodMk continuous_snd).continuousOn)
      fun p _ => (show (0 : ℝ) < t from ht)).congr fun _ _ => rfl
  · filter_upwards [ae_restrict_mem hBm] with p hp τ hτ
    have h1 := hCa (τ, p.2) ⟨hτ, Ioc_subset_Icc_self hp.2⟩
    have h2 := hCH p (hBA hp)
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  · filter_upwards with p τ hτ
    exact (hda τ (by linarith [hτ.1]) p.2).mul_const (H p)

end ProfileIntegral

end Collar

namespace Collar

section ModePairing

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

omit [T2Space Y] in
private theorem pm_pointwise_smul {k l : ℕ}
    (S : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k →ₗ[ℝ]
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) l)
    (hS : ∀ w p, w p = 0 → S w p = 0) {X Z : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {p : Y × ℝ} {c : ℝ} (hXZ : X p = c • Z p) : S X p = c • S Z p := by
  have h0 : (X - c • Z) p = 0 := by
    rw [DifferentialForm.sub_apply, DifferentialForm.smul_apply, hXZ]
    refine ContinuousAlternatingMap.ext fun v => ?_
    change c * Z p v + (-1 : ℝ) * (c * Z p v) = 0
    ring
  have h1 := hS _ p h0
  rw [map_sub, map_smul, DifferentialForm.sub_apply, DifferentialForm.smul_apply] at h1
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h2 := congrArg (fun F => F v) h1
  change S X p v + (-1 : ℝ) * (c * S Z p v) = 0 at h2
  change S X p v = c * S Z p v
  linarith

omit [T2Space Y] in
private theorem pm_ts (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (p : Y × ℝ) :
    timeScale f hf w p = f p.2 • timeScale (fun _ => 1) contDiff_const w p := by
  rw [timeScale_apply, timeScale_apply, one_smul]

omit [T2Space Y] in
private theorem pm_nts (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (p : Y × ℝ) :
    (-timeScale f hf w) p = f p.2 • (-timeScale (fun _ => 1) contDiff_const w) p := by
  rw [DifferentialForm.neg_apply, DifferentialForm.neg_apply, pm_ts, smul_comm]

/-- **Pairing a mode form**: `⟪modeForm f ξ, G⟫_p = f(p.2) ⟪modeForm 1 ξ, G⟫_p`. -/
theorem tupleInnerAt_modeForm (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3)
    (G : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) (p : Y × ℝ) :
    tupleInnerAt (productMetric h) p (modeForm h oY f hf ξ) G =
      f p.2 * tupleInnerAt (productMetric h) p (modeForm h oY (fun _ => 1) contDiff_const ξ) G := by
  set g := productMetric h
  set o := timeFirstOrientation h oY
  have z4 : ∀ (S : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4 →ₗ[ℝ]
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0), (∀ w p, w p = 0 → S w p = 0) →
      (S 0) p = 0 := fun S hS => hS 0 p rfl
  have c0 : (modeForm h oY f hf ξ).1 p = f p.2 • (modeForm h oY (fun _ => 1) contDiff_const ξ).1 p := by
    show (timeScale f hf (lift ξ.1) + -metricHodgeStarFourForm g o 0) p =
      f p.2 • (timeScale (fun _ => 1) contDiff_const (lift ξ.1) + -metricHodgeStarFourForm g o 0) p
    rw [map_zero, neg_zero, add_zero, add_zero, pm_ts]
  have c1 : (modeForm h oY f hf ξ).2.1 p =
      f p.2 • (modeForm h oY (fun _ => 1) contDiff_const ξ).2.1 p := by
    show (timeScale f hf (lift ξ.2.1) + metricHodgeStarThreeForm g o (-timeScale f hf (lift ξ.2.2.2))) p =
      f p.2 • (timeScale (fun _ => 1) contDiff_const (lift ξ.2.1) +
        metricHodgeStarThreeForm g o (-timeScale (fun _ => 1) contDiff_const (lift ξ.2.2.2))) p
    have s1 : metricHodgeStarThreeForm g o (-timeScale f hf (lift ξ.2.2.2)) p =
        f p.2 • metricHodgeStarThreeForm g o (-timeScale (fun _ => 1) contDiff_const (lift ξ.2.2.2)) p :=
      pm_pointwise_smul (metricHodgeStarThreeForm g o).toLinearMap
        (fun _ _ => metricHodgeStarThreeForm_apply_eq_zero _ _) (pm_nts f hf _ p)
    rw [DifferentialForm.add_apply, DifferentialForm.add_apply, smul_add, pm_ts, s1]
  have c2 : (modeForm h oY f hf ξ).2.2.1 p =
      f p.2 • (modeForm h oY (fun _ => 1) contDiff_const ξ).2.2.1 p := by
    show (timeScale f hf (lift ξ.2.2.1) + metricHodgeStarTwoForm g o (timeScale f hf (lift ξ.2.2.1))) p =
      f p.2 • (timeScale (fun _ => 1) contDiff_const (lift ξ.2.2.1) +
        metricHodgeStarTwoForm g o (timeScale (fun _ => 1) contDiff_const (lift ξ.2.2.1))) p
    have s2 : metricHodgeStarTwoForm g o (timeScale f hf (lift ξ.2.2.1)) p =
        f p.2 • metricHodgeStarTwoForm g o (timeScale (fun _ => 1) contDiff_const (lift ξ.2.2.1)) p :=
      pm_pointwise_smul (metricHodgeStarTwoForm g o).toLinearMap
        (fun _ _ => metricHodgeStarTwoForm_apply_eq_zero _ _) (pm_ts f hf _ p)
    rw [DifferentialForm.add_apply, DifferentialForm.add_apply, smul_add, s2, pm_ts f hf _ p]
  have c3 : (modeForm h oY f hf ξ).2.2.2.1 p =
      f p.2 • (modeForm h oY (fun _ => 1) contDiff_const ξ).2.2.2.1 p := by
    show (-timeScale f hf (lift ξ.2.2.2) + -metricHodgeStarOneForm g o (timeScale f hf (lift ξ.2.1))) p =
      f p.2 • (-timeScale (fun _ => 1) contDiff_const (lift ξ.2.2.2) +
        -metricHodgeStarOneForm g o (timeScale (fun _ => 1) contDiff_const (lift ξ.2.1))) p
    have s3 : metricHodgeStarOneForm g o (timeScale f hf (lift ξ.2.1)) p =
        f p.2 • metricHodgeStarOneForm g o (timeScale (fun _ => 1) contDiff_const (lift ξ.2.1)) p :=
      pm_pointwise_smul (metricHodgeStarOneForm g o).toLinearMap
        (fun _ _ => metricHodgeStarOneForm_apply_eq_zero _ _) (pm_ts f hf _ p)
    simp only [DifferentialForm.add_apply, DifferentialForm.neg_apply]
    rw [s3, pm_ts f hf _ p]
    module
  have c4 : (modeForm h oY f hf ξ).2.2.2.2 p =
      f p.2 • (modeForm h oY (fun _ => 1) contDiff_const ξ).2.2.2.2 p := by
    show ((0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) +
        -metricHodgeStarZeroForm4 g o (timeScale f hf (lift ξ.1))) p =
      f p.2 • ((0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) +
        -metricHodgeStarZeroForm4 g o (timeScale (fun _ => 1) contDiff_const (lift ξ.1))) p
    rw [zero_add, zero_add, DifferentialForm.neg_apply, DifferentialForm.neg_apply,
      pm_pointwise_smul (metricHodgeStarZeroForm4 g o)
        (fun _ _ => metricHodgeStarZeroForm4_apply_eq_zero _ _) (pm_ts f hf _ p), smul_comm]
  unfold tupleInnerAt
  rw [c0, c1, c2, c3, c4, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_smul_left,
    metricExteriorInnerAt_smul_left, metricExteriorInnerAt_smul_left,
    metricExteriorInnerAt_smul_left]
  ring

end ModePairing

end Collar

namespace Collar

section ModeHeat

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

omit [CompactSpace Y] in
theorem continuous_tupleInnerAt
    (α β : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) :
    Continuous fun p => tupleInnerAt (productMetric h) p α β := by
  unfold tupleInnerAt
  exact ((((contMDiff_metricExteriorInnerAt _ _ _).continuous.add
    (contMDiff_metricExteriorInnerAt _ _ _).continuous).add
    (contMDiff_metricExteriorInnerAt _ _ _).continuous).add
    (contMDiff_metricExteriorInnerAt _ _ _).continuous).add
    (contMDiff_metricExteriorInnerAt _ _ _).continuous

theorem contDiff_modeCommutator {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v t : ℝ) :
    ContDiff ℝ ∞ (modeCommutator ψ lam v t) := by
  unfold modeCommutator
  have hk := contDiff_apsHeatKernel lam t v
  exact ((((hψ.iterate_deriv 2 : ContDiff ℝ ∞ (deriv (deriv ψ))).comp contDiff_neg).mul
    (hk.comp contDiff_neg)).add ((contDiff_const.mul
      ((hψ.iterate_deriv 1 : ContDiff ℝ ∞ (deriv ψ)).comp contDiff_neg)).mul
      ((hk.iterate_deriv 1 : ContDiff ℝ ∞ (deriv fun u => apsHeatKernel lam t u v)).comp
        contDiff_neg)))

/-- **The collar heat equation for one cut-off mode, weakly** (product coordinates, slab
`Y × (-R, 0]`). For `φ_τ = modeForm (ψ(-s) k_λ(τ, -s, v)) ξ` with `Bξ = λξ` and `ψ = 0` on
`(R/2, ∞)`, and any `G ∈ Ω⁺`:
`d/dτ ∫ ⟪φ_τ, G⟫ = -∫ ⟪φ_t, D²G⟫ - ∫ ⟪modeForm R_t ξ, G⟫ - (boundary term)`,
the boundary term being `2 F(0) ⟨ξ, ν(DG)|₀⟩ - 2 (F'(0) - λ F(0)) ⟨x(G)|₀, ξ⟩`. -/
theorem hasDerivAt_modePairing
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h oY ξ lam)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : ℝ) {R : ℝ} (hR : 0 < R)
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    {G : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hG : G ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
        tupleInnerAt (productMetric h) p
          (modeForm h oY (modeProfile ψ lam v τ) (contDiff_modeProfile hψ lam v τ) ξ) G
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h))
      (-(∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
          tupleInnerAt (productMetric h) p
            (modeForm h oY (modeProfile ψ lam v t) (contDiff_modeProfile hψ lam v t) ξ)
            ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
              ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G))
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)) -
        (∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
          tupleInnerAt (productMetric h) p
            (modeForm h oY (modeCommutator ψ lam v t) (contDiff_modeCommutator hψ lam v t) ξ) G
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)) -
        (2 * modeProfile ψ lam v t 0 * pair4 h ξ (normals4 0
            ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G)) -
          2 * (deriv (modeProfile ψ lam v t) 0 - lam * modeProfile ψ lam v t 0) *
            pair4 h (slices4 0 G) ξ)) t := by
  set C := signatureComplex4 (productMetric h) (timeFirstOrientation h oY)
  set μP := riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)
  set B := (univ : Set Y) ×ˢ Ioc (-R) 0
  set H : Y × ℝ → ℝ := fun p => tupleInnerAt (productMetric h) p
    (modeForm h oY (fun _ => 1) contDiff_const ξ) G with hH
  have hHc : Continuous H := continuous_tupleInnerAt h _ _
  -- the pairing is a profile integral
  have hI : ∀ τ, (∫ p in B, tupleInnerAt (productMetric h) p
      (modeForm h oY (modeProfile ψ lam v τ) (contDiff_modeProfile hψ lam v τ) ξ) G ∂μP) =
      ∫ p in B, modeProfile ψ lam v τ p.2 * H p ∂μP := fun τ => by
    congr 1
    funext p
    exact tupleInnerAt_modeForm h oY _ _ ξ G p
  simp only [hI]
  have hd := hasDerivAt_setIntegral_profile h (a := modeProfile ψ lam v)
    (a' := modeProfileTimeDeriv ψ lam v) (continuousOn_modeProfileTimeDeriv hψ.continuous lam v)
    (fun τ hτ s => hasDerivAt_modeProfileTimeDeriv ψ lam v hτ s)
    (fun τ _ => (contDiff_modeProfile hψ lam v τ).continuous) (R := R) hHc.continuousOn ht
  refine hd.congr_deriv ?_
  -- rewrite the derivative
  set F := modeProfile ψ lam v t with hFdef
  have hFc := contDiff_modeProfile hψ lam v t
  set Rt := modeCommutator ψ lam v t
  have hRc := contDiff_modeCommutator hψ lam v t
  set G2 : ℝ → ℝ := fun s => -deriv (deriv F) s + lam ^ 2 * F s
  have hG2c : ContDiff ℝ ∞ G2 := ((hFc.iterate_deriv 2 : ContDiff ℝ ∞ (deriv (deriv F))).neg).add
    (contDiff_const.mul hFc)
  have hAc : IsCompact ((univ : Set Y) ×ˢ Icc (-R) 0) := isCompact_univ.prod isCompact_Icc
  have hBA : B ⊆ (univ : Set Y) ×ˢ Icc (-R) 0 := prod_mono subset_rfl Ioc_subset_Icc_self
  have : IsFiniteMeasureOnCompacts μP := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hint : ∀ f : Y × ℝ → ℝ, Continuous f → IntegrableOn f B μP := fun f hf =>
    (hf.continuousOn.integrableOn_compact hAc).mono_set hBA
  have hpt : ∀ p : Y × ℝ, modeProfileTimeDeriv ψ lam v t p.2 * H p =
      -(G2 p.2 * H p) - Rt p.2 * H p := fun p => by
    rw [modeProfileTimeDeriv_eq hψ lam v ht p.2]
    simp only [G2, Rt, F]
    ring
  simp only [hpt]
  have e1 := integral_sub (μ := μP.restrict B) (f := fun p : Y × ℝ => -(G2 p.2 * H p))
    (g := fun p : Y × ℝ => Rt p.2 * H p)
    ((hint _ ((hG2c.continuous.comp continuous_snd).mul hHc)).neg)
    (hint _ ((hRc.continuous.comp continuous_snd).mul hHc))
  have e2 := integral_neg (μ := μP.restrict B) (fun p : Y × ℝ => G2 p.2 * H p)
  rw [e1, e2]
  -- the commutator term
  have hR' : (∫ p in B, Rt p.2 * H p ∂μP) = ∫ p in B, tupleInnerAt (productMetric h) p
      (modeForm h oY Rt hRc ξ) G ∂μP := by
    congr 1
    funext p
    exact (tupleInnerAt_modeForm h oY _ _ ξ G p).symm
  -- the main term via D² and Green
  have hD2 : (∫ p in B, G2 p.2 * H p ∂μP) = ∫ p in B, tupleInnerAt (productMetric h) p
      (C.dirac (C.dirac (modeForm h oY F hFc ξ))) G ∂μP := by
    congr 1
    funext p
    rw [dirac_dirac_modeForm h oY hξ F hFc]
    exact (tupleInnerAt_modeForm h oY _ _ ξ G p).symm
  have hf0 : ∀ s, s < -R / 2 → F s = 0 := fun s hs => by
    simp only [hFdef, modeProfile]
    rw [hψ0 (-s) (by linarith), zero_mul]
  have hgreen := setIntegral_mode_green h oY hξ F hFc hR hf0 hG
  rw [integral_sub (μ := μP.restrict B) (hint _ (continuous_tupleInnerAt h _ _))
    (hint _ (continuous_tupleInnerAt h _ _))] at hgreen
  rw [hR', hD2]
  linarith

end ModeHeat

end Collar

namespace SpectralEta

/-- Boundary values of a cut-off mode profile with `ψ ≡ 1` near `0`:
`F(0) = k(t, 0, v)`, `F'(0) = -∂_u k(t, 0, v)`. -/
theorem modeProfile_boundary {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    (lam v t : ℝ) :
    modeProfile ψ lam v t 0 = apsHeatKernel lam t 0 v ∧
      deriv (modeProfile ψ lam v t) 0 = -deriv (fun u => apsHeatKernel lam t u v) 0 := by
  have h0 : ψ 0 = 1 := hψ1.self_of_nhds
  have hd0 : deriv ψ 0 = 0 := by
    have hEq : ψ =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := hψ1
    rw [hEq.deriv_eq, deriv_const]
  refine ⟨by simp [modeProfile, h0], ?_⟩
  set k : ℝ → ℝ := fun u => apsHeatKernel lam t u v
  have hkc : ContDiff ℝ ∞ k := contDiff_apsHeatKernel lam t v
  have a := ((hψ.differentiable (by simp)).differentiableAt (x := -0)).hasDerivAt.comp (0 : ℝ)
    (hasDerivAt_neg 0)
  have b := ((hkc.differentiable (by simp)).differentiableAt (x := -0)).hasDerivAt.comp (0 : ℝ)
    (hasDerivAt_neg 0)
  have := a.mul b
  have hfun : modeProfile ψ lam v t = (ψ ∘ Neg.neg) * (k ∘ Neg.neg) := by
    funext x
    rfl
  rw [hfun, this.deriv]
  simp only [Function.comp_apply, neg_zero, hd0, h0]
  ring

/-- **The mode boundary term vanishes under the mode-wise APS conditions.** With `ψ ≡ 1` near `0`
(so the profile carries the APS boundary condition of `k_λ`), the boundary term
`2 F(0) a - 2 (F'(0) - λ F(0)) b` vanishes as soon as `b = 0` when `λ ≥ 0` (Dirichlet) and
`a = 0` when `λ < 0` (Robin). -/
theorem modeProfile_boundary_term_eq_zero {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1) (lam v : ℝ) {t : ℝ} (ht : 0 < t) {a b : ℝ}
    (hb : 0 ≤ lam → b = 0) (ha : lam < 0 → a = 0) :
    2 * modeProfile ψ lam v t 0 * a -
      2 * (deriv (modeProfile ψ lam v t) 0 - lam * modeProfile ψ lam v t 0) * b = 0 := by
  obtain ⟨hF0, hF1⟩ := modeProfile_boundary hψ hψ1 lam v t
  rw [hF0, hF1]
  obtain ⟨hD, hR⟩ := apsHeatKernel_boundary lam ht v
  rcases le_or_gt 0 lam with hl | hl
  · rw [hb hl, hD hl]
    ring
  · rw [ha hl, (hR hl).deriv]
    ring

end SpectralEta

namespace Collar

section ModeHeatAPS

open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

/-- **Weak heat equation of one APS mode, boundary term cancelled.** If the cut-off `ψ` is `≡ 1`
near the boundary `u = 0`, the profile `F_t = ψ(-·) k_λ(t, -·, v)` satisfies the APS condition of
`k_λ` at `s = 0`. If the test form `G ∈ Ω⁺` satisfies the mode-wise APS conditions (its slice part
at `s = 0` is orthogonal to `ξ` when `λ ≥ 0`, the normal part of `D G` at `s = 0` is orthogonal to
`ξ` when `λ < 0`), then the boundary term of `hasDerivAt_modePairing` vanishes:
`d/dt ∫ ⟨F_t ξ, G⟩ = -∫ ⟨F_t ξ, D² G⟩ - ∫ ⟨[∂², ψ] ξ, G⟩`. -/
theorem hasDerivAt_modePairing_aps
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h oY ξ lam)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : ℝ) {R : ℝ} (hR : 0 < R)
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
    {G : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hG : G ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    (hslice : 0 ≤ lam → pair4 h (slices4 0 G) ξ = 0)
    (hnormal : lam < 0 → pair4 h ξ (normals4 0
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G)) = 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
        tupleInnerAt (productMetric h) p
          (modeForm h oY (modeProfile ψ lam v τ) (contDiff_modeProfile hψ lam v τ) ξ) G
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h))
      (-(∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
          tupleInnerAt (productMetric h) p
            (modeForm h oY (modeProfile ψ lam v t) (contDiff_modeProfile hψ lam v t) ξ)
            ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
              ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G))
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h)) -
        (∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
          tupleInnerAt (productMetric h) p
            (modeForm h oY (modeCommutator ψ lam v t) (contDiff_modeCommutator hψ lam v t) ξ) G
          ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h))) t := by
  have hd := hasDerivAt_modePairing h oY hξ hψ v hR hψ0 hG ht
  rwa [modeProfile_boundary_term_eq_zero hψ hψ1 lam v ht hslice hnormal, sub_zero] at hd

end ModeHeatAPS

end Collar

end IndexTheory
