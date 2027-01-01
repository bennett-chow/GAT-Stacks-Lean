import IndexTheory.Geometry.CylindricalEndModes
import IndexTheory.Geometry.CollarNormSplit
import IndexTheory.Hodge.CylindricalEndGrowth
import IndexTheory.Hodge.CylindricalEndL2OneForms
import IndexTheory.Topology.LimitingValueCount

/-!
# Extended `L²` solutions on a cylindrical end and the APS index (T1, collar/mode side)

For `ψ ∈ Ω⁻` with `Dψ = 0` on a manifold `U` with a cylindrical end:

* `CylindricalEnd.totalNormSq_end_minus`, `lintegral_end_totalNormSq`, `lintegral_farEnd`: the end
  integral of `Σ|ψ_k|²` is `2 ∫ E(u) du`, `E(u)` the slice energy of the even and odd slices.
* `CylindricalEnd.integrable_iff_modes`: `ψ` is `L²` iff all boundary mode coefficients with `λ ≤ 0`
  vanish.
* `CylindricalEnd.extKernelMinus` (no growing modes; `mem_ext_iff_bounded`: equivalently bounded
  slices), `limitValue` (limits of the slices, `tendsto_limitValue`, in `ker B`),
  `mem_l2DiracKernelMinus_iff` (zero limit ⟺ `L²`), `finrank_extKernelMinus`
  (`dim ext⁻ = dim ker_{L²}D⁻ + h_∞`).
* `CylindricalEnd.apsIndexEnd` (`dim ker_{L²}D⁺ − dim ext⁻`, APS I (3.25)) and **T1**:
  `CylindricalEnd.apsIndexEnd_eq`: on `int K`, `apsIndexEnd = boundarySignature − h(B_ev)`, given
  Weyl's lemma (`WeakHarmonicTwoFormsSmooth`), the named hypothesis `LimitingValuesTopology` and
  `Y ≃ₜ ∂K`.
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section EndL2Modes

open Collar SpectralEta
open scoped ENNReal

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

local notation "μU" => riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g
local notation "μY" => riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h

/-- The total pointwise norm `Σ_k |ψ_k|²` of a tuple of forms on `U`. -/
def totalNormSq (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
    (ψ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) (x : U) : ℝ :=
  metricExteriorInnerAt g x (ψ.1 x) (ψ.1 x) + metricExteriorInnerAt g x (ψ.2.1 x) (ψ.2.1 x) +
    metricExteriorInnerAt g x (ψ.2.2.1 x) (ψ.2.2.1 x) +
    metricExteriorInnerAt g x (ψ.2.2.2.1 x) (ψ.2.2.2.1 x) +
    metricExteriorInnerAt g x (ψ.2.2.2.2 x) (ψ.2.2.2.2 x)

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
theorem continuous_totalNormSq
    (ψ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) :
    Continuous (totalNormSq g ψ) := by
  unfold totalNormSq
  exact (((((contMDiff_metricExteriorInnerAt g _ _).continuous.add
    (contMDiff_metricExteriorInnerAt g _ _).continuous).add
    (contMDiff_metricExteriorInnerAt g _ _).continuous).add
    (contMDiff_metricExteriorInnerAt g _ _).continuous).add
    (contMDiff_metricExteriorInnerAt g _ _).continuous)

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
theorem totalNormSq_nonneg
    (ψ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) (x : U) :
    0 ≤ totalNormSq g ψ x := by
  unfold totalNormSq
  have := metricExteriorInnerAt_self_nonneg g x (ψ.1 x)
  have := metricExteriorInnerAt_self_nonneg g x (ψ.2.1 x)
  have := metricExteriorInnerAt_self_nonneg g x (ψ.2.2.1 x)
  have := metricExteriorInnerAt_self_nonneg g x (ψ.2.2.2.1 x)
  have := metricExteriorInnerAt_self_nonneg g x (ψ.2.2.2.2 x)
  linarith

namespace CylindricalEnd

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
private theorem el_slice_eq (C : CylindricalEnd U Y g o h oY) {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k} {s : ℝ}
    (hw : ∀ y : Y, C.PullAt w α (y, s)) :
    slice s w = slice s (DifferentialForm.pullback C.toFun C.contMDiff α) := by
  ext y u
  rw [slice_apply_apply, slice_apply_apply, (C.pullAt_pullback α (y, s)), ← hw y]

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
private theorem el_norm_eq (C : CylindricalEnd U Y g o h oY) {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k} {p : Y × ℝ} (hp : 0 ≤ p.2)
    (hw : C.PullAt w α p) :
    metricExteriorInnerAt (productMetric h) p (w p) (w p) =
      metricExteriorInnerAt g (C.toFun p) (α (C.toFun p)) (α (C.toFun p)) := by
  rw [hw.trans (C.pullAt_pullback α p).symm]
  exact metricExteriorInnerAt_pullback (n := 4) (by norm_num) (productMetric h) g
    (timeFirstOrientation h oY) C.toFun C.contMDiff p (C.deriv p) (C.deriv_apply p)
    (C.isometry p hp) α α

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
/-- **Pointwise norm on the end** for `ψ ∈ Ω⁻`: `Σ_k |ψ_k|²(e(y,u)) = 2 Σ_{k ≤ 3} |(e^*ψ_k)|_u (y)|²`. -/
theorem totalNormSq_end_minus (C : CylindricalEnd U Y g o h oY)
    {ψ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
    (hψ : ψ ∈ (signatureComplex4 g o).minus) (y : Y) {u : ℝ} (hu : 0 ≤ u) :
    totalNormSq g ψ (C.toFun (y, u)) = 2 *
      (metricExteriorInnerAt h y (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y) +
        metricExteriorInnerAt h y (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y) +
        metricExteriorInnerAt h y
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y) +
        metricExteriorInnerAt h y
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)) := by
  obtain ⟨ψ', hmem, hpull, -⟩ := C.exists_minus_model hψ
  have hq := hpull (y, u) hu
  have key := sum_normSq_minus h oY hmem y u
  rw [el_norm_eq C hu hq.1, el_norm_eq C hu hq.2.1, el_norm_eq C hu hq.2.2.1,
    el_norm_eq C hu hq.2.2.2.1, el_norm_eq C hu hq.2.2.2.2,
    el_slice_eq C (fun y => (hpull (y, u) hu).1), el_slice_eq C (fun y => (hpull (y, u) hu).2.1),
    el_slice_eq C (fun y => (hpull (y, u) hu).2.2.1),
    el_slice_eq C (fun y => (hpull (y, u) hu).2.2.2.1)] at key
  exact key

/-- The slice energy `‖(a₀,a₂)(u)‖² + ‖S⁻¹(a₁,-a₃)(u)‖²` of a form along the end. -/
def sliceEnergy (C : CylindricalEnd U Y g o h oY)
    (ψ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) (u : ℝ) : ℝ :=
  ‖evenFormToL2 h (C.evenSlices ψ u)‖ ^ 2 + ‖evenFormToL2 h (C.oddSlices ψ u)‖ ^ 2

private theorem el_star_iso3 (β : DifferentialForm (𝓡 3) Y 3) :
    metricFormL2Inner h (metricHodgeStar3Three h oY β) (metricHodgeStar3Three h oY β) =
      metricFormL2Inner h β β := by
  simp only [metricFormL2Inner, metricExteriorInnerAt_metricHodgeStar3Three]

private theorem el_neg (k : ℕ) (β : DifferentialForm (𝓡 3) Y k) :
    metricFormL2Inner h (-β) (-β) = metricFormL2Inner h β β := by
  rw [show -β = (-1 : ℝ) • β from (neg_one_smul ℝ β).symm, metricFormL2Inner_smul_left,
    metricFormL2Inner_smul_right]
  ring

omit [T2Space U] [SigmaCompactSpace U] in
/-- The slice energy is the sum of the `L²(Y)` norms of the four tangential slices. -/
theorem sliceEnergy_eq (C : CylindricalEnd U Y g o h oY)
    (ψ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) (u : ℝ) :
    C.sliceEnergy ψ u =
      metricFormL2Inner h (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1))
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1)) +
        metricFormL2Inner h (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1))
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1)) +
        metricFormL2Inner h (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1))
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1)) +
        metricFormL2Inner h (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1))
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1)) := by
  unfold sliceEnergy evenSlices oddSlices
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_evenFormToL2,
    inner_evenFormToL2, evenOddStar_symm_apply]
  simp only
  rw [el_star_iso3, el_neg, metricFormL2Inner_metricHodgeStar3One]
  ring

/-- **Tonelli on the end, `u`-outer form**. -/
theorem lintegral_image_end' (C : CylindricalEnd U Y g o h oY) (G : U → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ x in C.toFun '' {p | 0 < p.2}, G x ∂μU =
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ y, G (C.toFun (y, u)) ∂μY := by
  rw [C.lintegral_image_end G hG]
  have : IsFiniteMeasureOnCompacts μY := riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  refine lintegral_lintegral_swap ?_
  have hGC : Measurable fun p : Y × ℝ => G (C.toFun p) := hG.comp C.contMDiff.continuous.measurable
  have hPB : (Prod.instMeasurableSpace : MeasurableSpace (Y × ℝ)) = borel (Y × ℝ) :=
    Prod.borelSpace.measurable_eq
  have hFp : @Measurable (Y × ℝ) ℝ≥0∞ Prod.instMeasurableSpace _
      (fun p : Y × ℝ => G (C.toFun p)) := by
    convert hGC using 1
  exact hFp.aemeasurable

/-- **The end integral of `Σ|ψ_k|²` in terms of the slice energy** (`ψ ∈ Ω⁻`). -/
theorem lintegral_end_totalNormSq (C : CylindricalEnd U Y g o h oY)
    {ψ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
    (hψ : ψ ∈ (signatureComplex4 g o).minus) :
    ∫⁻ x in C.toFun '' {p | 0 < p.2}, ENNReal.ofReal (totalNormSq g ψ x) ∂μU =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * C.sliceEnergy ψ u) := by
  have hm : Measurable fun x => ENNReal.ofReal (totalNormSq g ψ x) :=
    ENNReal.measurable_ofReal.comp (continuous_totalNormSq ψ).measurable
  rw [C.lintegral_image_end' _ hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
  simp_rw [C.totalNormSq_end_minus hψ _ hu0]
  rw [C.sliceEnergy_eq ψ u]
  unfold metricFormL2Inner
  have i1 := integrable_metricExteriorInnerAt h
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1))
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1))
  have i2 := integrable_metricExteriorInnerAt h
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1))
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1))
  have i3 := integrable_metricExteriorInnerAt h
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1))
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1))
  have i4 := integrable_metricExteriorInnerAt h
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1))
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1))
  have hI := (((i1.add i2).add i3).add i4).const_mul 2
  have e : ∫ y, 2 * (metricExteriorInnerAt h y
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y) +
      metricExteriorInnerAt h y (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y) +
      metricExteriorInnerAt h y (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y) +
      metricExteriorInnerAt h y
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)) ∂μY =
      2 * ((∫ y, metricExteriorInnerAt h y
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y) ∂μY) +
      (∫ y, metricExteriorInnerAt h y (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y) ∂μY) +
      (∫ y, metricExteriorInnerAt h y
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y) ∂μY) +
      (∫ y, metricExteriorInnerAt h y
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y) ∂μY)) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_add, integral_add, integral_add]
    · exact i1
    · exact i2
    · exact i1.add i2
    · exact i3
    · exact (i1.add i2).add i3
    · exact i4
  rw [← e]
  refine (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun y => ?_)).symm
  have := metricExteriorInnerAt_self_nonneg h y
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y)
  have := metricExteriorInnerAt_self_nonneg h y
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y)
  have := metricExteriorInnerAt_self_nonneg h y
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y)
  have := metricExteriorInnerAt_self_nonneg h y
    (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)
  show (0 : ℝ) ≤ 2 * (_ + _ + _ + _)
  positivity

end CylindricalEnd

end EndL2Modes

end IndexTheory

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section EndL2Criteria

open Collar SpectralEta
open scoped ENNReal

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- The `L²(Y)` norm of the slices of a form on `Y × ℝ` is continuous in the slice parameter. -/
theorem continuous_metricFormL2Inner_slice (h : SmoothRiemannianMetric (𝓡 3) Y) {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    Continuous fun u => metricFormL2Inner h (slice u w) (slice u w) := by
  have hd : ∃ w' : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k, ∀ s, ∀ y : Y, HasDerivAt
      (fun r => (slice r w y : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ))
      (slice s w' y : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) s := by
    cases k with
    | zero =>
      refine ⟨normal (DifferentialForm.exteriorDerivative w), fun s y =>
        hasDerivAt_slice_of_apply _ _ y s fun u => ?_⟩
      have hu : u = ![] := funext fun i => Fin.elim0 i
      rw [hu]
      exact hasDerivAt_slice_zero w y s
    | succ n =>
      refine ⟨normal (DifferentialForm.exteriorDerivative w) +
        DifferentialForm.exteriorDerivative (normal w), fun s y =>
          hasDerivAt_slice_of_apply _ _ y s fun u => ?_⟩
      rw [slice_add, slice_exteriorDerivative]
      exact hasDerivAt_slice_apply w y s u
  obtain ⟨w', hd⟩ := hd
  have hA : Continuous fun r => Analysis.smoothFormToAlternatingL2 h k (slice r w) := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    exact (Analysis.hasDerivAt_smoothFormToAlternatingL2_of_contMDiffOn h (fun r => slice r w)
      (fun r => slice r w') isOpen_univ (contMDiff_sliceFamily w').contMDiffOn
      (fun s _ y => hd s y) (Set.mem_univ s)).continuousAt
  have e : (fun u => metricFormL2Inner h (slice u w) (slice u w)) = fun u =>
      (k.factorial : ℝ)⁻¹ * inner ℝ (Analysis.smoothFormToAlternatingL2 h k (slice u w))
        (Analysis.smoothFormToAlternatingL2 h k (slice u w)) := by
    funext u
    rw [Analysis.smoothFormToAlternatingL2_inner]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [e]
  exact continuous_const.mul (hA.inner hA)

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

local notation "μU" => riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g
local notation "Tup" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4

namespace CylindricalEnd

omit [T2Space U] [SigmaCompactSpace U] in
theorem continuous_sliceEnergy (C : CylindricalEnd U Y g o h oY) (ψ : Tup) :
    Continuous (C.sliceEnergy ψ) := by
  have e : C.sliceEnergy ψ = fun u => _ := funext fun u => C.sliceEnergy_eq ψ u
  rw [e]
  exact (((continuous_metricFormL2Inner_slice h _).add (continuous_metricFormL2Inner_slice h _)).add
    (continuous_metricFormL2Inner_slice h _)).add (continuous_metricFormL2Inner_slice h _)

/-- **Integrability is decided on the far end**: `Σ|ψ_k|²` is integrable iff its integral over
`e(Y × (1, ∞))` is finite. -/
theorem integrable_iff_farEnd (C : CylindricalEnd U Y g o h oY) (ψ : Tup) :
    Integrable (totalNormSq g ψ) μU ↔
      ∫⁻ x in C.toFun '' {p | 1 < p.2}, ENNReal.ofReal (totalNormSq g ψ x) ∂μU < ⊤ := by
  have hc := continuous_totalNormSq (g := g) ψ
  have hnn : 0 ≤ᵐ[μU] totalNormSq g ψ := Filter.Eventually.of_forall (totalNormSq_nonneg ψ)
  have : IsFiniteMeasureOnCompacts μU := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  set S := C.toFun '' {p : Y × ℝ | 1 < p.2} with hS
  have hSm : MeasurableSet S :=
    (C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).measurableSet
  have hK : ∫⁻ x in Sᶜ, ENNReal.ofReal (totalNormSq g ψ x) ∂μU < ⊤ := by
    have hi := hc.continuousOn.integrableOn_compact (μ := μU) (C.isCompact_compl_image_Ioi 1)
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x =>
      totalNormSq_nonneg ψ x)).mp hi.2
  constructor
  · intro hi
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ((hasFiniteIntegral_iff_ofReal hnn).mp hi.2)
  · intro hfin
    refine ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
    rw [← lintegral_add_compl _ hSm]
    exact ENNReal.add_lt_top.mpr ⟨hfin, hK⟩

/-- `∫` over `e(Y × (1, ∞))` of `Σ|ψ_k|²` for `ψ ∈ Ω⁻` is `∫_0^∞ 2 E(u + 1) du`. -/
theorem lintegral_farEnd (C : CylindricalEnd U Y g o h oY) {ψ : Tup}
    (hψ : ψ ∈ (signatureComplex4 g o).minus) :
    ∫⁻ x in C.toFun '' {p | 1 < p.2}, ENNReal.ofReal (totalNormSq g ψ x) ∂μU =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * C.sliceEnergy ψ (u + 1)) := by
  set G : U → ℝ≥0∞ := fun x => ENNReal.ofReal (totalNormSq g ψ x) with hG
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp (continuous_totalNormSq ψ).measurable
  set S := C.toFun '' {p : Y × ℝ | 1 < p.2} with hS
  set T := C.toFun '' {p : Y × ℝ | 0 < p.2} with hT
  have hSm : MeasurableSet S :=
    (C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).measurableSet
  have hTm : MeasurableSet T :=
    (C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).measurableSet
  have hST : S ⊆ T := Set.image_mono fun p hp => show 0 < p.2 from lt_trans one_pos hp
  have h1 : ∫⁻ x in S, G x ∂μU = ∫⁻ x in T, S.indicator G x ∂μU := by
    rw [← lintegral_indicator hSm, ← lintegral_indicator hTm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem (hST hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      by_cases hxT : x ∈ T
      · rw [Set.indicator_of_mem hxT, Set.indicator_of_notMem hx]
      · rw [Set.indicator_of_notMem hxT]
  rw [h1, C.lintegral_image_end' _ (hGm.indicator hSm)]
  have h2 : ∀ u : ℝ, ∫⁻ y, S.indicator G (C.toFun (y, u))
      ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) =
      (Set.Ioi (1 : ℝ)).indicator (fun u => ∫⁻ y, G (C.toFun (y, u))
        ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h)) u := by
    intro u
    by_cases hu : u ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem hu]
      exact lintegral_congr fun y => Set.indicator_of_mem (show C.toFun (y, u) ∈ S from ⟨(y, u), hu, rfl⟩) _
    · rw [Set.indicator_of_notMem hu]
      refine (lintegral_congr fun y => Set.indicator_of_notMem ?_ _).trans lintegral_zero
      rintro ⟨p, hp, hpe⟩
      have := C.isOpenEmbedding.injective hpe
      subst this
      exact hu hp
  simp_rw [h2]
  have h3 : ∀ u : ℝ, 1 < u → ∫⁻ y, G (C.toFun (y, u))
      ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) = ENNReal.ofReal (2 * C.sliceEnergy ψ u) := by
    intro u hu
    have hu0 : (0 : ℝ) ≤ u := by linarith
    simp only [hG]
    simp_rw [C.totalNormSq_end_minus hψ _ hu0]
    rw [C.sliceEnergy_eq ψ u]
    have i1 := integrable_metricExteriorInnerAt h
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1))
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1))
    have i2 := integrable_metricExteriorInnerAt h
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1))
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1))
    have i3 := integrable_metricExteriorInnerAt h
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1))
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1))
    have i4 := integrable_metricExteriorInnerAt h
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1))
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1))
    have hI := (((i1.add i2).add i3).add i4).const_mul 2
    unfold metricFormL2Inner
    have e : ∫ y, 2 * (metricExteriorInnerAt h y
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y) +
        metricExteriorInnerAt h y (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y) +
        metricExteriorInnerAt h y (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y) +
        metricExteriorInnerAt h y
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y))
          ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) =
        2 * ((∫ y, metricExteriorInnerAt h y
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y)
            ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h)) +
        (∫ y, metricExteriorInnerAt h y
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y)
            ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h)) +
        (∫ y, metricExteriorInnerAt h y
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y)
            ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h)) +
        (∫ y, metricExteriorInnerAt h y
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)
          (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)
            ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h))) := by
      rw [integral_const_mul]
      congr 1
      rw [integral_add, integral_add, integral_add]
      · exact i1
      · exact i2
      · exact i1.add i2
      · exact i3
      · exact (i1.add i2).add i3
      · exact i4
    rw [← e]
    refine (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun y => ?_)).symm
    have := metricExteriorInnerAt_self_nonneg h y
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1) y)
    have := metricExteriorInnerAt_self_nonneg h y
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.1) y)
    have := metricExteriorInnerAt_self_nonneg h y
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1) y)
    have := metricExteriorInnerAt_self_nonneg h y
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.2.1) y)
    show (0 : ℝ) ≤ 2 * (_ + _ + _ + _)
    positivity
  -- translate by one
  set F : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (2 * C.sliceEnergy ψ u) with hF
  have h4 : ∫⁻ u in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator (fun u => ∫⁻ y, G (C.toFun (y, u))
      ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h)) u = ∫⁻ u, (Set.Ioi (1 : ℝ)).indicator F u := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Set.Ioi (1 : ℝ)
    · have hu0 : u ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (lt_trans one_pos hu)
      rw [Set.indicator_of_mem hu0, Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      exact h3 u hu
    · rw [Set.indicator_of_notMem hu]
      by_cases hu0 : u ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hu0, Set.indicator_of_notMem hu]
      · rw [Set.indicator_of_notMem hu0]
  rw [h4, ← lintegral_add_right_eq_self (μ := MeasureTheory.volume) _ (1 : ℝ),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Set.Ioi (0 : ℝ)
  · have hu1 : u + 1 ∈ Set.Ioi (1 : ℝ) := by
      have := Set.mem_Ioi.mp hu
      exact Set.mem_Ioi.mpr (by linarith)
    rw [Set.indicator_of_mem hu1, Set.indicator_of_mem hu]
  · have hu1 : u + 1 ∉ Set.Ioi (1 : ℝ) := by
      intro h1
      exact hu (Set.mem_Ioi.mpr (by have := Set.mem_Ioi.mp h1; linarith))
    rw [Set.indicator_of_notMem hu1, Set.indicator_of_notMem hu]

/-- The even and odd mode coefficients of a form at the slice `u = 1`. -/
def evenCoef (C : CylindricalEnd U Y g o h oY) (i : evenSigIdx h oY) (ψ : Tup) : ℝ :=
  inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.evenSlices ψ 1))

/-- See `evenCoef`. -/
def oddCoef (C : CylindricalEnd U Y g o h oY) (i : evenSigIdx h oY) (ψ : Tup) : ℝ :=
  inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.oddSlices ψ 1))

omit [T2Space U] [SigmaCompactSpace U] in
theorem continuous_evenSliceNorm (C : CylindricalEnd U Y g o h oY) (ψ : Tup) :
    Continuous fun u => ‖evenFormToL2 h (C.evenSlices ψ u)‖ ^ 2 := by
  have e : (fun u => ‖evenFormToL2 h (C.evenSlices ψ u)‖ ^ 2) = fun u =>
      metricFormL2Inner h (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1))
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.1)) +
      metricFormL2Inner h (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1))
        (slice u (DifferentialForm.pullback C.toFun C.contMDiff ψ.2.2.1)) := by
    funext u
    rw [← real_inner_self_eq_norm_sq, inner_evenFormToL2]
    rfl
  rw [e]
  exact (continuous_metricFormL2Inner_slice h _).add (continuous_metricFormL2Inner_slice h _)

omit [T2Space U] [SigmaCompactSpace U] in
theorem continuous_oddSliceNorm (C : CylindricalEnd U Y g o h oY) (ψ : Tup) :
    Continuous fun u => ‖evenFormToL2 h (C.oddSlices ψ u)‖ ^ 2 := by
  have e : (fun u => ‖evenFormToL2 h (C.oddSlices ψ u)‖ ^ 2) = fun u =>
      C.sliceEnergy ψ u - ‖evenFormToL2 h (C.evenSlices ψ u)‖ ^ 2 := by
    funext u
    simp only [sliceEnergy]
    ring
  rw [e]
  exact (continuous_sliceEnergy C ψ).sub (continuous_evenSliceNorm C ψ)

/-- A sum of two continuous nonnegative functions has finite integral iff both do. -/
theorem lintegral_two_add_lt_top_iff {fe fo : ℝ → ℝ} (hfe : Continuous fe) (hfo : Continuous fo)
    (he : ∀ u, 0 ≤ fe u) (ho : ∀ u, 0 ≤ fo u) :
    (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * (fe u + fo u))) < ⊤ ↔
      (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (fe u)) < ⊤ ∧
        (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (fo u)) < ⊤ := by
  have hsplit : ∀ u, ENNReal.ofReal (2 * (fe u + fo u)) =
      2 * ENNReal.ofReal (fe u) + 2 * ENNReal.ofReal (fo u) := by
    intro u
    rw [mul_add, ENNReal.ofReal_add (by linarith [he u]) (by linarith [ho u]),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  simp_rw [hsplit]
  have m1 : Measurable fun u => ENNReal.ofReal (fe u) := ENNReal.measurable_ofReal.comp hfe.measurable
  have m2 : Measurable fun u => ENNReal.ofReal (fo u) := ENNReal.measurable_ofReal.comp hfo.measurable
  have m3 : Measurable fun u => 2 * ENNReal.ofReal (fe u) := measurable_const.mul m1
  have k : ∀ X : ℝ≥0∞, 2 * X < ⊤ ↔ X < ⊤ := fun X =>
    ⟨fun hX => lt_of_le_of_lt (le_mul_of_one_le_left zero_le (by norm_num)) hX,
      fun hX => ENNReal.mul_lt_top (by norm_num) hX⟩
  rw [lintegral_add_left m3, lintegral_const_mul _ m1, lintegral_const_mul _ m2,
    ENNReal.add_lt_top, k, k]

/-- **`L²` on the end ⟺ no non-decaying modes** (`ψ ∈ Ω⁻`, `Dψ = 0`): `Σ|ψ_k|²` is integrable iff
all boundary coefficients with `λ ≤ 0` vanish. -/
theorem integrable_iff_modes (C : CylindricalEnd U Y g o h oY) {ψ : Tup}
    (hψ : ψ ∈ (signatureComplex4 g o).minus) (hD : (signatureComplex4 g o).dirac ψ = 0) :
    Integrable (totalNormSq g ψ) μU ↔
      ∀ i, evenSigEigenvalue h oY i ≤ 0 → C.evenCoef i ψ = 0 ∧ C.oddCoef i ψ = 0 := by
  have hle := halfCylinderB_lintegral_lt_top_iff h oY (C.modeSolution_minus hψ hD)
  have hlo := halfCylinderB_lintegral_lt_top_iff h oY (C.modeSolution_minus_odd hψ hD)
  simp only [zero_add] at hle hlo
  rw [C.integrable_iff_farEnd, C.lintegral_farEnd hψ]
  have hfe : Continuous fun u : ℝ => ‖evenFormToL2 h (C.evenSlices ψ (u + 1))‖ ^ 2 :=
    (continuous_evenSliceNorm C ψ).comp (by fun_prop : Continuous fun u : ℝ => u + 1)
  have hfo : Continuous fun u : ℝ => ‖evenFormToL2 h (C.oddSlices ψ (u + 1))‖ ^ 2 :=
    (continuous_oddSliceNorm C ψ).comp (by fun_prop : Continuous fun u : ℝ => u + 1)
  have key := lintegral_two_add_lt_top_iff hfe hfo (fun u => sq_nonneg _) (fun u => sq_nonneg _)
  have e : ∀ u : ℝ, C.sliceEnergy ψ (u + 1) = ‖evenFormToL2 h (C.evenSlices ψ (u + 1))‖ ^ 2 +
      ‖evenFormToL2 h (C.oddSlices ψ (u + 1))‖ ^ 2 := fun u => rfl
  simp_rw [e]
  rw [key, hle, hlo]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    exact ⟨h1 i hi, h2 i hi⟩
  · intro h1
    exact ⟨fun i hi => (h1 i hi).1, fun i hi => (h1 i hi).2⟩

end CylindricalEnd

end EndL2Criteria

end IndexTheory

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section ZeroModeLinear

open SpectralEta
variable {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : HilbertBasis ι ℝ V) (lam : ι → ℝ)

theorem zeroModeProjection_add (x y : V) :
    zeroModeProjection b lam (x + y) = zeroModeProjection b lam x + zeroModeProjection b lam y := by
  apply b.repr.injective
  ext j
  rw [b.repr_apply_apply, map_add, lp.coeFn_add, Pi.add_apply, b.repr_apply_apply,
    b.repr_apply_apply, inner_zeroModeProjection, inner_zeroModeProjection,
    inner_zeroModeProjection, inner_add_right]
  split_ifs <;> simp

theorem zeroModeProjection_smul (c : ℝ) (x : V) :
    zeroModeProjection b lam (c • x) = c • zeroModeProjection b lam x := by
  apply b.repr.injective
  ext j
  rw [b.repr_apply_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, b.repr_apply_apply,
    inner_zeroModeProjection, inner_zeroModeProjection, real_inner_smul_right]
  split_ifs <;> simp

theorem zeroModeProjection_eq_zero_iff (x : V) :
    zeroModeProjection b lam x = 0 ↔ ∀ i, lam i = 0 → inner ℝ (b i) x = 0 := by
  constructor
  · intro hx i hi
    have := inner_zeroModeProjection (b := b) (lam := lam) x i
    rw [hx, inner_zero_right] at this
    simp only [hi, ↓reduceIte] at this
    exact this.symm
  · intro hx
    apply b.repr.injective
    ext j
    rw [b.repr_apply_apply, inner_zeroModeProjection, map_zero]
    split_ifs with hj
    · rw [hx j hj]
      rfl
    · rfl

end ZeroModeLinear

section ExtendedKernel

open Collar SpectralEta
open scoped ENNReal

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

local notation "μU" => riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g
local notation "Tup" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4

namespace CylindricalEnd

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
theorem evenSlices_add (C : CylindricalEnd U Y g o h oY) (ψ φ : Tup) (u : ℝ) :
    C.evenSlices (ψ + φ) u = C.evenSlices ψ u + C.evenSlices φ u := by
  unfold evenSlices
  simp only [Prod.fst_add, Prod.snd_add, DifferentialForm.pullback_add, slice_add, Prod.mk_add_mk]

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
theorem evenSlices_smul (C : CylindricalEnd U Y g o h oY) (c : ℝ) (ψ : Tup) (u : ℝ) :
    C.evenSlices (c • ψ) u = c • C.evenSlices ψ u := by
  unfold evenSlices
  simp only [Prod.smul_fst, Prod.smul_snd, DifferentialForm.pullback_smul, slice_smul, Prod.smul_mk]

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
theorem oddSlices_add (C : CylindricalEnd U Y g o h oY) (ψ φ : Tup) (u : ℝ) :
    C.oddSlices (ψ + φ) u = C.oddSlices ψ u + C.oddSlices φ u := by
  unfold oddSlices
  rw [← map_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, DifferentialForm.pullback_add, slice_add, Prod.mk_add_mk,
    neg_add]

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
theorem oddSlices_smul (C : CylindricalEnd U Y g o h oY) (c : ℝ) (ψ : Tup) (u : ℝ) :
    C.oddSlices (c • ψ) u = c • C.oddSlices ψ u := by
  unfold oddSlices
  rw [← map_smul]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, DifferentialForm.pullback_smul, slice_smul, Prod.smul_mk,
    smul_neg]

/-- **The extended `L²` kernel of `D⁻`**: forms `ψ ∈ Ω⁻` with `Dψ = 0` and no growing mode along the
end (equivalently, bounded slices: `mem_ext_iff_bounded`). -/
def extKernelMinus (C : CylindricalEnd U Y g o h oY) : Submodule ℝ Tup where
  carrier := {ψ | ψ ∈ (signatureComplex4 g o).minus ∧ (signatureComplex4 g o).dirac ψ = 0 ∧
    ∀ i, evenSigEigenvalue h oY i < 0 → C.evenCoef i ψ = 0 ∧ C.oddCoef i ψ = 0}
  zero_mem' := ⟨zero_mem _, map_zero _, fun i _ => by
    refine ⟨?_, ?_⟩
    · have := C.evenSlices_smul 0 0 1
      rw [zero_smul, zero_smul] at this
      unfold evenCoef
      rw [this, map_zero, inner_zero_right]
    · have := C.oddSlices_smul 0 0 1
      rw [zero_smul, zero_smul] at this
      unfold oddCoef
      rw [this, map_zero, inner_zero_right]⟩
  add_mem' {ψ φ} hψ hφ := ⟨add_mem hψ.1 hφ.1, by rw [map_add, hψ.2.1, hφ.2.1, add_zero],
    fun i hi => by
      refine ⟨?_, ?_⟩
      · unfold evenCoef at *
        rw [C.evenSlices_add, map_add, inner_add_right, (hψ.2.2 i hi).1, (hφ.2.2 i hi).1, add_zero]
      · unfold oddCoef at *
        rw [C.oddSlices_add, map_add, inner_add_right, (hψ.2.2 i hi).2, (hφ.2.2 i hi).2,
          add_zero]⟩
  smul_mem' c ψ hψ := ⟨Submodule.smul_mem _ c hψ.1, by rw [map_smul, hψ.2.1, smul_zero],
    fun i hi => by
      refine ⟨?_, ?_⟩
      · unfold evenCoef at *
        have e : inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (c • C.evenSlices ψ 1)) =
            c * inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.evenSlices ψ 1)) :=
          (map_smul ((innerₛₗ ℝ (evenSigBasis h oY i)).comp (evenFormToL2 h)) c
            (C.evenSlices ψ 1)).trans (smul_eq_mul _ _)
        rw [C.evenSlices_smul, e, (hψ.2.2 i hi).1, mul_zero]
      · unfold oddCoef at *
        have e : inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (c • C.oddSlices ψ 1)) =
            c * inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.oddSlices ψ 1)) :=
          (map_smul ((innerₛₗ ℝ (evenSigBasis h oY i)).comp (evenFormToL2 h)) c
            (C.oddSlices ψ 1)).trans (smul_eq_mul _ _)
        rw [C.oddSlices_smul, e, (hψ.2.2 i hi).2, mul_zero]⟩

omit [T2Space U] [SigmaCompactSpace U] in
/-- **Extended solutions are the bounded solutions.** -/
theorem mem_ext_iff_bounded (C : CylindricalEnd U Y g o h oY) (ψ : Tup) :
    ψ ∈ C.extKernelMinus ↔ ψ ∈ (signatureComplex4 g o).minus ∧
      (signatureComplex4 g o).dirac ψ = 0 ∧ ∃ c, ∀ u, 0 ≤ u →
        ‖evenFormToL2 h (C.evenSlices ψ (u + 1))‖ ≤ c ∧
          ‖evenFormToL2 h (C.oddSlices ψ (u + 1))‖ ≤ c := by
  constructor
  · rintro ⟨hψ, hD, hneg⟩
    obtain ⟨c1, hc1⟩ := (halfCylinderB_bounded_iff h oY (C.modeSolution_minus hψ hD)).mpr
      (fun i hi => by simpa only [zero_add, evenCoef] using (hneg i hi).1)
    obtain ⟨c2, hc2⟩ := (halfCylinderB_bounded_iff h oY (C.modeSolution_minus_odd hψ hD)).mpr
      (fun i hi => by simpa only [zero_add, oddCoef] using (hneg i hi).2)
    exact ⟨hψ, hD, max c1 c2, fun u hu => ⟨(hc1 u hu).trans (le_max_left _ _),
      (hc2 u hu).trans (le_max_right _ _)⟩⟩
  · rintro ⟨hψ, hD, c, hc⟩
    have h1 := (halfCylinderB_bounded_iff h oY (C.modeSolution_minus hψ hD)).mp
      ⟨c, fun u hu => (hc u hu).1⟩
    have h2 := (halfCylinderB_bounded_iff h oY (C.modeSolution_minus_odd hψ hD)).mp
      ⟨c, fun u hu => (hc u hu).2⟩
    simp only [zero_add] at h1 h2
    exact ⟨hψ, hD, fun i hi => ⟨h1 i hi, h2 i hi⟩⟩

/-- **The limiting-value map** `ψ ↦ (P₀(a₀,a₂)(1), P₀ S⁻¹(a₁,-a₃)(1))` on extended solutions: the
limits of the even and odd slices along the end (`tendsto_limitValue`). -/
def limitValue (C : CylindricalEnd U Y g o h oY) :
    C.extKernelMinus →ₗ[ℝ] evenFormL2 h × evenFormL2 h where
  toFun ψ := (zeroModeProjection (evenSigBasis h oY) (evenSigEigenvalue h oY)
      (evenFormToL2 h (C.evenSlices ψ.1 1)),
    zeroModeProjection (evenSigBasis h oY) (evenSigEigenvalue h oY)
      (evenFormToL2 h (C.oddSlices ψ.1 1)))
  map_add' ψ φ := by
    simp only [Submodule.coe_add, C.evenSlices_add, C.oddSlices_add, map_add,
      zeroModeProjection_add, Prod.mk_add_mk]
  map_smul' c ψ := by
    simp only [Submodule.coe_smul, C.evenSlices_smul, C.oddSlices_smul, map_smul,
      zeroModeProjection_smul, Prod.smul_mk, RingHom.id_apply]

omit [T2Space U] [SigmaCompactSpace U] in
/-- The slices of an extended solution converge to its limiting value. -/
theorem tendsto_limitValue (C : CylindricalEnd U Y g o h oY) (ψ : C.extKernelMinus) :
    Filter.Tendsto (fun u => evenFormToL2 h (C.evenSlices ψ.1 (u + 1))) Filter.atTop
        (nhds (C.limitValue ψ).1) ∧
      Filter.Tendsto (fun u => evenFormToL2 h (C.oddSlices ψ.1 (u + 1))) Filter.atTop
        (nhds (C.limitValue ψ).2) := by
  obtain ⟨hψ, hD, hneg⟩ := ψ.2
  have h1 := halfCylinderB_tendsto h oY (C.modeSolution_minus hψ hD)
    (fun i hi => by simpa only [zero_add, evenCoef] using (hneg i hi).1)
  have h2 := halfCylinderB_tendsto h oY (C.modeSolution_minus_odd hψ hD)
    (fun i hi => by simpa only [zero_add, oddCoef] using (hneg i hi).2)
  simp only [zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- All components are `L²` iff `Σ|ψ_k|²` is integrable. -/
theorem forall_mem_l2Forms_iff (ψ : Tup) :
    (ψ.1 ∈ l2Forms g 0 ∧ ψ.2.1 ∈ l2Forms g 1 ∧ ψ.2.2.1 ∈ l2Forms g 2 ∧
      ψ.2.2.2.1 ∈ l2Forms g 3 ∧ ψ.2.2.2.2 ∈ l2Forms g 4) ↔ Integrable (totalNormSq g ψ) μU := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact (((h0.add h1).add h2).add h3).add h4
  · intro hi
    have hle : ∀ {k : ℕ} (w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k),
        (∀ x, metricExteriorInnerAt g x (w x) (w x) ≤ totalNormSq g ψ x) →
          w ∈ l2Forms g k := by
      intro k w hw
      refine hi.mono' (contMDiff_metricExteriorInnerAt g w w).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (metricExteriorInnerAt_self_nonneg g x _)]
      exact hw x
    have n0 := fun x => metricExteriorInnerAt_self_nonneg g x (ψ.1 x)
    have n1 := fun x => metricExteriorInnerAt_self_nonneg g x (ψ.2.1 x)
    have n2 := fun x => metricExteriorInnerAt_self_nonneg g x (ψ.2.2.1 x)
    have n3 := fun x => metricExteriorInnerAt_self_nonneg g x (ψ.2.2.2.1 x)
    have n4 := fun x => metricExteriorInnerAt_self_nonneg g x (ψ.2.2.2.2 x)
    refine ⟨hle _ fun x => ?_, hle _ fun x => ?_, hle _ fun x => ?_, hle _ fun x => ?_,
      hle _ fun x => ?_⟩ <;>
      · unfold totalNormSq
        linarith [n0 x, n1 x, n2 x, n3 x, n4 x]

/-- **`L²` kernel of `D⁻` = extended solutions with zero limiting value.** -/
theorem mem_l2DiracKernelMinus_iff (C : CylindricalEnd U Y g o h oY) (ψ : C.extKernelMinus) :
    ψ.1 ∈ l2DiracKernelMinus g o ↔ C.limitValue ψ = 0 := by
  obtain ⟨hψ, hD, hneg⟩ := ψ.2
  have hl2 : ψ.1 ∈ l2DiracKernelMinus g o ↔ Integrable (totalNormSq g ψ.1) μU := by
    constructor
    · intro hm
      exact (forall_mem_l2Forms_iff ψ.1).mp ⟨hm.1.1, hm.1.2.1, hm.1.2.2.1, hm.1.2.2.2.1,
        hm.1.2.2.2.2.1⟩
    · intro hi
      obtain ⟨h0, h1, h2, h3, h4⟩ := (forall_mem_l2Forms_iff ψ.1).mpr hi
      exact ⟨⟨h0, h1, h2, h3, h4, hD⟩, hψ⟩
  rw [hl2, C.integrable_iff_modes hψ hD]
  have hz : C.limitValue ψ = 0 ↔ (∀ i, evenSigEigenvalue h oY i = 0 → C.evenCoef i ψ.1 = 0) ∧
      ∀ i, evenSigEigenvalue h oY i = 0 → C.oddCoef i ψ.1 = 0 := by
    rw [Prod.ext_iff]
    exact Iff.and (zeroModeProjection_eq_zero_iff _ _ _) (zeroModeProjection_eq_zero_iff _ _ _)
  rw [hz]
  constructor
  · intro hall
    exact ⟨fun i hi => (hall i hi.le).1, fun i hi => (hall i hi.le).2⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases hi.lt_or_eq with hlt | heq
    · exact hneg i hlt
    · exact ⟨h1 i heq, h2 i heq⟩

end CylindricalEnd

end ExtendedKernel

end IndexTheory

namespace IndexTheory

open DifferentialGeometry.Integral.Measure

section ExtendedDimension

open Collar SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

namespace CylindricalEnd

/-- `L²` solutions of `D⁻` are extended solutions. -/
theorem l2DiracKernelMinus_le_ext (C : CylindricalEnd U Y g o h oY) :
    l2DiracKernelMinus g o ≤ C.extKernelMinus := by
  intro ψ hψ
  obtain ⟨⟨h0, h1, h2, h3, h4, hD⟩, hm⟩ := hψ
  have hi := (forall_mem_l2Forms_iff (g := g) ψ).mp ⟨h0, h1, h2, h3, h4⟩
  have hc := (C.integrable_iff_modes hm hD).mp hi
  exact ⟨hm, hD, fun i hi' => hc i hi'.le⟩

/-- The kernel of the limiting-value map is the `L²` kernel of `D⁻`. -/
theorem map_ker_limitValue (C : CylindricalEnd U Y g o h oY) :
    (LinearMap.ker C.limitValue).map C.extKernelMinus.subtype = l2DiracKernelMinus g o := by
  ext ψ
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (C.mem_l2DiracKernelMinus_iff φ).mpr (LinearMap.mem_ker.mp hφ)
  · intro hψ
    refine ⟨⟨ψ, C.l2DiracKernelMinus_le_ext hψ⟩, ?_, rfl⟩
    exact LinearMap.mem_ker.mpr ((C.mem_l2DiracKernelMinus_iff _).mp hψ)

omit [T2Space U] [SigmaCompactSpace U] in
/-- The limiting values lie in the (finite-dimensional) kernel of `B`. -/
theorem range_limitValue_le (C : CylindricalEnd U Y g o h oY) :
    LinearMap.range C.limitValue ≤ LinearMap.range
      (((evenFormToL2 h).comp (LinearMap.ker (evenSignatureOperator3 h oY)).subtype).prodMap
        ((evenFormToL2 h).comp (LinearMap.ker (evenSignatureOperator3 h oY)).subtype)) := by
  rintro _ ⟨ψ, rfl⟩
  obtain ⟨k1, hk1, e1⟩ := exists_mem_ker_zeroModeProjection h oY (evenFormToL2 h (C.evenSlices ψ.1 1))
  obtain ⟨k2, hk2, e2⟩ := exists_mem_ker_zeroModeProjection h oY (evenFormToL2 h (C.oddSlices ψ.1 1))
  exact ⟨(⟨k1, hk1⟩, ⟨k2, hk2⟩), Prod.ext e1 e2⟩

omit [T2Space U] [SigmaCompactSpace U] in
theorem finDim_range_limitValue (C : CylindricalEnd U Y g o h oY) :
    FiniteDimensional ℝ (LinearMap.range C.limitValue) := by
  have := (kernelDimEven_eq_finrank h oY).1
  exact Submodule.finiteDimensional_of_le C.range_limitValue_le

/-- **`dim ext⁻ = dim ker_{L²} D⁻ + h_∞`** (`h_∞` = dimension of the space of limiting values). -/
theorem finrank_extKernelMinus (C : CylindricalEnd U Y g o h oY)
    [FiniteDimensional ℝ (l2DiracKernelMinus g o)] :
    FiniteDimensional ℝ C.extKernelMinus ∧
      Module.finrank ℝ C.extKernelMinus = Module.finrank ℝ (l2DiracKernelMinus g o) +
        Module.finrank ℝ (LinearMap.range C.limitValue) := by
  have := C.finDim_range_limitValue
  have e := Submodule.equivMapOfInjective C.extKernelMinus.subtype
    C.extKernelMinus.injective_subtype (LinearMap.ker C.limitValue)
  have eker : Module.finrank ℝ (LinearMap.ker C.limitValue) =
      Module.finrank ℝ (l2DiracKernelMinus g o) := by
    rw [e.finrank_eq, C.map_ker_limitValue]
  have hker : FiniteDimensional ℝ (LinearMap.ker C.limitValue) := by
    have h2 : FiniteDimensional ℝ ((LinearMap.ker C.limitValue).map C.extKernelMinus.subtype) := by
      rw [C.map_ker_limitValue]
      infer_instance
    exact LinearEquiv.finiteDimensional e.symm
  have hq : FiniteDimensional ℝ (C.extKernelMinus ⧸ LinearMap.ker C.limitValue) :=
    LinearEquiv.finiteDimensional C.limitValue.quotKerEquivRange.symm
  have hfd : FiniteDimensional ℝ C.extKernelMinus :=
    Module.Finite.of_submodule_quotient (LinearMap.ker C.limitValue)
  refine ⟨hfd, ?_⟩
  have := LinearMap.finrank_range_add_finrank_ker C.limitValue
  omega

/-- **The index of the APS problem, elongated form**: `dim ker_{L²} D⁺ − dim(extended `L²` kernel of
`D⁻`)` on the manifold with a cylindrical end (APS I (3.25): the cokernel of the APS problem is the
space of extended `L²` solutions of `D* = D⁻`). -/
def apsIndexEnd (C : CylindricalEnd U Y g o h oY) : ℤ :=
  (Module.finrank ℝ (l2DiracKernelPlus g o) : ℤ) - Module.finrank ℝ C.extKernelMinus

end CylindricalEnd

end ExtendedDimension

section T1Assembly

open DeRham IndexTheory.Topology

attribute [local instance] interiorOpensChartedSpace DeRham.interiorOpens_isManifoldSig
  DeRham.interiorOpens_sigmaCompactSig

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K))}
  {o : ManifoldOrientation (𝓡∂ 4) K 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- **Named hypothesis (APS I (4.9)–(4.13), topological identification of `h_∞`)**: the limiting
values of extended `L²` solutions of `D⁻` on the elongation of `K` span a space of dimension
`Σ_k rank(Hᵏ(K) → Hᵏ(∂K))` (they are the image of `H*(K)` in `H*(∂K) ≅ ker B`). Not proved here:
it needs the de Rham/singular identification on the end cross-section and the Hodge decomposition
of extended harmonic forms. -/
def LimitingValuesTopology
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY) :
    Prop :=
  Module.finrank ℝ (LinearMap.range C.limitValue) =
    ∑ k ∈ Finset.range 4, Module.finrank ℝ (LinearMap.range
      (ssetCohomologyPullback (DifferentialGeometry.Topology.SingularPair.pair (TopCat.of K)
        ((𝓡∂ 4).boundary K)).hom k))

/-- **T1 (assembly).** On `int K` with a cylindrical end, given Weyl's lemma for weakly harmonic
two-forms, the topological identification of the limiting values (`LimitingValuesTopology`) and a
homeomorphism `Y ≃ₜ ∂K`, the index of the APS problem (elongated form) is
`boundarySignature − h(B_ev)`. -/
theorem CylindricalEnd.apsIndexEnd_eq
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (hreg : WeakHarmonicTwoFormsSmooth g (interiorOrientation o))
    (hlim : LimitingValuesTopology C) (e : Y ≃ₜ (𝓡∂ 4).boundary K) :
    C.apsIndexEnd = boundarySignature o - kernelDimEven h oY := by
  have := finiteDimensional_l2ClosedFunctions o g
  have := C.finiteDim_l2HarmonicOneForms
  have := C.finiteDimensional_l2Harmonic
  have : FiniteDimensional ℝ (l2DiracKernelMinus g (interiorOrientation o)) :=
    LinearEquiv.finiteDimensional C.l2DiracKernelMinusEquiv.symm
  obtain ⟨-, hdim⟩ := C.finrank_extKernelMinus
  have hcount := sum_finrank_range_restrict_eq_kernelDimEven o h oY e
  have hsig := C.boundarySig_eq_l2Index hreg
  unfold CylindricalEnd.apsIndexEnd
  rw [hdim, hlim, hcount, hsig]
  push_cast
  ring

end T1Assembly

end IndexTheory
