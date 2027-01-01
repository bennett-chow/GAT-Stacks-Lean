/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartEngine
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetime
import RicciFlow.Analysis.Heat.Evolving.KernelMetricRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Bamler.Structure.CodimTwoAlmostStaticGeneric
import RicciFlow.Bamler.Regularity.CurvatureRadiusContinuity

/-! # Measurability in time of the small-radius mass on a bad row

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5946–5949: the band mass of
`{r_Rm < r₀}` is integrated over the ages, which needs the conjugate mass
`t ↦ νᵢ_t{r_Rm(·, t) < r₀}` to be measurable on `[T - 1, T]`.

The frozen `RowSmallRadiusMassMeasurableStatement E n` is proved here
(`rowSmallRadiusMassMeasurable`), through the intermediate statement

* `RowRadiusSublevelMeasurableStatement E n`: the space-time sublevel set
  `{(t, x) : t ∈ [T - 1, T], r_Rm(x, t) < r₀}` of a bad row is measurable
  (`rowRadiusSublevelMeasurable`, from the joint continuity
  `continuousOn_curvatureRadius`),

and `rowSmallRadiusMassMeasurable_of_sublevel`: on a band `[T - 1, c]` with `c < T` the
slice volumes are densities against the fixed volume of `g(T)`
(`riemannianVolumeMeasure_eq_spacetimeDensity`), the kernel is jointly continuous before the
pole (`KernelSmoothOn.contMDiffOn_fixed_pole`), so the conjugate mass is a lintegral of a
jointly measurable integrand, measurable in `t` by Tonelli. The bands exhaust `[T - 1, T)` and the
endpoint `T` is null.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

variable (E) in
/-- **Borel measurability of the curvature radius in space-time.** On a bad row the
space-time sublevel set `{(t, x) : t ∈ [T - 1, T], r_Rm(x, t) < r₀}` is measurable
(proved below, `rowRadiusSublevelMeasurable`). -/
def RowRadiusSublevelMeasurableStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (Z : CodimTwoBadRowGen.{u} E n Y) (r₀ : ℝ),
    MeasurableSet ((Icc (Z.T - 1) Z.T ×ˢ (univ : Set Z.M)) ∩
      {p : ℝ × Z.M | curvatureRadius Z.S p.2 p.1 < ENNReal.ofReal r₀})

namespace CodimTwoBadRowGen

variable {n : ℕ} {Y : ℝ}

/-- The splitting window starts strictly before `T - 1`. -/
theorem start_lt_sub_one (Z : CodimTwoBadRowGen.{u} E n Y) :
    splittingStart Z.T Z.tolerance 1 < Z.T - 1 := by
  have h := (one_lt_inv₀ Z.tolerance_mem.1).2 Z.tolerance_mem.2
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-- On a band `[T - 1, c]` with `c < T`, the conjugate mass of a measurable space-time set
inside `[T - 1, T] × M` agrees with a measurable function of time. -/
theorem exists_measurable_eq_sliceMeasure_band (Z : CodimTwoBadRowGen.{u} E n Y)
    {A : Set (ℝ × Z.M)} (hA : MeasurableSet A) {c : ℝ} (hc : c < Z.T) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
      ∀ t ∈ Icc (Z.T - 1) c, Z.sliceMeasure t (Prod.mk t ⁻¹' A) = G t := by
  classical
  let q := Z.S.base.metric Z.T
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := Z.M) q
  have : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  have : SecondCountableTopology Z.M := ChartedSpace.secondCountable_of_sigmaCompact E Z.M
  have hJ : Icc (Z.T - 1) c ⊆ Ioo (splittingStart Z.T Z.tolerance 1) Z.T :=
    fun t ht => ⟨Z.start_lt_sub_one.trans_le ht.1, ht.2.trans_lt hc⟩
  have hρ := measurable_riemannianSpacetimeDensity q Z.S.base.metric isOpen_Ioo
    Z.locallySmooth.contMDiffOn_interior hJ
  let ρ := riemannianSpacetimeDensity q Z.S.base.metric (Z.T - 1) c
  let B : Set (ℝ × Z.M) := Icc (Z.T - 1) c ×ˢ univ
  let k : ℝ × Z.M → ℝ≥0∞ := B.indicator (fun p => ENNReal.ofReal (Z.K Z.p Z.T p.2 p.1))
  have hk : Measurable k := by
    have hcont : ContinuousOn (fun p : ℝ × Z.M => ENNReal.ofReal (Z.K Z.p Z.T p.2 p.1)) B :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((Z.heatKernel.smooth.contMDiffOn_fixed_pole le_rfl Z.p).continuousOn.mono
          (prod_mono (fun t ht => ⟨Z.start_lt_sub_one.le.trans ht.1, ht.2.trans_lt hc⟩)
            Subset.rfl))
    have hm := hcont.measurable_piecewise (continuousOn_const (c := (0 : ℝ≥0∞)))
      (measurableSet_Icc.prod MeasurableSet.univ)
    convert hm using 1
    funext p
    by_cases hp : p ∈ B
    · simp only [k, indicator_of_mem hp, piecewise_eq_of_mem _ _ _ hp]
    · simp only [k, indicator_of_notMem hp, piecewise_eq_of_notMem _ _ _ hp]
  refine ⟨fun t => ∫⁻ x, (ρ (t, x) : ℝ≥0∞) * A.indicator k (t, x) ∂μ,
    (hρ.coe_nnreal_ennreal.mul (hk.indicator hA)).lintegral_prod_right', ?_⟩
  intro t ht
  have htT : t ≠ Z.T := (ht.2.trans_lt hc).ne
  have hS : MeasurableSet (Prod.mk t ⁻¹' A) := hA.preimage measurable_prodMk_left
  have hkt : (fun y => k (t, y)) = fun y => ENNReal.ofReal (Z.K Z.p Z.T y t) :=
    funext fun y => indicator_of_mem (show (t, y) ∈ B from ⟨ht, mem_univ y⟩) _
  have hkm : Measurable fun y => ENNReal.ofReal (Z.K Z.p Z.T y t) :=
    hkt ▸ hk.comp measurable_prodMk_left
  have hρt : Measurable fun x => (ρ (t, x) : ℝ≥0∞) :=
    hρ.coe_nnreal_ennreal.comp measurable_prodMk_left
  have hvol := riemannianVolumeMeasure_eq_spacetimeDensity q Z.S.base.metric ht
  simp only [sliceMeasure, conjugateKernelMeasure, htT, ↓reduceIte, sliceVolume]
  rw [hvol, withDensity_apply _ hS, ← lintegral_indicator hS,
    lintegral_withDensity_eq_lintegral_mul _ hρt (hkm.indicator hS)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  congr 1
  by_cases hx : x ∈ Prod.mk t ⁻¹' A
  · rw [indicator_of_mem hx, indicator_of_mem (show (t, x) ∈ A from hx)]
    exact (congrFun hkt x).symm
  · rw [indicator_of_notMem hx, indicator_of_notMem (show (t, x) ∉ A from hx)]

end CodimTwoBadRowGen

/-- **The space-time sublevel child holds**: the curvature radius of a bad row is jointly
continuous on its time domain (`continuousOn_curvatureRadius`), and `[T - 1, T]` lies in the
splitting window. -/
theorem rowRadiusSublevelMeasurable {n : ℕ} : RowRadiusSublevelMeasurableStatement.{u} E n := by
  intro Y Z r₀
  classical
  have : SecondCountableTopology Z.M := ChartedSpace.secondCountable_of_sigmaCompact E Z.M
  let B : Set (ℝ × Z.M) := Icc (Z.T - 1) Z.T ×ˢ univ
  have hB : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  have hsub : Icc (Z.T - 1) Z.T ⊆ Z.D.carrier := fun t ht =>
    Z.window ⟨Z.start_lt_sub_one.le.trans ht.1, ht.2⟩
  have hc : ContinuousOn (fun p : ℝ × Z.M => curvatureRadius Z.S p.2 p.1) B :=
    (continuousOn_curvatureRadius Z.S Z.isSolutionOn Z.interval Z.regular).mono
      (prod_mono hsub Subset.rfl)
  have hm := hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ≥0∞))) hB
  have he : B ∩ {p : ℝ × Z.M | curvatureRadius Z.S p.2 p.1 < ENNReal.ofReal r₀} =
      B ∩ (B.piecewise (fun p : ℝ × Z.M => curvatureRadius Z.S p.2 p.1) fun _ => 0) ⁻¹'
        Iio (ENNReal.ofReal r₀) := by
    ext p
    constructor
    · rintro ⟨hp, hlt⟩
      refine ⟨hp, ?_⟩
      rw [mem_preimage, piecewise_eq_of_mem _ _ _ hp]
      exact hlt
    · rintro ⟨hp, hlt⟩
      rw [mem_preimage, piecewise_eq_of_mem _ _ _ hp] at hlt
      exact ⟨hp, hlt⟩
  change MeasurableSet (B ∩ _)
  rw [he]
  exact hB.inter (hm measurableSet_Iio)

/-- **`RowSmallRadiusMassMeasurableStatement` over the space-time sublevel child.** -/
theorem rowSmallRadiusMassMeasurable_of_sublevel {n : ℕ}
    (hA : RowRadiusSublevelMeasurableStatement.{u} E n) :
    RowSmallRadiusMassMeasurableStatement.{u} E n := by
  intro Y Z r₀
  let A : Set (ℝ × Z.M) := (Icc (Z.T - 1) Z.T ×ˢ (univ : Set Z.M)) ∩
    {p : ℝ × Z.M | curvatureRadius Z.S p.2 p.1 < ENNReal.ofReal r₀}
  have hpre : ∀ t ∈ Icc (Z.T - 1) Z.T,
      Prod.mk t ⁻¹' A = {x | curvatureRadius Z.S x t < ENNReal.ofReal r₀} := by
    intro t ht
    ext x
    simp [A, ht.1, ht.2]
  have hband : ∀ m : ℕ, AEMeasurable
      (fun t => Z.sliceMeasure t {x | curvatureRadius Z.S x t < ENNReal.ofReal r₀})
      (volume.restrict (Icc (Z.T - 1) (Z.T - 1 / ((m : ℝ) + 1)))) := by
    intro m
    have hm : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨G, hG, hfG⟩ := Z.exists_measurable_eq_sliceMeasure_band (hA Y Z r₀)
      (c := Z.T - 1 / ((m : ℝ) + 1)) (by linarith)
    refine hG.aemeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun t ht => ?_))
    rw [← hfG t ht, hpre t ⟨ht.1, ht.2.trans (by linarith)⟩]
  have hU : (⋃ m : ℕ, Icc (Z.T - 1) (Z.T - 1 / ((m : ℝ) + 1))) = Ico (Z.T - 1) Z.T := by
    ext t
    simp only [mem_iUnion, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨m, h1, h2⟩
      have hm : 0 < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h2)
      exact ⟨m, h1, by linarith⟩
  have hIco : AEMeasurable
      (fun t => Z.sliceMeasure t {x | curvatureRadius Z.S x t < ENNReal.ofReal r₀})
      (volume.restrict (Ico (Z.T - 1) Z.T)) := by
    rw [← hU]
    exact aemeasurable_iUnion_iff.2 hband
  rwa [Measure.restrict_congr_set Ico_ae_eq_Icc] at hIco

/-- **`RowSmallRadiusMassMeasurableStatement` holds.** -/
theorem rowSmallRadiusMassMeasurable {n : ℕ} : RowSmallRadiusMassMeasurableStatement.{u} E n :=
  rowSmallRadiusMassMeasurable_of_sublevel rowRadiusSublevelMeasurable

end RicciFlow.Bamler.Structure
