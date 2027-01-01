/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffBandLoss
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Integrated cutoff loss from actual partial-flow measure domination

The transport premise restricts the terminal measure to the points surviving
to the tested time. It makes no assertion that those sets have full measure.
The state manifold must represent the global regular locus in a geometric
application: maximality within one bounded chart also counts chart exits.
-/
noncomputable section
open Set Filter Bundle DifferentialGeometry MeasureTheory Function
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- The totalized maximal flow is measurable: it is smooth on its open natural
domain and equals the original pole off that domain. This uses the native
junk-value convention only to establish measurability, never as a trajectory. -/
theorem measurable_maximal_characteristic
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M))) :
    Measurable (fun p : M × ℝ => maximalIntegralCurve Z p.1 p.2) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D := TauCeti.maximalIntegralCurveFlowDomain Z
  let F (p : M × ℝ) := maximalIntegralCurve Z p.1 p.2
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have op : IsOpen D := TauCeti.isOpen_maximalIntegralCurveFlowDomain h1
  have con : ContinuousOn F D :=
    (TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) smooth).continuousOn
  have piece : Measurable (D.piecewise F Prod.fst) :=
    con.measurable_piecewise continuous_fst.continuousOn op.measurableSet
  have eqn : D.piecewise F Prod.fst = F := by
    funext p
    by_cases hp : p ∈ D
    · rw [Set.piecewise_eq_of_mem D F Prod.fst hp]
    · rw [Set.piecewise_eq_of_notMem D F Prod.fst hp]
      exact (maximalIntegralCurve_eq_of_not_mem hp).symm
  rwa [eqn] at piece

/-- Under genuine partial-flow measure domination, all nonsurviving terminal
cutoff mass is bounded by the spacetime integral of its actual directional
cutoff cost. Neither side requires a separately assumed integrability bound. -/
theorem maximal_backward_cutoff_mass_loss
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (η : M → ℝ) (sη : ContMDiff I 𝓘(ℝ) ∞ η) (compact : HasCompactSupport η)
    (μ : Measure M) [SFinite μ] (ν : ℝ → Measure M) {a : ℝ} (ha : a ≤ 0)
    (transport : ∀ r ∈ Icc a 0,
      Measure.map (fun x => maximalIntegralCurve Z x r)
        (μ.restrict {x | r ∈ maximalIntegralCurveInterval Z x}) ≤ ν r) :
    (∫⁻ x in {x | a ∉ maximalIntegralCurveInterval Z x}, ENNReal.ofReal |η x| ∂μ) ≤
      ∫⁻ r in Icc a 0, ∫⁻ y, ENNReal.ofReal |mvfderiv I η y (Z y)| ∂ν r := by
  classical
  let c (y : M) := ENNReal.ofReal |mvfderiv I η y (Z y)|
  let J (x : M) := maximalIntegralCurveInterval Z x
  let alive (r : ℝ) := {x | r ∈ J x}
  let G (r : ℝ) (x : M) := (J x).indicator
    (fun q => c (maximalIntegralCurve Z x q)) r
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have op := TauCeti.isOpen_maximalIntegralCurveFlowDomain h1
  have aliveMeas (r : ℝ) : MeasurableSet (alive r) :=
    (op.preimage (continuous_id.prodMk continuous_const)).measurableSet
  have badMeas : MeasurableSet {x | a ∉ J x} := (aliveMeas a).compl
  have mF := measurable_maximal_characteristic Z smooth
  have mc : Measurable c :=
    (show Continuous (fun y => mvfderiv I η y (Z y)) from
      (show ContMDiff I 𝓘(ℝ) ∞ (fun y => mvfderiv I η y (Z y)) from
        fun y => mvfderiv_apply_contMDiffAt_of_section sη.contMDiffAt
          smooth.contMDiffAt).continuous).abs.measurable.ennreal_ofReal
  have mG : Measurable (uncurry G) := by
    have dom : MeasurableSet {p : ℝ × M | p.1 ∈ J p.2} :=
      (op.preimage continuous_swap).measurableSet
    exact (mc.comp (mF.comp measurable_swap)).indicator dom
  have push (r : ℝ) (hr : r ∈ Icc a 0) :
      (∫⁻ x, G r x ∂μ) ≤ ∫⁻ y, c y ∂ν r := by
    have mt : Measurable (fun x => maximalIntegralCurve Z x r) :=
      mF.comp (measurable_id.prodMk measurable_const)
    change (∫⁻ x, (alive r).indicator (fun x => c (maximalIntegralCurve Z x r)) x ∂μ) ≤ _
    rw [lintegral_indicator (aliveMeas r), ← lintegral_map mc mt]
    exact lintegral_mono' (transport r hr) le_rfl
  calc
    (∫⁻ x in {x | a ∉ J x}, ENNReal.ofReal |η x| ∂μ) ≤
        ∫⁻ x in {x | a ∉ J x}, (∫⁻ r in Icc a 0, G r x) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem badMeas] with x hx
      exact maximal_backward_cutoff_loss_le_lintegral Z smooth η sη compact x ha hx
    _ ≤ ∫⁻ x, (∫⁻ r in Icc a 0, G r x) ∂μ :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ r in Icc a 0, ∫⁻ x, G r x ∂μ :=
      (lintegral_lintegral_swap (mG.aemeasurable (μ := (volume.restrict (Icc a 0)).prod μ))).symm
    _ ≤ ∫⁻ r in Icc a 0, ∫⁻ y, c y ∂ν r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact push r hr

end RicciFlow.VolumeDichotomy
