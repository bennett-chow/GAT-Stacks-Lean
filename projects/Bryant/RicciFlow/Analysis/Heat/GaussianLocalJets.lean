/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.GaussianJetLimit
import RicciFlow.Analysis.Integration.CompactSpatialSetIntegral
import RicciFlow.Analysis.Integration.GaussianBound

/-!
# Finite spatial jets of Gaussian averages localized to a compact set

The actual amplitude only needs regularity on the compact integration set.
Derivatives are taken before any rescaling. Gaussian mass then controls their
norms with no derivative loss and uniformly for every positive time gap.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace DifferentialGeometry.Analysis
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact compact-set integral representation of the existing normalized
Gaussian average applied to an indicated input. -/
theorem gaussianSpatialAverage_indicator_eq_setIntegral
    {L : Set V} (hL : MeasurableSet L) {h : ℝ} (hh : 0 < h) (f : V → ℝ) :
    gaussianSpatialAverage h (L.indicator f) =
      (4 * Real.pi * h) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        ∫ v in L, Real.exp (-‖v‖ ^ 2 / (4 * h)) * f v := by
  simp only [gaussianSpatialAverage, ne_of_gt hh, ite_false]
  have heq : (fun v : V => Real.exp (-‖v‖ ^ 2 / (4 * h)) * L.indicator f v) =
      L.indicator (fun v => Real.exp (-‖v‖ ^ 2 / (4 * h)) * f v) := by
    funext v
    exact (Set.indicator_mul_right L (fun z => Real.exp (-‖z‖ ^ 2 / (4 * h))) f).symm
  rw [heq, integral_indicator hL]

/-- Finite spatial regularity and exact jets of the localized actual Gaussian
average, with no regularity required outside the compact integration set. -/
theorem gaussianSpatialAverage_indicator_contDiffOn_and_jets
    {L : Set V} (hL : IsCompact L) {U : Set E} (hU : IsOpen U)
    {m : ℕ} (f : E → V → ℝ)
    (hf : ∀ v ∈ L, ContDiffOn ℝ m (fun x => f x v) U)
    (hjets : ∀ q ≤ m, ContinuousOn
      (fun z : E × V => iteratedFDeriv ℝ q (fun x => f x z.2) z.1) (U ×ˢ L))
    {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ m (fun x => gaussianSpatialAverage h (L.indicator (f x))) U ∧
      ∀ q ≤ m, ∀ x ∈ U,
        IntegrableOn (fun v => Real.exp (-‖v‖ ^ 2 / (4 * h)) •
          iteratedFDeriv ℝ q (fun y => f y v) x) L ∧
        iteratedFDeriv ℝ q (fun x => gaussianSpatialAverage h (L.indicator (f x))) x =
          (4 * Real.pi * h) ^ (-(Module.finrank ℝ V : ℝ) / 2) •
            ∫ v in L, Real.exp (-‖v‖ ^ 2 / (4 * h)) •
              iteratedFDeriv ℝ q (fun y => f y v) x := by
  let w (v : V) := Real.exp (-‖v‖ ^ 2 / (4 * h))
  have hw : Continuous w := by fun_prop
  have hder (q : ℕ) (hq : q ≤ m) (x : E) (hx : x ∈ U) (v : V) (hv : v ∈ L) :
      iteratedFDeriv ℝ q (fun y => w v * f y v) x =
        w v • iteratedFDeriv ℝ q (fun y => f y v) x := by
    have hc := ((hf v hv).contDiffAt (hU.mem_nhds hx)).of_le
      (show (q : WithTop ℕ∞) ≤ m by exact_mod_cast hq)
    simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' hc (a := w v)
  have hjw (q : ℕ) (hq : q ≤ m) : ContinuousOn
      (fun z : E × V => iteratedFDeriv ℝ q (fun x => w z.2 * f x z.2) z.1) (U ×ˢ L) := by
    apply ((hw.comp continuous_snd).continuousOn.smul (hjets q hq)).congr
    intro z hz
    exact hder q hq z.1 hz.1 z.2 hz.2
  have hr := DifferentialGeometry.Integral.Measure.contDiffOn_setIntegral_and_jets
    (μ := volume) hL hU
    (fun x v => w v * f x v) (fun v hv => contDiffOn_const.mul (hf v hv)) hjw
  have heq : (fun x => gaussianSpatialAverage h (L.indicator (f x))) =
      (fun x => (4 * Real.pi * h) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        ∫ v in L, w v * f x v) := by
    funext x
    exact gaussianSpatialAverage_indicator_eq_setIntegral hL.measurableSet hh (f x)
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact contDiffOn_const.mul hr.1
  · intro q hq x hx
    have hloc : (fun v => iteratedFDeriv ℝ q (fun y => w v * f y v) x)
        =ᵐ[volume.restrict L] (fun v => w v • iteratedFDeriv ℝ q (fun y => f y v) x) :=
      (ae_restrict_mem hL.measurableSet).mono (fun v hv => hder q hq x hx v hv)
    refine ⟨((hr.2 q hq x hx).1.congr hloc), ?_⟩
    rw [heq]
    change iteratedFDeriv ℝ q
      (fun y => (4 * Real.pi * h) ^ (-(Module.finrank ℝ V : ℝ) / 2) •
        ∫ v in L, w v * f y v) x = _
    rw [iteratedFDeriv_const_smul_apply'
      ((hr.1.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hq)), (hr.2 q hq x hx).2]
    congr 1
    exact integral_congr_ae hloc

/-- The Gaussian mass bounds each actual output jet by the corresponding
uniform input jet bound on the compact integration set, for every positive gap. -/
theorem norm_gaussianSpatialAverage_indicator_jet_le
    {L : Set V} (hL : IsCompact L) {U : Set E} (hU : IsOpen U)
    {m : ℕ} (f : E → V → ℝ)
    (hf : ∀ v ∈ L, ContDiffOn ℝ m (fun x => f x v) U)
    (hjets : ∀ q ≤ m, ContinuousOn
      (fun z : E × V => iteratedFDeriv ℝ q (fun x => f x z.2) z.1) (U ×ˢ L))
    {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : q ≤ m) {x : E} (hx : x ∈ U)
    {B : ℝ} (hBn : 0 ≤ B)
    (hB : ∀ v ∈ L, ‖iteratedFDeriv ℝ q (fun y => f y v) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ q (fun x => gaussianSpatialAverage h (L.indicator (f x))) x‖ ≤ B := by
  have hder := (gaussianSpatialAverage_indicator_contDiffOn_and_jets hL hU f hf hjets hh).2
    q hq x hx
  have hc : ContinuousOn (fun v => iteratedFDeriv ℝ q (fun y => f y v) x) L :=
    (hjets q hq).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hv => ⟨hx, hv⟩)
  have hg := GaussianFourier.integrableOn_rexp_smul_and_norm_setIntegral_le
    (b := (4 * h)⁻¹) (by positivity) hBn
    (hc.integrableOn_compact hL).aestronglyMeasurable
    ((ae_restrict_mem hL.measurableSet).mono hB)
  have hw (v : V) : Real.exp (-(4 * h)⁻¹ * ‖v‖ ^ 2) =
      Real.exp (-‖v‖ ^ 2 / (4 * h)) := by congr 1; ring
  have hm : Real.pi / (4 * h)⁻¹ = 4 * Real.pi * h := by rw [div_inv_eq_mul]; ring
  simp only [hw, hm] at hg
  rw [hder.2, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  calc
    _ ≤ (4 * Real.pi * h) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        ((4 * Real.pi * h) ^ ((Module.finrank ℝ V : ℝ) / 2) * B) :=
      mul_le_mul_of_nonneg_left hg.2 (Real.rpow_pos_of_pos (by positivity) _).le
    _ = B := by
      rw [← mul_assoc, ← Real.rpow_add (by positivity)]
      simp only [neg_div, neg_add_cancel, Real.rpow_zero, one_mul]

end DifferentialGeometry.Analysis
