/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactSpatialSetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual parameter derivatives of compact interval and rectangle integrals

Only the parameter variable is differentiated. The interval variables need joint
continuity of the actual parameter jets, with no interval-variable derivative.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem intervalIntegral_eq_closed (f : ℝ → F) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, f x) = ∫ x in Icc a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- Finite parameter smoothness and joint continuity of the actual parameter jets
produce the same regularity and the exact derivatives of a compact interval integral. -/
theorem contDiffOn_intervalIntegral_and_jets
    {a b : ℝ} (hab : a ≤ b) {U : Set E} (hU : IsOpen U)
    {m : ℕ} (f : E → ℝ → F)
    (hf : ∀ v ∈ Icc a b, ContDiffOn ℝ m (fun x => f x v) U)
    (hjets : ∀ q ≤ m, ContinuousOn
      (fun z : E × ℝ => iteratedFDeriv ℝ q (fun x => f x z.2) z.1) (U ×ˢ Icc a b)) :
    ContDiffOn ℝ m (fun x => ∫ v in a..b, f x v) U ∧
      ∀ q ≤ m, ∀ x ∈ U,
        IntervalIntegrable (fun v => iteratedFDeriv ℝ q (fun y => f y v) x) volume a b ∧
        iteratedFDeriv ℝ q (fun x => ∫ v in a..b, f x v) x =
          ∫ v in a..b, iteratedFDeriv ℝ q (fun y => f y v) x := by
  have hh := contDiffOn_setIntegral_and_jets (μ := volume) isCompact_Icc hU f hf hjets
  have he : (fun x => ∫ v in a..b, f x v) = (fun x => ∫ v in Icc a b, f x v) :=
    funext (fun x => intervalIntegral_eq_closed (f x) hab)
  rw [he]
  refine ⟨hh.1, ?_⟩
  intro q hq x hx
  have hc : ContinuousOn (fun v => iteratedFDeriv ℝ q (fun y => f y v) x) (Icc a b) :=
    (hjets q hq).comp (continuousOn_const.prodMk continuousOn_id) (fun _ hv => ⟨hx, hv⟩)
  exact ⟨hc.intervalIntegrable_of_Icc hab,
    (hh.2 q hq x hx).2.trans (intervalIntegral_eq_closed _ hab).symm⟩

omit [CompleteSpace F] in
private theorem rectangleIntegral_eq_closed (f : ℝ × ℝ → F)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : IntegrableOn f (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f (x, y)) = ∫ z in Icc a b ×ˢ Icc c d, f z := by
  simp_rw [intervalIntegral_eq_closed _ hcd]
  rw [intervalIntegral_eq_closed _ hab]
  have hi : IntegrableOn f (Icc a b ×ˢ Icc c d) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hf
  simpa only [← Measure.volume_eq_prod] using (setIntegral_prod f hi).symm

/-- The same finite-order parameter interchange holds for the actual iterated
rectangle integral; Fubini and genuine integrability are established from the jets. -/
theorem contDiffOn_rectangleIntegral_and_jets
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {U : Set E} (hU : IsOpen U)
    {m : ℕ} (f : E → ℝ × ℝ → F)
    (hf : ∀ v ∈ Icc a b ×ˢ Icc c d, ContDiffOn ℝ m (fun x => f x v) U)
    (hjets : ∀ q ≤ m, ContinuousOn
      (fun z : E × (ℝ × ℝ) => iteratedFDeriv ℝ q (fun x => f x z.2) z.1)
      (U ×ˢ (Icc a b ×ˢ Icc c d))) :
    ContDiffOn ℝ m (fun p => ∫ x in a..b, ∫ y in c..d, f p (x, y)) U ∧
      ∀ q ≤ m, ∀ p ∈ U,
        IntegrableOn (fun z => iteratedFDeriv ℝ q (fun x => f x z) p)
          (Icc a b ×ˢ Icc c d) ∧
        iteratedFDeriv ℝ q (fun p => ∫ x in a..b, ∫ y in c..d, f p (x, y)) p =
          ∫ x in a..b, ∫ y in c..d, iteratedFDeriv ℝ q (fun p => f p (x, y)) p := by
  let K := Icc a b ×ˢ Icc c d
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hh := contDiffOn_setIntegral_and_jets (μ := volume) hK hU f hf hjets
  have hcont : ContinuousOn (Function.uncurry f) (U ×ˢ K) := by
    simpa only [Function.comp_def, Function.uncurry_def, K,
      ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F
        (fun i => Fin.elim0 i)).continuous.comp_continuousOn (hjets 0 (Nat.zero_le m))
  have he (p : E) (hp : p ∈ U) :
      (∫ x in a..b, ∫ y in c..d, f p (x, y)) = ∫ z in K, f p z := by
    apply rectangleIntegral_eq_closed _ hab hcd
    exact ((hcont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun z hz => ⟨hp, hz⟩))).integrableOn_compact hK
  refine ⟨hh.1.congr (fun p hp => he p hp), ?_⟩
  intro q hq p hp
  have hev : (fun p => ∫ x in a..b, ∫ y in c..d, f p (x, y)) =ᶠ[𝓝 p]
      (fun p => ∫ z in K, f p z) := by
    filter_upwards [hU.mem_nhds hp] with p hp
    exact he p hp
  refine ⟨(hh.2 q hq p hp).1, ?_⟩
  rw [(hev.iteratedFDeriv ℝ q).eq_of_nhds, (hh.2 q hq p hp).2]
  exact (rectangleIntegral_eq_closed _ hab hcd (hh.2 q hq p hp).1).symm

end DifferentialGeometry.Integral.Measure
