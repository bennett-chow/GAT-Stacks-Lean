/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentPhysicalSolitonError
import RicciFlow.VolumeDichotomy.ClosedTangentSelfsimilarScales

/-! # The actual original-row tensor moment used in the dual budget

The existing nonnegative physical soliton-error theorem controls the
literal real moment as well. No new integrability or kernel hypothesis is
introduced by this conversion.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

private theorem nonnegative_iterated_integral_le_lintegral
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : A → Measure B) (f : A → B → ℝ) (hf : ∀ t x, 0 ≤ f t x) :
    ENNReal.ofReal (∫ t, ∫ x, f t x ∂ν t ∂μ) ≤ ∫⁻ t, ∫⁻ x, ENNReal.ofReal (f t x) ∂ν t ∂μ := by
  have outer := enorm_integral_le_lintegral_enorm (μ := μ) (fun t => ∫ x, f t x ∂ν t)
  rw [Real.enorm_eq_ofReal (integral_nonneg (fun t => integral_nonneg (hf t)))] at outer
  apply outer.trans
  apply lintegral_mono
  intro t
  have inner := enorm_integral_le_lintegral_enorm (μ := ν t) (f t)
  have he : (fun x => ‖f t x‖ₑ) = fun x => ENNReal.ofReal (f t x) :=
    funext fun x => Real.enorm_eq_ofReal (hf t x)
  rwa [he] at inner

universe u
namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The real same-pole tensor-defect moment tends to zero on every fixed
closed negative band, directly from the already proved original-row
nonnegative physical error theorem. -/
theorem scalar_dual_tensor_energy_tendsto_zero {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {c d : ℝ} (hcd : c ≤ d) (hd : d < 0) :
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let ν i t := conjugateKernelMeasure (P.metric i) (K i) 0 (P.pole i) t
    Tendsto (fun i => ∫ t in c..d, ∫ x,
      kernelSolitonDefectSq (P.metric i) (K i) t 0 (P.pole i) x ∂ν i t) atTop (𝓝 0) := by
  intro K ν
  let F (i : ℕ) (t : ℝ) (x : N) := kernelSolitonDefectSq (P.metric i) (K i) t 0 (P.pole i) x
  let D (i : ℕ) := ∫ t in c..d, ∫ x, F i t x ∂ν i t
  have hnn (i : ℕ) : 0 ≤ D i := intervalIntegral.integral_nonneg_of_forall hcd
    (fun t => integral_nonneg (fun x => kernelSolitonDefectSq_nonneg _ _ _ _ _ _))
  have hLin : Tendsto (fun i => ∫⁻ t in Icc c d, ∫⁻ x, ENNReal.ofReal (F i t x) ∂ν i t)
      atTop (𝓝 0) :=
    (P.tangent_rows_soliton_error_on_negative_band hε (l := c) hd hgood).1
  have hdom (i : ℕ) : ENNReal.ofReal (D i) ≤
      ∫⁻ t in Icc c d, ∫⁻ x, ENNReal.ofReal (F i t x) ∂ν i t := by
    dsimp only [D]
    rw [intervalIntegral.integral_of_le hcd,← integral_Icc_eq_integral_Ioc]
    exact nonnegative_iterated_integral_le_lintegral _ _ _
      (fun _ _ => kernelSolitonDefectSq_nonneg _ _ _ _ _ _)
  have hreal : Tendsto (fun i => ENNReal.ofReal (D i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLin
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall hdom)
  have hh := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))).comp hreal
  have heq : (ENNReal.toReal ∘ fun i => ENNReal.ofReal (D i)) = D := by
    funext i
    exact ENNReal.toReal_ofReal (hnn i)
  rw [heq] at hh
  simpa only [ENNReal.toReal_zero] using hh

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
