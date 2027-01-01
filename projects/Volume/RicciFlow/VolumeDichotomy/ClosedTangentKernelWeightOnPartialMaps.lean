/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentClosedSlabKernelScaling
import RicciFlow.VolumeDichotomy.ClosedSurvivingCharacteristicOnSlab

/-! # The ordinary kernel weight of the two actual partial soliton maps -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Geometry RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1000000 in
-- The two maximal flows take values in different dependent tangent bundles.
/-- The actual forward endpoint maps of the two prescribed smooth suspensions
scale the ordinary kernel by the inverse square of the common time ratio on
their surviving domains. The same source and target points occur on both sides. -/
theorem tangent_ordinary_kernel_weight_on_two_maximal_characteristics {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W₀ : Opens A.lim.Carrier) (W₁ : Opens B.lim.Carrier)
    {s t κ : ℝ} (prior : s < t) (neg : t < 0) (pos : 0 < κ) (upper : κ ≤ 1)
    (src : Icc s (κ * s) ⊆ interior A.lim.times) (dst : Icc t (κ * t) ⊆ interior B.lim.times)
    (y : W₀) (x : W₁) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI R.conjugate
    let f₀ (q : ℝ) (y : W₀) := -Real.log (pullFun A.lim id v (q,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q))
    let f₁ (q : ℝ) (x : W₁) := -Real.log (pullFun B.lim id v (q,x.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q))
    let I₀ := 𝓘(ℝ).prod (𝓡 A.lim.dim)
    let I₁ := 𝓘(ℝ).prod (𝓡 B.lim.dim)
    ∀ (Z : (p : ℝ × W₀) → TangentSpace I₀ p) (H : (p : ℝ × W₁) → TangentSpace I₁ p),
      ContMDiff I₀ I₀.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I₀ (ℝ × W₀))) →
      ContMDiff I₁ I₁.tangent ∞ (fun p => (⟨p, H p⟩ : TangentBundle I₁ (ℝ × W₁))) →
      (∀ p, (Z p).1 = 1) → (∀ p, (H p).1 = 1) →
      (∀ q ∈ Ioo s (κ * s), ∀ z, (Z (q,z)).2 =
        -gradientFun ((A.lim.metric q).restrictOpen W₀) (f₀ q) z) →
      (∀ q ∈ Ioo t (κ * t), ∀ z, (H (q,z)).2 =
        -gradientFun ((B.lim.metric q).restrictOpen W₁) (f₁ q) z) →
      κ*s-s ∈ maximalIntegralCurveInterval Z (s,y) →
      κ*t-t ∈ maximalIntegralCurveInterval H (t,x) →
      let γ := maximalIntegralCurve Z (s,y)
      let η := maximalIntegralCurve H (t,x)
      κ^2 * B.lim.chartValue (fun z => A.lim.chartValue (R.flow.regularPartHeatKernel z)
        (κ * s) (γ (κ*s-s)).2.val) (κ * t) (η (κ*t-t)).2.val =
      B.lim.chartValue (fun z => A.lim.chartValue (R.flow.regularPartHeatKernel z)
        s y.val) t x.val := by
  intro R hI v f₀ f₁ I₀ I₁ Z H smZ smH clockZ clockH velZ velH survZ survH γ η
  let c (q : ℝ) := (γ (q-s)).2
  let e (q : ℝ) := (η (q-t)).2
  obtain ⟨startY,flowY⟩ := closedPhysicalTrajectory_on_surviving_slab Z smZ clockZ s (κ * s) y survZ
  obtain ⟨startX,flowX⟩ := closedPhysicalTrajectory_on_surviving_slab H smH clockH t (κ * t) x survH
  have law := P.tangent_ordinary_kernel_on_closed_characteristic_slabs hε good dim hb htimes σ hσ
    A B W₀ W₁ c e prior neg pos upper src dst (fun q hq => (flowY q hq).1.of_le (by simp))
    (fun q hq => (flowX q hq).1.continuousAt.continuousWithinAt)
    (fun q hq => by
      have hd := (flowY q (Ioo_subset_Icc_self hq)).2
      rw [velZ q hq] at hd
      exact hd)
    (fun q hq => by
      have hd := (flowX q (Ioo_subset_Icc_self hq)).2
      rw [velH q hq] at hd
      exact hd)
  change c s = y at startY
  change e t = x at startX
  simpa only [one_mul,startY,startX] using law

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
