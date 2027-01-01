/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicWindowHeatDilation
import RicciFlow.VolumeDichotomy.ClosedCharacteristicTwoPointGermTransfer

/-! # The original two-point kernel weight from actual comparison characteristic germs -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite-window native kernel law and the two native uniqueness
germs imply local constancy of the weighted ordinary kernel on arbitrary
original chart curves. No original kernel-scaling hypothesis is supplied. -/
theorem original_kernel_weight_locally_constant_from_native_comparison_germs {ε : ℕ → ℝ}
    (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    {a b : ℝ} (top : b ≤ 0)
    (times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (strict : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W₀ : Opens A.lim.Carrier) (W₁ : Opens B.lim.Carrier)
    (γ : ℝ → W₀) (η : ℝ → W₁) (W : ℝ)
    {U V J : Set ℝ} (openU : IsOpen U) (openV : IsOpen V)
    (openJ : IsOpen J) (connected : IsPreconnected J)
    (source : U ⊆ interior A.lim.times) (target : V ⊆ interior B.lim.times)
    (smoothγ : ContMDiffOn 𝓘(ℝ) (𝓡 A.lim.dim) 1 γ U)
    {s t : ℝ} (prior : s < t)
    (admissible : ∀ r ∈ J, 0 < r ∧ r * s ∈ U ∧ r * t ∈ V)
    (C D : (P.originalOpenPairs none).flow.RegularChart)
    (γ₀ : ℝ → C.Carrier) (η₀ : ℝ → D.Carrier) {r₀ : ℝ} (member : r₀ ∈ J) :
    let O := P.originalOpenPairs none
    let hO : O.times.OrdConnected := ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic)
    let φ₀ := closedWindowRegularChartLift top (times none) A.lim
    let φ₁ := closedWindowRegularChartLift top (times none) B.lim
    let f₀ (q : ℝ) (y : W₀) := -Real.log
      (pullFun φ₀ id (nonterminalDensity hO O.conjugate) (q,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    let f₁ (q : ℝ) (x : W₁) := -Real.log
      (pullFun φ₁ id (nonterminalDensity hO O.conjugate) (q,x.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    (∀ q ∈ U, HasMFDerivAt 𝓘(ℝ) (𝓡 A.lim.dim) γ q
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-gradientFun ((A.lim.metric q).restrictOpen W₀) (f₀ q) (γ q)))) →
    (∀ q ∈ V, HasMFDerivAt 𝓘(ℝ) (𝓡 B.lim.dim) η q
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-gradientFun ((B.lim.metric q).restrictOpen W₁) (f₁ q) (η q)))) →
    let k (r : ℝ) := D.chartValue (fun z => C.chartValue (O.flow.regularPartHeatKernel z)
      (r*s) (γ₀ (r*s))) (r*t) (η₀ (r*t))
    (∀ᶠ q in 𝓝 (r₀ * s), ∃ (hc : q ∈ C.times) (ha : q ∈ φ₀.times),
      C.toSpaceTime (γ₀ q, ⟨q, hc⟩) = φ₀.toSpaceTime ((γ q).val, ⟨q, ha⟩)) →
    (∀ᶠ q in 𝓝 (r₀ * t), ∃ (hd : q ∈ D.times) (hb : q ∈ φ₁.times),
      D.toSpaceTime (η₀ q, ⟨q, hd⟩) = φ₁.toSpaceTime ((η q).val, ⟨q, hb⟩)) →
    ∀ᶠ r in 𝓝 r₀, r^2*k r = r₀^2*k r₀ := by
  intro O hO φ₀ φ₁ f₀ f₁ velocity₀ velocity₁ k earlier pole
  let comparison (r : ℝ) := φ₁.chartValue
    (fun z => φ₀.chartValue (O.flow.regularPartHeatKernel z) (r*s) (γ (r*s)).val)
      (r*t) (η (r*t)).val
  have law : ∀ m ∈ J, ∀ n ∈ J, m^2*comparison m = n^2*comparison n :=
    P.original_window_kernel_dilation_on_native_characteristics vanish good dim full top
      times σ strict A B W₀ W₁ γ η W openU openV openJ connected source target smoothγ prior
      admissible velocity₀ velocity₁
  have same : k =ᶠ[𝓝 r₀] comparison :=
    closedRegularChart_two_point_kernel_germ_transfer O.flow C D φ₀ φ₁ γ₀ η₀
      (fun q => (γ q).val) (fun q => (η q).val) earlier pole
  filter_upwards [same, openJ.mem_nhds member] with r hr inside
  rw [hr, same.self_of_nhds]
  exact law r inside r₀ member

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
