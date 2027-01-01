/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalFiniteWindowAtlas
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNativeSmoothCurves
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalLocalKernelDilation

/-! # Actual ordinary two-point heat dilation at arbitrary original chart germs -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual ordinary kernel weight is locally constant on two arbitrary
original native characteristic germs at original smooth points. The common
finite-window charts, their smooth coordinate curves and both spacetime
uniqueness germs are constructed in the proof; none is a caller hypothesis. -/
theorem original_native_kernel_weight_locally_constant_at_smooth_pair {ε : ℕ → ℝ}
    (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (C₀ C₁ : (Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))).flow.RegularChart)
    (U₀ : Opens C₀.Carrier) (U₁ : Opens C₁.Carrier)
    (γ : ℝ → U₀) (η : ℝ → U₁) (W : ℝ)
    {s t ρ : ℝ} (prior : s < t) (positive : 0 < ρ)
    (at₀ : ρ * s ∈ interior C₀.times) (at₁ : ρ * t ∈ interior C₁.times)
    (smooth₀ : C₀.toSpaceTime ((γ (ρ * s)).val, ⟨_, interior_subset at₀⟩) ∈
      P.originalOpenSmoothLocus full conc)
    (smooth₁ : C₁.toSpaceTime ((η (ρ * t)).val, ⟨_, interior_subset at₁⟩) ∈
      P.originalOpenSmoothLocus full conc) :
    let O := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : O.times.OrdConnected :=
      (show O.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let f₀ (q : ℝ) (y : U₀) := -Real.log
      (pullFun C₀ id (nonterminalDensity ord O.conjugate) (q, y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    let f₁ (q : ℝ) (y : U₁) := -Real.log
      (pullFun C₁ id (nonterminalDensity ord O.conjugate) (q, y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    (∀ᶠ q in 𝓝 (ρ * s), HasMFDerivAt 𝓘(ℝ) (𝓡 C₀.dim) γ q
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-gradientFun ((C₀.metric q).restrictOpen U₀) (f₀ q) (γ q)))) →
    (∀ᶠ q in 𝓝 (ρ * t), HasMFDerivAt 𝓘(ℝ) (𝓡 C₁.dim) η q
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-gradientFun ((C₁.metric q).restrictOpen U₁) (f₁ q) (η q)))) →
    let k (r : ℝ) := C₁.chartValue (fun z => C₀.chartValue (O.flow.regularPartHeatKernel z)
      (r*s) (γ (r*s)).val) (r*t) (η (r*t)).val
    ∀ᶠ r in 𝓝 ρ, r^2*k r = ρ^2*k ρ := by
  intro O ord f₀ f₁ velocity₀ velocity₁ k
  let u := ρ*s
  let v := ρ*t
  let z₀ := C₀.toSpaceTime ((γ u).val, ⟨u, interior_subset at₀⟩)
  let z₁ := C₁.toSpaceTime ((η v).val, ⟨v, interior_subset at₁⟩)
  have lag : u < v := mul_lt_mul_of_pos_left prior positive
  have negative : v < 0 := (C₁.times_subset (interior_subset at₁)).1
  let a := u-1
  let b := v/2
  have hab : a < b := by dsimp only [a, b]; linarith
  have top : b ≤ 0 := by dsimp only [b]; linarith
  have inside₀ : u ∈ Ioo a b := by dsimp only [a, b]; constructor <;> linarith
  have inside₁ : v ∈ Ioo a b := by dsimp only [a, b]; constructor <;> linarith
  obtain ⟨κ, monoκ, times, σ, monoσ, ι, count, charts, cover, _, _, _, _⟩ :=
    P.exists_direct_window_atlas_through_original_smooth_points full conc hab top
  let D := P.subsequence κ monoκ.tendsto_atTop
  obtain ⟨i₀, y₀, ht₀, hit₀⟩ := cover z₀ inside₀ smooth₀
  obtain ⟨i₁, y₁, ht₁, hit₁⟩ := cover z₁ inside₁ smooth₁
  let A := charts i₀
  let B := charts i₁
  let φ₀ := closedWindowRegularChartLift (Q := Q) top (times none) A.lim
  let φ₁ := closedWindowRegularChartLift (Q := Q) top (times none) B.lim
  let V₀ : Opens A.lim.Carrier := ⊤
  let V₁ : Opens B.lim.Carrier := ⊤
  let x₀ : V₀ := ⟨y₀, mem_univ _⟩
  let x₁ : V₁ := ⟨y₁, mem_univ _⟩
  have past : O.times ⊆ Iio (0 : ℝ) := fun _ ht => ht.1
  obtain ⟨a₀, b₀, γ₀, start₀, window₀, smoothγ₀, initial₀, ode₀⟩ :=
    closedNativeChart_exists_smooth_calibrated_characteristic O ord past
      (Module.finrank ℝ E) W φ₀ V₀ u ht₀ x₀
  obtain ⟨a₁, b₁, η₁, start₁, window₁, _, initial₁, ode₁⟩ :=
    closedNativeChart_exists_smooth_calibrated_characteristic O ord past
      (Module.finrank ℝ E) W φ₁ V₁ v ht₁ x₁
  have meet₀ : C₀.toSpaceTime ((γ u).val, ⟨u, interior_subset at₀⟩) =
      φ₀.toSpaceTime ((γ₀ u).val, ⟨u, interior_subset ht₀⟩) := by
    rw [initial₀]
    exact hit₀.symm
  have meet₁ : C₁.toSpaceTime ((η v).val, ⟨v, interior_subset at₁⟩) =
      φ₁.toSpaceTime ((η₁ v).val, ⟨v, interior_subset ht₁⟩) := by
    rw [initial₁]
    exact hit₁.symm
  have cO : O.flow.IsHConcentrated
      (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)) :=
    IsHConcentrated.restrict Q.flow conc inter_subset_right
  have germ₀ := closedNativeChart_calibrated_characteristic_germs_agree O ord cO past
    (Module.finrank ℝ E) W C₀ φ₀ U₀ V₀ at₀ ht₀ γ γ₀ meet₀ velocity₀
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds start₀) (fun q hq => ode₀ q hq))
  have germ₁ := closedNativeChart_calibrated_characteristic_germs_agree O ord cO past
    (Module.finrank ℝ E) W C₁ φ₁ U₁ V₁ at₁ ht₁ η η₁ meet₁ velocity₁
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds start₁) (fun q hq => ode₁ q hq))
  have source : Tendsto (fun r : ℝ => r*s) (𝓝 ρ) (𝓝 u) :=
    (continuous_id.mul_const s).continuousAt
  have target : Tendsto (fun r : ℝ => r*t) (𝓝 ρ) (𝓝 v) :=
    (continuous_id.mul_const t).continuousAt
  have near : {r : ℝ | 0 < r ∧ r*s ∈ Ioo a₀ b₀ ∧ r*t ∈ Ioo a₁ b₁} ∈ 𝓝 ρ := by
    filter_upwards [Ioi_mem_nhds positive, source.eventually (isOpen_Ioo.mem_nhds start₀),
      target.eventually (isOpen_Ioo.mem_nhds start₁)] with r hp hs ht
    exact ⟨hp, hs, ht⟩
  obtain ⟨l, r, center, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  have goodD : ∀ᶠ i in atTop, D.rowAlmostSelfsimilar i 0 (D.pole i) (ε (κ i)) 1 := by
    filter_upwards [monoκ.tendsto_atTop.eventually good] with i hi
    simpa only [D, subsequence, rowAlmostSelfsimilar] using hi
  exact D.original_kernel_weight_locally_constant_from_native_comparison_germs
    (vanish.comp monoκ.tendsto_atTop) goodD dim full top times σ monoσ A B V₀ V₁ γ₀ η₁ W
    isOpen_Ioo isOpen_Ioo isOpen_Ioo isPreconnected_Ioo window₀ window₁
    (smoothγ₀.of_le (by simp)) prior (fun q hq => sub hq) C₀ C₁
    (fun q => (γ q).val) (fun q => (η q).val) center ode₀ ode₁ germ₀ germ₁

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
