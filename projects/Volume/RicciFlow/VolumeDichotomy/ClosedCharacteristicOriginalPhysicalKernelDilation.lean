/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalNativeKernelLocal

/-! # Ordinary two-point heat dilation through arbitrary original chart changes -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- A path has the actual calibrated physical velocity in one native chart
near the specified clock. The chart may change at every clock. -/
def HasOriginalNativeCharacteristicAt {I : Set ℝ} (R : MetricFlowPair.{u} I)
    (ord : R.times.OrdConnected) (n : ℕ) (W : ℝ)
    (c : ℝ → R.flow.SpaceTime) (q : ℝ) : Prop :=
  ∃ (φ : R.flow.RegularChart) (V : Opens φ.Carrier) (γ : ℝ → V)
    (_ : q ∈ interior φ.times),
    let f (t : ℝ) (y : V) := -Real.log
      (pullFun φ id (nonterminalDensity ord R.conjugate) (t,y.val)) -
      (n : ℝ)/2 * Real.log (4*Real.pi*(0-t)) - W
    (∀ᶠ t in 𝓝 q, HasMFDerivAt 𝓘(ℝ) (𝓡 φ.dim) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-gradientFun ((φ.metric t).restrictOpen V) (f t) (γ t)))) ∧
    (∀ᶠ t in 𝓝 q, ∃ ht : t ∈ interior φ.times,
      c t = φ.toSpaceTime ((γ t).val,⟨t,interior_subset ht⟩))

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

local notation "S₀" => Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))

/-- The actual original ordinary kernel weight is locally constant along
two original physical characteristics. Both poles use the same scale. -/
theorem original_physical_kernel_weight_locally_constant {ε : ℕ → ℝ}
    (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (W : ℝ) (c d : ℝ → (S₀).flow.SpaceTime)
    {s t ρ : ℝ} (prior : s < t) (positive : 0 < ρ)
    (smooth₀ : c (ρ * s) ∈ P.originalOpenSmoothLocus full conc)
    (smooth₁ : d (ρ * t) ∈ P.originalOpenSmoothLocus full conc)
    (native₀ : HasOriginalNativeCharacteristicAt S₀
      ((show (S₀).times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio)
      (Module.finrank ℝ E) W c (ρ * s))
    (native₁ : HasOriginalNativeCharacteristicAt S₀
      ((show (S₀).times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio)
      (Module.finrank ℝ E) W d (ρ * t)) :
    ∀ᶠ r in 𝓝 ρ,
      r^2 * (S₀).flow.regularPartHeatKernel (d (r * t)) (c (r * s)) =
      ρ^2 * (S₀).flow.regularPartHeatKernel (d (ρ * t)) (c (ρ * s)) := by
  obtain ⟨C₀,V₀,γ,at₀,velocity₀,rep₀⟩ := native₀
  obtain ⟨C₁,V₁,η,at₁,velocity₁,rep₁⟩ := native₁
  have base₀ : c (ρ * s) = C₀.toSpaceTime ((γ (ρ * s)).val,⟨_,interior_subset at₀⟩) :=
    rep₀.self_of_nhds.choose_spec
  have base₁ : d (ρ * t) = C₁.toSpaceTime ((η (ρ * t)).val,⟨_,interior_subset at₁⟩) :=
    rep₁.self_of_nhds.choose_spec
  have localLaw := P.original_native_kernel_weight_locally_constant_at_smooth_pair
    vanish good dim full conc C₀ C₁ V₀ V₁ γ η W prior positive at₀ at₁
    (base₀ ▸ smooth₀) (base₁ ▸ smooth₁) velocity₀ velocity₁
  have earlier : ∀ᶠ r in 𝓝 ρ, ∃ ht : r * s ∈ interior C₀.times,
      c (r * s) = C₀.toSpaceTime ((γ (r * s)).val,⟨_,interior_subset ht⟩) :=
    (continuous_id.mul_const s).continuousAt.eventually rep₀
  have later : ∀ᶠ r in 𝓝 ρ, ∃ ht : r * t ∈ interior C₁.times,
      d (r * t) = C₁.toSpaceTime ((η (r * t)).val,⟨_,interior_subset ht⟩) :=
    (continuous_id.mul_const t).continuousAt.eventually rep₁
  filter_upwards [localLaw,earlier,later] with r law first second
  obtain ⟨hs,es⟩ := first
  obtain ⟨ht,et⟩ := second
  simp only [RegularChart.chartValue,dite_eq_left (interior_subset hs),
    dite_eq_left (interior_subset ht),dite_eq_left (interior_subset at₀),
    dite_eq_left (interior_subset at₁)] at law
  simpa only [es,et,base₀,base₁] using law

/-- Gluing the actual local comparisons along a connected common lifetime
allows arbitrary original chart changes on both characteristics. The outer
argument is always the later terminal pole. -/
theorem original_physical_two_point_heat_dilation_on_connected_scales {ε : ℕ → ℝ}
    (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (W : ℝ) (c d : ℝ → (S₀).flow.SpaceTime)
    {s t : ℝ} (prior : s < t) {J : Set ℝ} (connected : IsPreconnected J)
    (positive : ∀ r ∈ J, 0 < r)
    (smooth₀ : ∀ r ∈ J, c (r * s) ∈ P.originalOpenSmoothLocus full conc)
    (smooth₁ : ∀ r ∈ J, d (r * t) ∈ P.originalOpenSmoothLocus full conc)
    (native₀ : ∀ r ∈ J, HasOriginalNativeCharacteristicAt S₀
      ((show (S₀).times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio)
      (Module.finrank ℝ E) W c (r * s))
    (native₁ : ∀ r ∈ J, HasOriginalNativeCharacteristicAt S₀
      ((show (S₀).times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio)
      (Module.finrank ℝ E) W d (r * t))
    {r v : ℝ} (hr : r ∈ J) (hv : v ∈ J) :
    r^2 * (S₀).flow.regularPartHeatKernel (d (r * t)) (c (r * s)) =
    v^2 * (S₀).flow.regularPartHeatKernel (d (v*t)) (c (v*s)) := by
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp connected
  let f (r : ℝ) := r^2 * (S₀).flow.regularPartHeatKernel
    (d (r * t)) (c (r * s))
  have lc : IsLocallyConstant (fun r : J => f r.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro q
    exact continuous_subtype_val.continuousAt (x := q)
      (P.original_physical_kernel_weight_locally_constant vanish good dim full conc W c d
        prior (positive q q.2) (smooth₀ q q.2) (smooth₁ q q.2)
        (native₀ q q.2) (native₁ q q.2))
  exact lc.apply_eq_of_preconnectedSpace ⟨r,hr⟩ ⟨v,hv⟩

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
