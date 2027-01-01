/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofC
import RicciFlow.Bamler.Structure.Box211NashBasedCore
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDerived

/-! # Theorem 15.50 (v) line children: measurability of the heat kernel on a slice

Bamler III, arXiv:2009.03243v2, proof of Theorem 15.50 (v). The heat kernel part of the
measurability children `Thm1550LineDeltaMeasurableStatement` (`Thm1550LineChildrenProofC.lean`)
and `Thm1550LineSliceIntegrandMeasurableStatement` (`Thm1550LineChildrenProofB.lean`) is proved
here:

* `elc1550F_measurable_regularPartHeatKernel`: at a time `s < 𝔱(x)` of an order-connected time
  set without minimum, `y ↦ K(x; (s, y))` is Borel measurable on the slice: the regular slice
  is open (`isOpen_regularSlice`), `K(x; ·)` is continuous on it (in every regular chart it is
  the continuous kernel density, `isChartDensityBefore_regularPartHeatKernel`, and the chart
  slice maps are open embeddings), and `K = 0` off it.

What remains are `Thm1550LineDeltaSliceMeasurableStatement` (measurability in the lag) and
`Thm1550LineCutWeightMeasurableStatement` (measurability of the cutoff weights on a slice).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The heat kernel `K(x; ·)` is measurable on a slice before `𝔱(x)`.** -/
theorem elc1550F_measurable_regularPartHeatKernel {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x : F.SpaceTime) (s : I)
    (hsx : (s : ℝ) < x.time) :
    Measurable (fun y : F.Slice s => F.regularPartHeatKernel x ⟨s, y⟩) := by
  classical
  have hU : IsOpen (regularSlice F s) := isOpen_regularSlice hI hIl s
  obtain ⟨s, hsI⟩ := s
  have hcont : ContinuousOn (fun y : F.Slice ⟨s, hsI⟩ => F.regularPartHeatKernel x ⟨⟨s, hsI⟩, y⟩)
      (regularSlice F ⟨s, hsI⟩) := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨φ, hφ, ⟨q, ⟨t', ht'⟩⟩, hq⟩ := hy
    have hts : t' = s := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hq
    subst hts
    have hacc : IsLeftAccumulationTime I t' := isLeftAccumulationTime_of_leftOpen hI hIl hsI
    have hemb := φ.isOpenEmbedding_slice_of_leftAccumulation ⟨t', ht'⟩ hacc
    have hyq : φ.slice ⟨t', ht'⟩ q = y := (φ.eq_slice_of_toSpaceTime_eq (t := ⟨_, ht'⟩) hq).2
    rw [← hyq, ← hemb.continuousAt_iff]
    have hsO : t' ∈ φ.openTimes := ⟨ht', hφ⟩
    exact ((isChartDensityBefore_regularPartHeatKernel hI hIl x φ t' hsO hsx).1).continuousAt
  have heq : (fun y : F.Slice ⟨s, hsI⟩ => F.regularPartHeatKernel x ⟨⟨s, hsI⟩, y⟩) =
      (regularSlice F ⟨s, hsI⟩).piecewise
        (fun y => F.regularPartHeatKernel x ⟨⟨s, hsI⟩, y⟩) (fun _ => 0) := by
    funext y
    by_cases hy : y ∈ regularSlice F ⟨s, hsI⟩
    · rw [Set.piecewise_eq_of_mem _ _ _ hy]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy]
      exact regularPartHeatKernel_of_not_mem fun h => hy h.1
  rw [heq]
  exact hcont.measurable_piecewise continuousOn_const hU.measurableSet

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (measurability in the lag, weight `1`).** With the hypotheses of
`Thm1550LineTruncDeltaLimitStatement`: for every `δ`, `σ ↦ elc1550TruncSlice 1 δ z σ` is a.e.
strongly measurable on `(τ/2, τ]`.

*Why true.* Cover `ℛ` by countably many regular charts (second countable) with a subordinate
partition of unity `χ_j`. In a chart the slice integral is `∫ χ_j G(K) K dg'_s`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`), with `K` jointly continuous on the chart
(`contMDiffOn_regularPartHeatKernel`) and the integrand bounded (`elc1550A_truncSlice_abs_le`),
so it is measurable in `s` (Tonelli); the countable sum is measurable. -/
def Thm1550LineDeltaSliceMeasurableStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ →
      ∀ z : R.flow.Slice t, (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
        ∀ δ : ℝ, AEStronglyMeasurable (fun σ => elc1550TruncSlice R.flow
          (Module.finrank ℝ E) (fun _ => 1) δ ⟨t, z⟩ σ) (volume.restrict (Ioc (τ / 2) τ))

/-- **`Thm1550LineDeltaMeasurableStatement` over the lag-measurability child.** -/
theorem thm1550LineDeltaMeasurable_of_slice {k : ℕ}
    (hσ : Thm1550LineDeltaSliceMeasurableStatement.{u} E k) :
    Thm1550LineDeltaMeasurableStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker t hat ht0 τ hτ hτa z hz
  refine ⟨hσ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess
    htime htie hker t hat ht0 τ hτ hτa z hz, fun s hs _ hst => ?_⟩
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIl : ∀ s ∈ R.times, ∃ s' ∈ R.times, s' < s := by
    intro s hs
    rw [hI0] at hs ⊢
    exact ⟨s - 1, mem_Iic.2 (by linarith [mem_Iic.1 hs]), by linarith⟩
  exact ⟨(elc1550F_measurable_regularPartHeatKernel hIo hIl ⟨t, z⟩ s hst).aemeasurable,
    (isOpen_regularSlice hIo hIl s).measurableSet.nullMeasurableSet⟩

variable (E) in
/-- **Child (measurability of the cutoff weights on a slice).** With the hypotheses of
`Thm1550LineSliceIntegrandMeasurableStatement`: for a time `s ∈ (a, 𝔱(z))` and `r > 0`,
`y ↦ η_r(s, y)` (extended by `0` off `ℛ`) is a.e. measurable for `ν_{z;s}`.

*Why true.* `η_r` is smooth on `ℛ` (`Thm1560IsLimitCutoff` (b3)), so continuous on the open
regular slice (`isOpen_regularSlice`; the chart slice maps are open embeddings), and the weight
is `0` on the closed complement; such a function is Borel (`ContinuousOn.measurable_piecewise`),
as in `elc1550F_measurable_regularPartHeatKernel`. -/
def Thm1550LineCutWeightMeasurableStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 →
      ∀ z : R.flow.Slice t, (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      ∀ (s : R.times) (hs : s ≤ t), a < (s : ℝ) → (s : ℝ) < t →
        ∀ r : ℝ, 0 < r → AEMeasurable (fun x => elc1550CutWeight R.flow (η r) ⟨s, x⟩)
          (R.flow.kernel s t hs z)

/-- **`Thm1550LineSliceIntegrandMeasurableStatement` over the cutoff-weight child.** -/
theorem thm1550LineSliceIntegrandMeasurable_of_cutWeight {k : ℕ}
    (hW : Thm1550LineCutWeightMeasurableStatement.{u} E k) :
    Thm1550LineSliceIntegrandMeasurableStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 z hz s hs has hst
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl : ∀ s ∈ R.times, ∃ s' ∈ R.times, s' < s := by
    intro s hs
    rw [hI0] at hs ⊢
    exact ⟨s - 1, mem_Iic.2 (by linarith [mem_Iic.1 hs]), by linarith⟩
  exact ⟨(elc1550F_measurable_regularPartHeatKernel hI' hIl ⟨t, z⟩ s hst).aemeasurable,
    hW Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
      htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 z hz s hs has hst⟩

end RicciFlow.Bamler.Structure
