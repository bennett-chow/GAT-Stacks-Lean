import Continuation.DiracL2Cutoff.All

/-! Consumer checks: exact smooth values, L2 forcing limits, and H1 weak partials
for the same completed L2 chart value. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance cutoffConsumerBorel : MeasurableSpace M := borel M
private local instance cutoffConsumerBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
variable (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)


example (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    positiveNativeL2ChartValue s c d χ hc hd
      (Spin4.positiveSmoothEmbedding Cₛ s.metric ψ) =
        smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ :=
  positiveNativeL2ChartValue_smooth s c d χ hc hd ψ

example (u : ℕ → Spin4.PositiveL2Space Cₛ s.metric)
    (v : Spin4.PositiveL2Space Cₛ s.metric) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => positiveNativeL2ChartValue s c d χ hc hd (u n)) atTop
      (𝓝 (positiveNativeL2ChartValue s c d χ hc hd v)) :=
  ((positiveNativeL2ChartValue s c d χ hc hd).continuous.tendsto v).comp hu

example (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeL2ChartValue s c d χ hc hd
      (Spin4.negativeSmoothEmbedding Cₛ s.metric ψ) =
        smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ :=
  negativeNativeL2ChartValue_smooth s c d χ hc hd ψ

example (u : ℕ → Spin4.NegativeL2Space Cₛ s.metric)
    (v : Spin4.NegativeL2Space Cₛ s.metric) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => negativeNativeL2ChartValue s c d χ hc hd (u n)) atTop
      (𝓝 (negativeNativeL2ChartValue s c d χ hc hd v)) :=
  ((negativeNativeL2ChartValue s c d χ hc hd).continuous.tendsto v).comp hu
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete


example (i : Fin (Module.finrank ℝ E4))
    (u : HermitianSectionH1.H1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb) :
    ∀ L : Spin4.positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => L (positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i u y))
      (fun y => L (positiveNativeL2ChartValue s c d χ hc hd
        (inclusion I s.metric ρ a b ha hb u) y)) Set.univ := by
  have he := DFunLike.congr_fun
    (positiveNativeH1ChartValue_eq_L2_comp_inclusion s c d χ hc hd ρ a b ha hb) u
  have hw := positiveNativeH1ChartDerivative_hasWeakPartialDeriv
    s ρ a b ha hb c d χ hc hd i u
  change positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd u =
    positiveNativeL2ChartValue s c d χ hc hd (inclusion I s.metric ρ a b ha hb u) at he
  simpa only [he] using hw

example (u : ℕ → HermitianSectionH1.H1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (f : HermitianSectionH1.H1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (hu : Tendsto (fun n => inclusion I s.metric ρ a b ha hb (u n)) atTop
      (𝓝 (inclusion I s.metric ρ a b ha hb f))) :
    Tendsto (fun n => positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd (u n))
      atTop (𝓝 (positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd f)) := by
  have he (v : HermitianSectionH1.H1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb) := DFunLike.congr_fun
    (positiveNativeH1ChartValue_eq_L2_comp_inclusion s c d χ hc hd ρ a b ha hb) v
  have h := ((positiveNativeL2ChartValue s c d χ hc hd).continuous.tendsto
    (inclusion I s.metric ρ a b ha hb f)).comp hu
  simpa only [he, ContinuousLinearMap.comp_apply, Function.comp_def] using h

example (i : Fin (Module.finrank ℝ E4))
    (u : HermitianSectionH1.H1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb) :
    ∀ L : Spin4.negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => L (negativeNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i u y))
      (fun y => L (negativeNativeL2ChartValue s c d χ hc hd
        (inclusion I s.metric ρ a b ha hb u) y)) Set.univ := by
  have he := DFunLike.congr_fun
    (negativeNativeH1ChartValue_eq_L2_comp_inclusion s c d χ hc hd ρ a b ha hb) u
  have hw := negativeNativeH1ChartDerivative_hasWeakPartialDeriv
    s ρ a b ha hb c d χ hc hd i u
  change negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd u =
    negativeNativeL2ChartValue s c d χ hc hd (inclusion I s.metric ρ a b ha hb u) at he
  simpa only [he] using hw

example (u : ℕ → HermitianSectionH1.H1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (f : HermitianSectionH1.H1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (hu : Tendsto (fun n => inclusion I s.metric ρ a b ha hb (u n)) atTop
      (𝓝 (inclusion I s.metric ρ a b ha hb f))) :
    Tendsto (fun n => negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd (u n))
      atTop (𝓝 (negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd f)) := by
  have he (v : HermitianSectionH1.H1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb) := DFunLike.congr_fun
    (negativeNativeH1ChartValue_eq_L2_comp_inclusion s c d χ hc hd ρ a b ha hb) v
  have h := ((negativeNativeL2ChartValue s c d χ hc hd).continuous.tendsto
    (inclusion I s.metric ρ a b ha hb f)).comp hu
  simpa only [he, ContinuousLinearMap.comp_apply, Function.comp_def] using h

end Smoothability.SpinSpinCCompatibility
