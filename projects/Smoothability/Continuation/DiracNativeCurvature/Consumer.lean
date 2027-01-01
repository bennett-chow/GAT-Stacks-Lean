import Continuation.DiracNativeCurvature.All

/-! Original resolvents consume the actual raw connection graph polynomial. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff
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
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance energyLiftBorel : MeasurableSpace M := borel M
private local instance energyLiftBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "H₊" => H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
local notation "H₋" => H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "i₊" => inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "i₋" => inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac Cₛ
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac Cₛ
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

private local instance positiveH2NormedSpace : NormedSpace ℂ Z₊ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

private local instance negativeH2NormedSpace : NormedSpace ℂ Z₋ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

local notation "j₂" => HermitianSectionH2.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "p₂" => HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb

local notation "S₊" => Spin4.PositiveSmoothL2 Cₛ s.metric
local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "d₊" => Spin4.WeakDirac4.positiveTestOperator
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover)
local notation "d₋" => Spin4.WeakDirac4.negativeTestOperator
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover)

local notation "S₋" => Spin4.NegativeSmoothL2 Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric

-- The original squared resolvent consumes the polynomial of the actual constructed raw operator.
example (ψ : S₊) :
    (positiveDiracEnergyResolvent s ρ a b ha hb ^ 2)
      (e₊ (ψ - (2 : ℂ) • positiveSmoothConnectionLaplace s ψ +
        positiveSmoothConnectionLaplace s (positiveSmoothConnectionLaplace s ψ))) = e₊ ψ := by
  rw [← positiveSmoothDiracSquare_shifted_sq]
  exact positiveDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb ψ

-- The actual raw graph polynomial cannot collapse a nonzero original smooth input.
example (ψ : S₊) (hψ : ψ ≠ 0) :
    ψ - (2 : ℂ) • positiveSmoothConnectionLaplace s ψ +
      positiveSmoothConnectionLaplace s (positiveSmoothConnectionLaplace s ψ) ≠ 0 := by
  intro hz
  have hr := positiveDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb ψ
  rw [positiveSmoothDiracSquare_shifted_sq, hz, map_zero, map_zero] at hr
  apply hψ
  exact (e₊).injective (hr.symm.trans (map_zero e₊).symm)

-- The original squared resolvent consumes the polynomial of the actual constructed raw operator.
example (ψ : S₋) :
    (negativeDiracEnergyResolvent s ρ a b ha hb ^ 2)
      (e₋ (ψ - (2 : ℂ) • negativeSmoothConnectionLaplace s ψ +
        negativeSmoothConnectionLaplace s (negativeSmoothConnectionLaplace s ψ))) = e₋ ψ := by
  rw [← negativeSmoothDiracSquare_shifted_sq]
  exact negativeDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb ψ

-- The actual raw graph polynomial cannot collapse a nonzero original smooth input.
example (ψ : S₋) (hψ : ψ ≠ 0) :
    ψ - (2 : ℂ) • negativeSmoothConnectionLaplace s ψ +
      negativeSmoothConnectionLaplace s (negativeSmoothConnectionLaplace s ψ) ≠ 0 := by
  intro hz
  have hr := negativeDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb ψ
  rw [negativeSmoothDiracSquare_shifted_sq, hz, map_zero, map_zero] at hr
  apply hψ
  exact (e₋).injective (hr.symm.trans (map_zero e₋).symm)

end Smoothability.SpinSpinCCompatibility
