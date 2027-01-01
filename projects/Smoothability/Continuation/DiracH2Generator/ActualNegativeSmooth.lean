import Continuation.DiracH2Generator.ActualNegativeGraph

/-! Original smooth square coefficients and actual shifted-polynomial inverse. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_negative_norm
  energyResolventCompatibility_negative_inner energyResolventCompatibility_negative_real
  energyResolventCompatibility_positive_norm energyResolventCompatibility_positive_inner
  energyResolventCompatibility_positive_real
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
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete
  positiveEnergyH1Inner positiveEnergyL2Inner positiveEnergyTargetInner positiveEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "H₋" => H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
local notation "H₊" => H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "i₋" => inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "i₊" => inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac Cₛ
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac Cₛ
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

private local instance negativeH2NormedSpace : NormedSpace ℂ Z₋ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

private local instance positiveH2NormedSpace : NormedSpace ℂ Z₊ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

local notation "j₂" => HermitianSectionH2.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "p₂" => HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

local notation "S₋" => Spin4.NegativeSmoothL2 Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric
local notation "d₋" => Spin4.WeakDirac4.negativeTestOperator
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover)
local notation "d₊" => Spin4.WeakDirac4.positiveTestOperator
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover)

/-- The square of the original smooth chiral Dirac maps, in their original order. -/
def negativeSmoothDiracSquare : S₋ →ₗ[ℂ] S₋ := (d₊).comp d₋

/-- The original H2 square restricts exactly to the literal original smooth composite. -/
theorem negativeNativeH2DiracSquare_smooth (ψ : S₋) :
    negativeNativeH2DiracSquare s ρ a b ha hb
      (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
    e₋ (negativeSmoothDiracSquare s ψ) := by
  exact (congrArg D₊ (negativeNativeH2Dirac_smooth s ρ a b ha hb ψ)).trans
    (Spin4.H1Dirac4.positiveH1Dirac_smooth Cₛ
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb (d₋ ψ))

/-- The original smooth composite has the original energy-rate Fourier coefficients. -/
theorem negativeSmoothDiracSquare_repr (ψ : S₋)
    (j : negativeDiracEnergyMode s ρ a b ha hb) :
    (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr
      (e₋ (negativeSmoothDiracSquare s ψ)) j =
      (negativeDiracEnergyRate s ρ a b ha hb j : ℂ) *
        (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr (e₋ ψ) j :=
  (congrArg (fun z : L₋ => (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr z j)
    (negativeNativeH2DiracSquare_smooth s ρ a b ha hb ψ).symm).trans
      (negativeNativeH2DiracSquare_repr s ρ a b ha hb
        (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) j)

/-- The unit-shifted original smooth square is inverted by the original resolvent. -/
theorem negativeDiracEnergyResolvent_shifted_smooth (ψ : S₋) :
    negativeDiracEnergyResolvent s ρ a b ha hb
      (e₋ ((1 + negativeSmoothDiracSquare s) ψ)) = e₋ ψ := by
  have h := negativeDiracEnergyResolvent_shifted_H2 s ρ a b ha hb
    (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ)
  have hi : e₋ ((1 + negativeSmoothDiracSquare s) ψ) =
      j₂ (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) +
        negativeNativeH2DiracSquare s ρ a b ha hb
          (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) := by
    exact (map_add e₋ ψ (negativeSmoothDiracSquare s ψ)).trans
      (congrArg (fun z : L₋ => e₋ ψ + z)
        (negativeNativeH2DiracSquare_smooth s ρ a b ha hb ψ).symm)
  exact (congrArg (negativeDiracEnergyResolvent s ρ a b ha hb) hi).trans h

/-- The actual squared resolvent inverts the original squared smooth graph polynomial. -/
theorem negativeDiracEnergyResolvent_sq_shifted_smooth (ψ : S₋) :
    (negativeDiracEnergyResolvent s ρ a b ha hb ^ 2)
      (e₋ (((1 + negativeSmoothDiracSquare s : S₋ →ₗ[ℂ] S₋) ^ 2) ψ)) = e₋ ψ := by
  change negativeDiracEnergyResolvent s ρ a b ha hb
    (negativeDiracEnergyResolvent s ρ a b ha hb
      (e₋ ((1 + negativeSmoothDiracSquare s) ((1 + negativeSmoothDiracSquare s) ψ)))) = e₋ ψ
  exact (congrArg (negativeDiracEnergyResolvent s ρ a b ha hb)
    (negativeDiracEnergyResolvent_shifted_smooth s ρ a b ha hb
      ((1 + negativeSmoothDiracSquare s) ψ))).trans
        (negativeDiracEnergyResolvent_shifted_smooth s ρ a b ha hb ψ)

end Smoothability.SpinSpinCCompatibility
