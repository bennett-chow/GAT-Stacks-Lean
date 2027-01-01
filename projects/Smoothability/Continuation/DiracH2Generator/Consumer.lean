import Continuation.DiracH2Generator.All

/-! Native zero spectral modes and nonzero original smooth graph inputs. -/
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

/-- The original shifted graph polynomial preserves every nonzero actual smooth input. -/
example (ψ : S₊) (hψ : ψ ≠ 0) :
    ((1 + positiveSmoothDiracSquare s : S₊ →ₗ[ℂ] S₊) ^ 2) ψ ≠ 0 := by
  intro hz
  have he := positiveDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb ψ
  have hzero := congrArg (fun v : S₊ =>
    (positiveDiracEnergyResolvent s ρ a b ha hb ^ 2) (e₊ v)) hz
  have he0 : e₊ ψ = 0 := he.symm.trans (hzero.trans (by simp))
  apply hψ
  exact (e₊).injective (he0.trans (map_zero e₊).symm)

/-- The original shifted graph polynomial preserves every nonzero actual smooth input. -/
example (ψ : S₋) (hψ : ψ ≠ 0) :
    ((1 + negativeSmoothDiracSquare s : S₋ →ₗ[ℂ] S₋) ^ 2) ψ ≠ 0 := by
  intro hz
  have he := negativeDiracEnergyResolvent_sq_shifted_smooth s ρ a b ha hb ψ
  have hzero := congrArg (fun v : S₋ =>
    (negativeDiracEnergyResolvent s ρ a b ha hb ^ 2) (e₋ v)) hz
  have he0 : e₋ ψ = 0 := he.symm.trans (hzero.trans (by simp))
  apply hψ
  exact (e₋).injective (he0.trans (map_zero e₋).symm)

/-- Zero-rate spectral support is exactly a genuine zero of the original H2 square. -/
example (x : L₊) :
    (∀ j : positiveDiracEnergyMode s ρ a b ha hb,
      (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr x j ≠ 0 →
        positiveDiracEnergyRate s ρ a b ha hb j = 0) ↔
    ∃! u : Z₊, j₂ u = x ∧ positiveNativeH2DiracSquare s ρ a b ha hb u = 0 := by
  constructor
  · intro h
    apply (positiveNativeH2DiracSquare_graph_iff s ρ a b ha hb x 0).mp
    intro j
    by_cases hj : (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr x j = 0
    · simp [hj]
    · simp [h j hj]
  · intro h j hj
    have he := (positiveNativeH2DiracSquare_graph_iff s ρ a b ha hb x 0).mpr h j
    have hz : (positiveDiracEnergyRate s ρ a b ha hb j : ℂ) *
        (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr x j = 0 := by
      simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply] using he.symm
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hj)

end Smoothability.SpinSpinCCompatibility
