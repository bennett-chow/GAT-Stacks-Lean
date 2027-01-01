import Continuation.DiracH2Generator.ActualPositiveInverse
import Continuation.DiracH2Generator.ResolventGraph

/-! The original H2 Dirac square is exactly the actual spectral graph domain. -/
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

private theorem positiveResolvent_basis_rate (j : positiveDiracEnergyMode s ρ a b ha hb) :
    positiveDiracEnergyResolvent s ρ a b ha hb
      (positiveDiracEnergyEigenbasis s ρ a b ha hb j) =
    ((positiveDiracEnergyRate s ρ a b ha hb j + 1 : ℝ) : ℂ)⁻¹ •
      positiveDiracEnergyEigenbasis s ρ a b ha hb j :=
  (positiveDiracEnergyEigenbasis_apply s ρ a b ha hb j).trans
    (congrArg (fun z : ℂ => z • positiveDiracEnergyEigenbasis s ρ a b ha hb j)
      (positiveDiracEnergyRate_inv_add_one s ρ a b ha hb j).symm)

/-- The original resolvent's coefficients on every original L2 input. -/
theorem positiveDiracEnergyResolvent_repr (f : L₊)
    (j : positiveDiracEnergyMode s ρ a b ha hb) :
    (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr
      (positiveDiracEnergyResolvent s ρ a b ha hb f) j =
    ((positiveDiracEnergyRate s ρ a b ha hb j + 1 : ℝ) : ℂ)⁻¹ *
      (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr f j :=
  HilbertBasis.shiftedResolvent_repr (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb) (positiveDiracEnergyResolvent s ρ a b ha hb)
    (positiveDiracEnergyResolvent_isPositive s ρ a b ha hb).isSymmetric
    (positiveResolvent_basis_rate s ρ a b ha hb) f j

/-- On every original H2 input, the actual differential composite
has the actual rate coefficients. -/
theorem positiveNativeH2DiracSquare_repr (u : Z₊) :
    ∀ j : positiveDiracEnergyMode s ρ a b ha hb,
      (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr
        (positiveNativeH2DiracSquare s ρ a b ha hb u) j =
      (positiveDiracEnergyRate s ρ a b ha hb j : ℂ) *
        (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr (j₂ u) j :=
  (HilbertBasis.shiftedResolvent_eq_iff_repr_graph
    (positiveDiracEnergyEigenbasis s ρ a b ha hb) (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) (positiveDiracEnergyResolvent s ρ a b ha hb)
    (positiveDiracEnergyResolvent_isPositive s ρ a b ha hb).isSymmetric
    (positiveResolvent_basis_rate s ρ a b ha hb) (j₂ u)
    (positiveNativeH2DiracSquare s ρ a b ha hb u)).mp
      (positiveDiracEnergyResolvent_shifted_H2 s ρ a b ha hb u)

/-- The spectral graph is precisely the original H2 domain,
with its unique original representative. -/
theorem positiveNativeH2DiracSquare_graph_iff (x w : L₊) :
    (∀ j : positiveDiracEnergyMode s ρ a b ha hb,
      (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr w j =
      (positiveDiracEnergyRate s ρ a b ha hb j : ℂ) *
        (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr x j) ↔
    ∃! u : Z₊, j₂ u = x ∧ positiveNativeH2DiracSquare s ρ a b ha hb u = w := by
  constructor
  · intro h
    have hi := (HilbertBasis.shiftedResolvent_eq_iff_repr_graph
      (positiveDiracEnergyEigenbasis s ρ a b ha hb) (positiveDiracEnergyRate s ρ a b ha hb)
      (positiveDiracEnergyRate_nonneg s ρ a b ha hb) (positiveDiracEnergyResolvent s ρ a b ha hb)
      (positiveDiracEnergyResolvent_isPositive s ρ a b ha hb).isSymmetric
      (positiveResolvent_basis_rate s ρ a b ha hb) x w).mpr h
    let u := positiveDiracEnergyResolventH2 s ρ a b ha hb (x + w)
    have hu : j₂ u = x :=
      (DFunLike.congr_fun (positiveDiracEnergyResolventH2_inclusion s ρ a b ha hb)
        (x + w)).trans hi
    have hw : positiveNativeH2DiracSquare s ρ a b ha hb u = w :=
      (positiveDiracEnergyResolventH2_dirac_equation s ρ a b ha hb (x + w)).trans
        ((congrArg (fun z : L₊ => x + w - z) hi).trans (add_sub_cancel_left x w))
    refine ⟨u, ⟨hu, hw⟩, ?_⟩
    intro v hv
    apply positiveDonorH2Inclusion_injective s ρ a b ha hb
    exact hv.1.trans hu.symm
  · rintro ⟨u, ⟨hu, hw⟩, _⟩ j
    exact (congrArg (fun z : L₊ => (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr z j)
      hw.symm).trans ((positiveNativeH2DiracSquare_repr s ρ a b ha hb u j).trans
        (congrArg (fun z : L₊ => (positiveDiracEnergyRate s ρ a b ha hb j : ℂ) *
          (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr z j) hu))

end Smoothability.SpinSpinCCompatibility
