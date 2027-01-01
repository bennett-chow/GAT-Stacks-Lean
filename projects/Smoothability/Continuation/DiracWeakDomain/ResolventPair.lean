import Continuation.DiracWeakDomain.Named

/-! # Genuine first Dirac pairs for the actual energy resolvents

The pairing proof follows fixed donor
`SpinCIndex/evidence/ProEnergyResolventPairingConsumer.lean:16–26`.
The opposite-domain witnesses are derived by the proved induced-Spin weak-domain
equalities, without a supplied regularity hypothesis or replacement operator.
-/

noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance resolventPairBorel : MeasurableSpace M := borel M
private local instance resolventPairBorelSpace : BorelSpace M := ⟨rfl⟩

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

local notation "V₊" => H1 (F := Spin4.positiveSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "V₋" => H1 (F := Spin4.negativeSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "H₊" => Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
local notation "H₋" => Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
local notation "i₊" => HermitianSectionH1.inclusion (F := Spin4.positiveSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "i₋" => HermitianSectionH1.inclusion (F := Spin4.negativeSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  negativeEnergyH1Inner negativeEnergyL2Inner

attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete

/-- The positive original energy solution satisfies the transpose equation
against every vector of the same original positive H1 domain. -/
theorem positiveDiracEnergySolution_transpose_equation (f : H₊) (v : V₊) :
    inner ℂ (D₊ v) (D₊ (positiveDiracEnergySolution s ρ a b ha hb f)) =
      inner ℂ (i₊ v) (f - i₊ (positiveDiracEnergySolution s ρ a b ha hb f)) := by
  have he : inner ℂ (i₊ (positiveDiracEnergySolution s ρ a b ha hb f)) (i₊ v) +
      inner ℂ (D₊ (positiveDiracEnergySolution s ρ a b ha hb f)) (D₊ v) =
        inner ℂ f (i₊ v) := positiveDiracEnergySolution_spec s ρ a b ha hb f v
  have hs := congrArg (starRingEnd ℂ) he
  simp only [map_add, inner_conj_symm] at hs
  exact (eq_sub_of_add_eq' hs).trans
    (inner_sub_right (𝕜 := ℂ) (i₊ v) f
      (i₊ (positiveDiracEnergySolution s ρ a b ha hb f))).symm

attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete

/-- The negative original energy solution satisfies the transpose equation
against every vector of the same original negative H1 domain. -/
theorem negativeDiracEnergySolution_transpose_equation (f : H₋) (v : V₋) :
    inner ℂ (D₋ v) (D₋ (negativeDiracEnergySolution s ρ a b ha hb f)) =
      inner ℂ (i₋ v) (f - i₋ (negativeDiracEnergySolution s ρ a b ha hb f)) := by
  have he : inner ℂ (i₋ (negativeDiracEnergySolution s ρ a b ha hb f)) (i₋ v) +
      inner ℂ (D₋ (negativeDiracEnergySolution s ρ a b ha hb f)) (D₋ v) =
        inner ℂ f (i₋ v) := negativeDiracEnergySolution_spec s ρ a b ha hb f v
  have hs := congrArg (starRingEnd ℂ) he
  simp only [map_add, inner_conj_symm] at hs
  exact (eq_sub_of_add_eq' hs).trans
    (inner_sub_right (𝕜 := ℂ) (i₋ v) f
      (i₋ (negativeDiracEnergySolution s ρ a b ha hb f))).symm

/-- The first Dirac derivative of the actual positive energy solution belongs
to the unchanged negative H1 domain and solves the shifted original square. -/
theorem positiveDiracEnergySolution_dirac_pair (f : H₊) :
    let u := positiveDiracEnergySolution s ρ a b ha hb f
    ∃ v : V₋, i₋ v = D₊ u ∧ D₋ v = f - i₊ u := by
  dsimp only
  apply (upstream_negativeH1Dirac_weak_domain_iff s ρ a b ha hb
    (D₊ (positiveDiracEnergySolution s ρ a b ha hb f))
    (f - i₊ (positiveDiracEnergySolution s ρ a b ha hb f))).mp
  intro v
  exact positiveDiracEnergySolution_transpose_equation s ρ a b ha hb f v

/-- The first Dirac derivative of the actual negative energy solution belongs
to the unchanged positive H1 domain and solves the shifted original square. -/
theorem negativeDiracEnergySolution_dirac_pair (f : H₋) :
    let u := negativeDiracEnergySolution s ρ a b ha hb f
    ∃ v : V₊, i₊ v = D₋ u ∧ D₊ v = f - i₋ u := by
  dsimp only
  apply (upstream_positiveH1Dirac_weak_domain_iff s ρ a b ha hb
    (D₋ (negativeDiracEnergySolution s ρ a b ha hb f))
    (f - i₋ (negativeDiracEnergySolution s ρ a b ha hb f))).mp
  intro v
  exact negativeDiracEnergySolution_transpose_equation s ρ a b ha hb f v

end Smoothability.SpinSpinCCompatibility
