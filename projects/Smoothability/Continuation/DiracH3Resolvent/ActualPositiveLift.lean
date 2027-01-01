import Continuation.DiracH3Resolvent.HermitianBoundedLift
import Continuation.DiracH2Resolvent.ActualBoundedLift
import Continuation.DiracLocalGraph.ActualH2Regularity
import Continuation.DiracH3Gain.ActualPositiveGain
import Continuation.DiracH3Completion.ActualFaithfulness

/-! The square of the ACTUAL second-order energy resolvent has a bounded
lift into original H3. This does not assert H3 regularity for B itself. -/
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
private local instance energySquareH3Borel : MeasurableSpace M := borel M
private local instance energySquareH3BorelSpace : BorelSpace M := ⟨rfl⟩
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
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

/-- The square of the actual positive L2 energy resolvent lies in original
H3, with the original H2 entry exactly Q₂(Bf). -/
theorem exists_positiveDiracEnergyResolvent_sq_H3_lift (f : L₊) :
    ∃ z : W₊,
      HermitianSectionH3.toH2 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb z =
        positiveDiracEnergyResolventH2 s ρ a b ha hb
          (positiveDiracEnergyResolvent s ρ a b ha hb f) ∧
      HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb z =
        positiveDiracEnergyResolvent s ρ a b ha hb
          (positiveDiracEnergyResolvent s ρ a b ha hb f) := by
  let B := positiveDiracEnergyResolvent s ρ a b ha hb
  let Q₂ := positiveDiracEnergyResolventH2 s ρ a b ha hb
  let u₂ : Z₊ := Q₂ (B f)
  let v₁ : H₋ := positiveNativeH2Dirac s ρ a b ha hb u₂
  let h₁ : H₊ := HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb (Q₂ (f - B f))
  have hforcing : i₊ h₁ = B f - B (B f) :=
    (DFunLike.congr_fun (positiveDiracEnergyResolventH2_inclusion s ρ a b ha hb)
      (f - B f)).trans (map_sub B f (B f))
  have hv₁ : negativeNativeH1Dirac s ρ a b ha hb v₁ = i₊ h₁ :=
    (DFunLike.congr_fun (negativeNativeH1Dirac_eq_upstream s ρ a b ha hb) v₁).trans
      ((positiveDiracEnergyResolventH2_dirac_equation s ρ a b ha hb (B f)).trans hforcing.symm)
  refine (existsUnique_negativeNativeH2_of_H1_Dirac s ρ a b ha hb v₁ h₁ hv₁).exists.elim ?_
  intro v₂ hv₂
  refine (exists_positiveNativeH3_gain s ρ a b ha hb).elim ?_
  intro C hC
  refine (hC.2 u₂ v₂ hv₂.1.symm).exists.elim ?_
  intro z hz
  refine ⟨z, hz.1, ?_⟩
  exact (congrArg (HermitianSectionH2.inclusion (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb) hz.1).trans
      (DFunLike.congr_fun (positiveDiracEnergyResolventH2_inclusion s ρ a b ha hb) (B f))

/-- Original B² has a unique bounded lift to original positive H3. -/
theorem existsUnique_positiveDiracEnergyResolvent_sq_H3 :
    ∃! Q : L₊ →L[ℂ] W₊,
      (HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb).comp Q =
      (positiveDiracEnergyResolvent s ρ a b ha hb).comp
        (positiveDiracEnergyResolvent s ρ a b ha hb) := by
  apply HermitianSectionH3.existsUnique_bounded_lift_of_range
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
    (positiveDonorH3Inclusion_injective s ρ a b ha hb)
  intro f
  exact (exists_positiveDiracEnergyResolvent_sq_H3_lift s ρ a b ha hb f).imp
    (fun _ hz => hz.2)

/-- The unique original-H3 lift of the square of the existing positive energy resolvent. -/
def positiveDiracEnergyResolventSqH3 : L₊ →L[ℂ] W₊ :=
  (existsUnique_positiveDiracEnergyResolvent_sq_H3 s ρ a b ha hb).choose

/-- The L2 projection is literally B composed with B. -/
theorem positiveDiracEnergyResolventSqH3_inclusion :
    (HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb).comp (positiveDiracEnergyResolventSqH3 s ρ a b ha hb) =
    (positiveDiracEnergyResolvent s ρ a b ha hb).comp
      (positiveDiracEnergyResolvent s ρ a b ha hb) :=
  (existsUnique_positiveDiracEnergyResolvent_sq_H3 s ρ a b ha hb).choose_spec.1

/-- The original H2 projection is the already constructed Q₂ applied to Bf. -/
theorem positiveDiracEnergyResolventSqH3_toH2 (f : L₊) :
    HermitianSectionH3.toH2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb (positiveDiracEnergyResolventSqH3 s ρ a b ha hb f) =
    positiveDiracEnergyResolventH2 s ρ a b ha hb
      (positiveDiracEnergyResolvent s ρ a b ha hb f) := by
  apply positiveDonorH2Inclusion_injective s ρ a b ha hb
  exact (DFunLike.congr_fun (positiveDiracEnergyResolventSqH3_inclusion s ρ a b ha hb) f).trans
    (DFunLike.congr_fun (positiveDiracEnergyResolventH2_inclusion s ρ a b ha hb)
      (positiveDiracEnergyResolvent s ρ a b ha hb f)).symm

/-- The original H1 projection is the actual energy solution for the forcing Bf. -/
theorem positiveDiracEnergyResolventSqH3_toH1 (f : L₊) :
    HermitianSectionH3.toH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb (positiveDiracEnergyResolventSqH3 s ρ a b ha hb f) =
    positiveDiracEnergySolution s ρ a b ha hb
      (positiveDiracEnergyResolvent s ρ a b ha hb f) :=
  (congrArg (HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb) (positiveDiracEnergyResolventSqH3_toH2 s ρ a b ha hb f)).trans
      (positiveDiracEnergyResolventH2_toH1 s ρ a b ha hb
        (positiveDiracEnergyResolvent s ρ a b ha hb f))

/-- Faithfulness identifies every continuous lift with the constructed one. -/
theorem positiveDiracEnergyResolventSqH3_unique (Q : L₊ →L[ℂ] W₊)
    (hQ : (HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb).comp Q =
      (positiveDiracEnergyResolvent s ρ a b ha hb).comp
        (positiveDiracEnergyResolvent s ρ a b ha hb)) :
    Q = positiveDiracEnergyResolventSqH3 s ρ a b ha hb :=
  by
    apply ContinuousLinearMap.ext
    intro f
    apply positiveDonorH3Inclusion_injective s ρ a b ha hb
    exact (DFunLike.congr_fun hQ f).trans
      (DFunLike.congr_fun (positiveDiracEnergyResolventSqH3_inclusion s ρ a b ha hb) f).symm

end Smoothability.SpinSpinCCompatibility
