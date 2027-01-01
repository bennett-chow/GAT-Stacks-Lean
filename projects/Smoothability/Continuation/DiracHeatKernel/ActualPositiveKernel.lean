import Continuation.DiracHeatKernel.ActualPositiveModes
import Continuation.DiracHeatKernel.SectionKernel

/-! Convergent spectral kernels in the original actual positive spinor fibers. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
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
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance nativeH3EvaluationBorel : MeasurableSpace M := borel M
private local instance nativeH3EvaluationBorelSpace : BorelSpace M := ⟨rfl⟩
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
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

private local instance positiveFiberComplete (x : M) : CompleteSpace (V₊ x) := by
  let : FiniteDimensional ℂ (V₊ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.positiveSpinors V₊ x
  exact FiniteDimensional.complete ℂ (V₊ x)

/-- The spectral kernel maps each original source fiber to the original target fiber. -/
def positiveDiracHeatKernel (t : ℝ) (x y : M) : V₊ y →L[ℂ] V₊ x :=
  IndexTheory.SpinCIndex.spectralSectionKernel
    (positiveDiracEnergyModeSection s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb) t x y

/-- The native rank-one series is absolutely convergent at every positive time. -/
theorem positiveDiracHeatKernel_summable_norm {t : ℝ} (ht : 0 < t) (x y : M) :
    Summable (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      ‖Real.exp (-t * positiveDiracEnergyRate s ρ a b ha hb j) •
        InnerProductSpace.rankOne ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x)
          (positiveDiracEnergyModeSection s ρ a b ha hb j y)‖) := by
  refine (positiveDiracEnergyModeSection_bound s ρ a b ha hb).elim ?_
  intro C hC
  exact IndexTheory.SpinCIndex.summable_norm_spectralSectionKernel
    (positiveDiracEnergyModeSection s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) C hC.1 2 hC.2 ht
    (positiveDiracHeat_summable s ρ a b ha hb (half_pos ht)) x y

/-- The kernel definition is the genuine sum of the original mode series. -/
theorem positiveDiracHeatKernel_hasSum {t : ℝ} (ht : 0 < t) (x y : M) :
    HasSum (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      Real.exp (-t * positiveDiracEnergyRate s ρ a b ha hb j) •
        InnerProductSpace.rankOne ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x)
          (positiveDiracEnergyModeSection s ρ a b ha hb j y))
      (positiveDiracHeatKernel s ρ a b ha hb t x y) :=
  (positiveDiracHeatKernel_summable_norm s ρ a b ha hb ht x y).of_norm.hasSum

/-- A single finite set controls all fiber tails and all times bounded away from zero. -/
theorem positiveDiracHeatKernel_uniform_tails {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ z : Finset (positiveDiracEnergyMode s ρ a b ha hb) in Filter.atTop,
      ∀ t : ℝ, δ ≤ t → ∀ x y : M,
      ‖positiveDiracHeatKernel s ρ a b ha hb t x y -
        ∑ j ∈ z, Real.exp (-t * positiveDiracEnergyRate s ρ a b ha hb j) •
          InnerProductSpace.rankOne ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x)
            (positiveDiracEnergyModeSection s ρ a b ha hb j y)‖ < ε := by
  refine (positiveDiracEnergyModeSection_bound s ρ a b ha hb).elim ?_
  intro C hC
  exact IndexTheory.SpinCIndex.spectralSectionKernel_uniform_tails
    (positiveDiracEnergyModeSection s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) C hC.1 2 hC.2 hδ
    (positiveDiracHeat_summable s ρ a b ha hb (half_pos hδ)) hε

/-- Hermitian symmetry interchanges the original source and target fibers. -/
theorem positiveDiracHeatKernel_adjoint {t : ℝ} (ht : 0 < t) (x y : M) :
    (positiveDiracHeatKernel s ρ a b ha hb t x y).adjoint =
      positiveDiracHeatKernel s ρ a b ha hb t y x := by
  refine (positiveDiracEnergyModeSection_bound s ρ a b ha hb).elim ?_
  intro C hC
  exact IndexTheory.SpinCIndex.spectralSectionKernel_adjoint
    (positiveDiracEnergyModeSection s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) C hC.1 2 hC.2 ht
    (positiveDiracHeat_summable s ρ a b ha hb (half_pos ht)) x y

end Smoothability.SpinSpinCCompatibility
