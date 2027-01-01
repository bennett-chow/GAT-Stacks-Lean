import IndexTheory.Index.SixInputsVanish
import IndexTheory.Index.H1VanishFromHodge
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` from five independent standard inputs, with H1 vanishing proved

`SixInputsVanish.donaldsonGoal_of_six_inputs_vanish` reduced `DonaldsonGoal` to six inputs. One of
them, `AllH1VanishInput` (completed closed and co-closed H1 one-forms vanish on every closed simply
connected smooth 4-manifold, for every geometry), is now proved: `allH1VanishInput`, from
`H1VanishFromHodge.h1ClosedCoclosedVanish`. That proof uses Ayush's smooth Hodge decomposition
(the project notes at 31f72a6dd, compiled in the project notes), L1
`H¹_dR = 0` (`DeRhamOneVanish`) and the pairing bridges L5/L6.

`donaldsonGoal_of_five_inputs_hodge : AllS00aInput → AllS00bInput → AllS02aInput →
AllS03ZeroInput → AllS06ZeroInput → DonaldsonGoal`. The injectivity half of the original S02 is
now fully proved; S02a (the Gårding estimate at H4) remains.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open IndexTheory.Analysis
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.FiveInputsHodge
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4
open ConditionalSWBoundGoalCanonical ConditionalSWBoundGoalSignFree ConditionalSWBoundGoalBounded
open ConditionalSWBoundGoalNear ConditionalSWBoundGoalSplit ConditionalSWBoundGoalAir S00CoreReduction
open S00TwistReduction FiveInputsHeadline SixInputsHeadline SixInputsVanish

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩

local notation "I₄" => 𝓘(ℝ, Euclidean4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M]

private local instance : SigmaCompactSpace M := inferInstance
private local instance : BoundarylessManifold I₄ M := inferInstance
private local instance : T2Space (TangentBundle I₄ M) := inferInstance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [SimplyConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **H1 vanishing, proved.** On every closed simply connected smooth 4-manifold, for every
metric, spin-c cocycle, coframes, cotangent cover and partition data, every completed closed and
co-closed real H1 one-form vanishes. -/
theorem allH1VanishInput : AllH1VanishInput :=
  fun _ _ _ _ _ _ _ g _ C q hm hq _ Qc _ _ σ a₀ b₀ ha₀ hb₀ =>
    H1VanishFromHodge.h1ClosedCoclosedVanish C g q hm hq Qc σ a₀ b₀ ha₀ hb₀

/-- **The original `DonaldsonGoal` from five independent standard inputs**, with H1 vanishing
proved: S00a, S00b, S02a (Gårding), S03 (the uniform H4 bound at the zero background) and S06
(orientability near compact sets at the zero background). -/
theorem donaldsonGoal_of_five_inputs_hodge (ha : AllS00aInput) (hb : AllS00bInput)
    (h2a : AllS02aInput) (h3 : AllS03ZeroInput) (h6 : AllS06ZeroInput) :
    Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_six_inputs_vanish ha hb h2a allH1VanishInput h3 h6

end IndexTheory.Index.FiveInputsHodge
#lint- only unusedArguments simpNF checkType synTaut
