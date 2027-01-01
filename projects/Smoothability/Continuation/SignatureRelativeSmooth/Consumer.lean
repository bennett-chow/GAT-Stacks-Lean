import Continuation.SignatureRelativeSmooth.All
import Continuation.SignatureTangentOrientation.Reversal

/-! Every point restriction of the signed class has a unique relative smooth real lift. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology Smoothability IndexTheory.DeRham
open IndexTheory.Donaldson IndexTheory.SpinCIndex TopologicalSpace
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open IndexTheory.SpinCIndex.IntegralRealRelativeHomology
open IndexTheory.SpinCIndex.SmoothRealRelativeHomology
open scoped Manifold ContDiff
local notation "I" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Model4 M]
  [IsManifold I ∞ M] [CompactSpace M]

example (o : ManifoldOrientation I M 4) (x : M) :
    let U : Opens M := ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
    ∃! z : locRelHomology I (U : Set M) 4, localSmoothToRealHomology I U 4 z =
      coefficientRelativeHomology 4 (U : Set M)
        (integralAbsoluteToRelative 4 (U : Set M) (tangentOrientedIntegralClass o)) := by
  dsimp only
  exact Function.Bijective.existsUnique (localSmoothToRealHomology_bijective I _ 4) _
