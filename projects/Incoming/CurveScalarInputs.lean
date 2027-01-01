/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu scalar curve application.
-/
import CurveEquation
import LocalMeasure
import CanonicalMeasure
import GaugeSpeed
import MeasureSlope
import GivenSpeed
import ClassEndpoints

/-! # The original curve equation in fixed charts -/

noncomputable section
open Set Filter MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology

namespace MMPCheck.CurveInput
attribute [local instance] ComplexManifold.realIsManifold

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [CompactSpace V]
local notation "II" => 𝓘(ℝ, F)
local notation "J" => canonicalRealTangentJ (E := F) (M := V)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- The logarithmic density on a given chart is fixed before the clock.
The neighborhood on which the scalar equation holds may depend on it. -/
def ChartEquation (T : ℝ) (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F)
    (χ' : Form F V 2) (P : V → F → ℝ)
    (φ : ℝ → C^∞⟮II, V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II V) : Prop :=
  ∀ v : V, ContDiffAt ℝ ∞ (P v) (chartAt F v v) ∧
    (∀ u w : TangentSpace II v, χ' v ![u, w] = 2 * modelDdc (P v) (chartAt F v v) u w) ∧
    ∀ t ∈ Ioo 0 T, ∀ᶠ z in 𝓝 (chartAt F v v),
      adaptedDensity E (g t) (fun _ => 1) v z =
        Real.exp (P v z + deriv (fun s => φ s ((chartAt F v).symm z)) t / 2)

/-- The one reference measure is determined by its complete chart germs.
No initial current or prior reference measure is used to construct it. -/
def CurveScalar (F V : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V] [CompactSpace V] : Prop :=
  letI : MeasurableSpace V := borel V
  ∀ (T : ℝ) (_ : 0 < T) (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F)
    (χ' : Form F V 2) (P : V → F → ℝ)
    (φ : ℝ → C^∞⟮𝓘(ℝ, F), V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V),
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞
      (fun a : ℝ × V => φ a.1 a.2) (Ioo 0 T ×ˢ univ) →
    ChartEquation T E χ' P φ g →
    (∃! ν : Measure V, ∀ v, HasVolumeGerm ν E v (Real.exp ∘ P v)) ∧
    ∀ ν : Measure V, (∀ v, HasVolumeGerm ν E v (Real.exp ∘ P v)) →
      DensitySlope ν E χ' ∧
      ∀ t ∈ Ioo 0 T, kahlerVolume (g t) = ν.withDensity
        (fun y => ENNReal.ofReal (Real.exp (deriv (fun s => φ s y) t / 2)))

end MMPCheck.CurveInput
end
