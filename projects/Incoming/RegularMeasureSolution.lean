/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the scalar measure equation and pointwise speed.
-/
import RegularSolution

/-! # The volume equation and global initial tests on the regular locus -/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
    [T2Space U] [SigmaCompactSpace U]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := U)
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- Take the scalar equation as an equality of measures, without
specifying a reference time. The last test is convergence of currents
on the whole regular manifold. -/
def RegularMeasureSolution (T : ℝ) (A B : DifferentialForm II U 2) (μ : Measure U)
    (φ : ℝ → C^∞⟮II, U; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II U) (u : U → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
    (fun a : ℝ × U => φ a.1 a.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a c : ℝ, 0 < a → a ≤ c → c < T → ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |φ s x| ≤ L) ∧
  (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
    canonicalFundamentalForm (g s) =
      (1 - s / T) • A + (s / T) • B + manifoldDdc J (φ s) (φ s).contMDiff) ∧
  (∀ s ∈ Ioo 0 T, kahlerVolume (g s) = μ.withDensity
    (fun y => ENNReal.ofReal (Real.exp (deriv (fun a => φ a y) s / 2)))) ∧
  UpperSemicontinuous u ∧ (∃ L, ∀ y, |u y| ≤ L) ∧
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  let n := Module.finrank ℂ E
  ∃ m : ℕ, ∃ b : Module.Basis (Fin (n * 2)) ℝ E, ∃ hm : m + 2 = n * 2,
    RegularCurrentTests b hm (fun s => canonicalFundamentalForm (g s)) A u

/-- At an arbitrary interior time the scalar law yields the density
relative to that time's Riemannian volume and conversely. -/
theorem regular_measure_iff {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) {A B : DifferentialForm II U 2}
    {μ : Measure U} {φ : ℝ → C^∞⟮II, U; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II U}
    {u : U → ℝ} :
    RegularMeasureSolution T A B μ φ g u ↔ RegularSolution T τ A B μ φ g u := by
  constructor
  · rintro ⟨hφ, hb, hg, hμ, hi⟩
    exact ⟨hφ, hb, hg, (pointwise_volume_iff hτ g μ (fun s => ⇑(φ s)) hφ).mpr hμ, hi⟩
  rintro ⟨hφ, hb, hg, hμ, hi⟩
  exact ⟨hφ, hb, hg, (pointwise_volume_iff hτ g μ (fun s => ⇑(φ s)) hφ).mp hμ, hi⟩

end MMPCheck
end
