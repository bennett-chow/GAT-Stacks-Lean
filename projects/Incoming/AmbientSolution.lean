/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of the initial trace.
-/
import AmbientTest
import ClosedShift
import AffineSolution

/-! # A weak initial test on the regular part of the singular variety

Use only tests with compact support in the regular locus, locally represented
by ambient forms. No value of the solution on the singular set is involved.
-/

noncomputable section

open Filter Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := U)
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

open Projective
variable {Y β : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    {w : Y → β → ℂ} {p : U → Y}

/-- Pair the current only with forms which come from ambient neighborhoods
and have compact support on the regular locus. -/
def AmbientCurrentTests (w : Y → β → ℂ) (p : U → Y) {m n : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (ωₜ : ℝ → Form E U 2) (A : Form E U 2) (u : U → ℝ) : Prop :=
  ∀ σ : TestForm E U m, AmbientTest w p σ →
    Tendsto (fun s => topIntegral b (castForm (by omega) (wedge (ωₜ s) σ.val)))
      (𝓝[>] 0) (𝓝 (currentValue jPullbackSmooth b hm A u σ.val))

/-- The restriction to these tests loses no information about the
weak initial trace on the regular locus. -/
theorem ambient_current_iff [T2Space Y] (hw : RatioPatches w) (hn : ∀ y, w y ≠ 0)
    (hg : AnalyticGerms E w p) {m n : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2) {T : ℝ} (hT : 0 < T)
    {g : ℝ → SmoothRiemannianMetric II U} {A : Form E U 2} {u : U → ℝ}
    (hA : IsClosedReal11 A) (hmet : ∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s)) :
    AmbientCurrentTests w p b hm (fun s => canonicalFundamentalForm (g s)) A u ↔
      RegularCurrentTests b hm (fun s => canonicalFundamentalForm (g s)) A u := by
  refine ⟨fun h => (regular_current_iff_invariant b hm hT hA hmet).mpr ?_, fun h σ _ => h σ⟩
  exact fun σ hσ => h σ (ambient_test hw hn hg σ hσ)

variable [T2Space U] [SigmaCompactSpace U]

/-- The scalar equation in the given affine family, with initial trace
tested against locally ambient forms away from the singular set. -/
def AmbientSolution (w : Y → β → ℂ) (p : U → Y) (T : ℝ)
    (A χ : DifferentialForm II U 2) (μ : Measure U)
    (φ : ℝ → C^∞⟮II, U; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II U) (u : U → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
    (fun a : ℝ × U => φ a.1 a.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a c : ℝ, 0 < a → a ≤ c → c < T → ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |φ s x| ≤ L) ∧
  (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
    canonicalFundamentalForm (g s) =
      A + s • χ + manifoldDdc J (φ s) (φ s).contMDiff) ∧
  (∀ s ∈ Ioo 0 T, kahlerVolume (g s) = μ.withDensity
    (fun y => ENNReal.ofReal (Real.exp (deriv (fun a => φ a y) s / 2)))) ∧
  UpperSemicontinuous u ∧ (∃ L, ∀ y, |u y| ≤ L) ∧
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  let n := Module.finrank ℂ E
  ∃ m : ℕ, ∃ b : Module.Basis (Fin (n * 2)) ℝ E, ∃ hm : m + 2 = n * 2,
    AmbientCurrentTests w p b hm (fun s => canonicalFundamentalForm (g s)) A u

/-- The initial trace is the only clause that changes. -/
theorem ambient_solution_iff [T2Space Y] (hw : RatioPatches w) (hn : ∀ y, w y ≠ 0)
    (hg : AnalyticGerms E w p) {T : ℝ} (hT : 0 < T)
    {A χ : Form E U 2} (hA : IsClosedReal11 A) {μ : Measure U}
    {φ : ℝ → C^∞⟮II, U; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II U} {u : U → ℝ} :
    AmbientSolution w p T A χ μ φ g u ↔ AffineSolution T A χ μ φ g u := by
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  constructor
  · rintro ⟨hs, hb, hω, hv, hu, hL, m, b, hm, h⟩
    exact ⟨hs, hb, hω, hv, hu, hL, m, b, hm,
      (ambient_current_iff hw hn hg b hm hT hA (fun s h' => (hω s h').1)).mp h⟩
  rintro ⟨hs, hb, hω, hv, hu, hL, m, b, hm, h⟩
  exact ⟨hs, hb, hω, hv, hu, hL, m, b, hm, fun σ _ => h σ⟩

end MMPCheck
end
