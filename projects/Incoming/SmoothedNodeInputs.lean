/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import InteriorSelection
import CenteredMetric
import PointwiseRecovery

/-! # An actual implicit node from the scalar and geometric smoothings -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Matrix ComplexOrder
local notation "d" => Module.finrank ℂ E
local notation "ι" => Fin d

variable {S Λ : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩

/-- Compact estimates over the very same functions used in the
interior scalar construction. The chart background may be thickened. -/
def MetricSmoothing (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S d)
    (e : Ω → Module.Basis ι ℂ E) (h : SmoothRiemannianMetric J B) (f : G → B)
    (V : ℕ → S → ℝ) : Prop :=
  ∃ (a b c D M : ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u err : ℕ → G → ℝ),
    0 ≤ a ∧ 0 ≤ b ∧ 0 < c ∧ 0 ≤ D ∧ 0 ≤ M ∧
    (∀ j, SmoothingStep (g j) h f a b c D M (u j) (err j)) ∧
    Tendsto (fun j => ∫ x, err j x ∂(vol (g j))) atTop (𝓝 0) ∧
    ∀ x : Ω, ∃ A : ℕ → Matrix ι ι ℂ, Tendsto A atTop (𝓝 (C.background x)) ∧
      ∀ᶠ j in atTop, FrameQuadratic (e x) (g j) x.val (C.jetMatrix x (V j) (A j))

variable [TopologicalSpace S] [MeasurableSpace S] [T2Space S] [CompactSpace S] [BorelSpace S]

/-- A fixed old value can have many presentations and approximations.
The output is the given solution of the implicit measure equation. -/
def SmoothedNode (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S d)
    (e : Ω → Module.Basis ι ℂ E) (h : SmoothRiemannianMetric J B) (f : G → B)
    (A : Form E Ω 2) (L : Λ → Real.LeviMean S) (σ μ : Measure Ω)
    [μ.IsOpenPosMeasure] (r : Ω → ℝ) (P : Set (Ω → ℝ)) (m : (Ω → ℝ) → Measure Ω) : Prop :=
  CanonicalKahlerPotential.IsKahler h → ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  ∀ κ : ℝ, 0 ≤ κ → TargetCurvatureBound h κ →
  CenteredChart C A e → IsClosedReal11 A →
  ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W],
    C.HasStokesModel W L σ P m → C.HasVolumeFrame σ μ r →
  ∀ u ∈ C.regularOutputs L, ∀ (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (q : SmoothRiemannianMetric I Ω), CanonicalKahler.Hermitian q →
    canonicalFundamentalForm q = A + manifoldDdc canonicalRealTangentJ u hu →
    kahlerVolume q = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (C.volumeSpeed r u x / 2))) →
  ∀ (t : ℝ) (v : S → ℝ) (V : ℕ → S → ℝ), 0 < t → Continuous v →
    InteriorSequence C L σ μ t v V → MetricSmoothing Ω C e h f V →
  ∀ w, SolvesExponentialStep P m μ t (v ∘ C.inclusion) w →
    ∃ (g : SmoothRiemannianMetric I Ω) (hw : ContMDiff I 𝓘(ℝ) ∞ w),
      CanonicalKahlerPotential.IsKahler g ∧
      canonicalFundamentalForm g = A + manifoldDdc canonicalRealTangentJ w hw ∧
      m w = kahlerVolume g ∧ ∃ δ : ℝ, 0 < δ ∧
        let F₀ := f ∘ (Subtype.val : Ω → G)
        ∀ x z, δ * h.inner (F₀ x) (mfderiv I J F₀ x z) (mfderiv I J F₀ x z) ≤ g.inner x z z

end MMPCheck.Projective
end
