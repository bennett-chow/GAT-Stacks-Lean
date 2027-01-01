/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SmoothedNode
import CentralMesh
import ImplicitHorizontal

/-! # The horizontal estimate without a supplied grid or metric comparison at its nodes -/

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

open FCapacityPotentialRicciFlow
variable [TopologicalSpace S] [MeasurableSpace S] [T2Space S] [CompactSpace S] [BorelSpace S]
local notation "n" => Module.finrank ℝ E

/-- For each old input that occurs in the construction we use an
approximation of that one elliptic step. No limit or choice of mesh.
The initial input requires no positive mean margin. -/
def StepSmoothings (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S d)
    (H : Ω → Matrix ι ι ℂ) (e : Ω → Module.Basis ι ℂ E)
    (h : SmoothRiemannianMetric J B) (f : G → B)
    (L : ℝ → Λ → Real.LeviMean S) (σ μ : Measure Ω) (T : ℝ) (z : Ω → ℝ) : Prop :=
  ∀ s t : ℝ, s < t → t ∈ Ioc 0 T → ∀ w : Ω → ℝ,
    (s = 0 ∧ w = z ∨ 0 < s ∧ w ∈ (C.atTime H s).regularOutputs (L s)) →
    ∃ (v : S → ℝ) (V : ℕ → S → ℝ), Continuous v ∧ w = v ∘ C.inclusion ∧
      InteriorSequence (C.atTime H t) (L t) σ μ (t - s) v V ∧
      MetricSmoothing Ω (C.atTime H t) e h f V

/-- The prescribed path is used at every positive clock. Its initial
value and metric are the restart on the common regular open. -/
def CentralHorizontal (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S d) (H : Ω → Matrix ι ι ℂ)
    (e : Ω → Module.Basis ι ℂ E) (h : SmoothRiemannianMetric J B) (f : G → B)
    (L : ℝ → Λ → Real.LeviMean S) : Prop :=
  let F₀ := f ∘ (Subtype.val : Ω → G)
  CanonicalKahlerPotential.IsKahler h → ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  (∀ x, Function.Injective (mfderiv I J F₀ x)) →
  ∀ (κ a : ℝ), 0 ≤ κ → TargetCurvatureBound h κ → 0 < a → 0 < n →
  ∀ (q : SmoothRiemannianMetric I Ω), CanonicalKahlerPotential.IsKahler q →
  ∀ (W : Ω → ℝ), (∀ x, 0 < W x) →
  ∀ (hW : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.log (W x))) (A χ : Form E Ω 2),
    (∀ x v w, ((-(1 / 2 : ℝ)) • χ + manifoldDdc canonicalRealTangentJ _ hW) x ![v, w] =
      ricciFormAt q x v w) →
  ∀ (T b : ℝ), ComparisonPoles b A χ →
    (∀ s ∈ Ioc 0 T, CenteredChart (C.atTime H s) (A + s • χ) e ∧ IsClosedReal11 (A + s • χ)) →
  ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (σ : Measure Ω) (r : Ω → ℝ) (P : ℝ → Set (Ω → ℝ)) (m : ℝ → (Ω → ℝ) → Measure Ω)
    (φ D : ℝ → Ω → ℝ) (Q : ℝ → SmoothRiemannianMetric I Ω),
    let μ := adaptedVolume q W
    CentralData C H V L σ μ r P m T b φ D →
    StepSmoothings Ω C H e h f L σ μ T (φ 0) →
    (∀ s ∈ Icc 0 T, CanonicalKahler.Hermitian (Q s) ∧ ∃ hs : ContMDiff I 𝓘(ℝ) ∞ (φ s),
      canonicalFundamentalForm (Q s) = A + s • χ + manifoldDdc canonicalRealTangentJ _ hs) →
    (∀ s ∈ Ioc 0 T, kahlerVolume (Q s) =
      μ.withDensity (fun x => ENNReal.ofReal (Real.exp (D s x / 2)))) →
    (∀ x v, a * h.inner (F₀ x) (mfderiv I J F₀ x v) (mfderiv I J F₀ x v) ≤ (Q 0).inner x v v) →
    ∀ t ∈ Ioc 0 T, 2 * κ * t < a / n →
    ∀ x v, (a / n - 2 * κ * t) *
      h.inner (F₀ x) (mfderiv I J F₀ x v) (mfderiv I J F₀ x v) ≤ (Q t).inner x v v

end MMPCheck.Projective
end
