/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import RestartUpperInputs
import BallInputDensity
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeDet

/-! # The upper distance estimate from volume domination and a horizontal bound -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮II, G; ℝ⟯

open DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

/-- Compare two metrics using the lower tensor bound and the physical
volume ratio in one real basis. -/
def DensityCeiling (h g : SmoothRiemannianMetric II G) : Prop :=
  ∀ x : G, ∀ c : ℝ, 0 < c →
    (∀ v : TangentSpace II x, c * h.inner x v v ≤ g.inner x v v) →
    ∀ v : TangentSpace II x, g.inner x v v ≤
      riemannianVolumeDensity h g x ^ 2 / c ^ Module.finrank ℝ E * c * h.inner x v v

/-- The lift is fixed before taking the scalar limit. The comparison
at positive time uses distances in V, including paths that leave the image. -/
def DominatedUpper (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (G V : Type)
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] : Prop :=
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  ∀ (j : G → V) (hj : nativeDiscPointForward E j)
    {T : ℝ} (_ : 0 < T)
    {A χ : DifferentialForm 𝓘(ℝ, E) V 2} {μ : Measure V}
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V},
    PositiveSolution T A χ μ φ g →
    ∀ (g₀ h : SmoothRiemannianMetric 𝓘(ℝ, E) G) (U : G → ℝ) (hU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ U),
    CanonicalKahler.Hermitian g₀ →
    canonicalFundamentalForm g₀ =
      DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj.1) A +
      manifoldDdc (canonicalRealTangentJ (E := E) (M := G)) U hU →
    (∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : G, |φ t (j x) - U x| ≤ ε t) →
    ∀ (r : SmoothRiemannianMetric 𝓘(ℝ, E) G) (m : G → ℝ),
    Continuous m → (∀ x, 0 < m x) →
    ∀ (k : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) G), nativeDiscPointTransport j g k →
    (∃ D : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      riemannianVolumeMeasure 𝓘(ℝ, E) G (k t) ≤
        ENNReal.ofReal (Real.exp D / ((Module.finrank ℂ E).factorial : ℝ)) • adaptedVolume r m) →
    (∀ K : Set G, IsCompact K → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        c * h.inner x v v ≤ (k t).inner x v v) →
    PairUpper (fun t x y => (riemannianEDistOf (g t) (j x) (j y)).toReal)
      (fun x y => (riemannianEDistOf g₀ x y).toReal)

end MMPCheck.Projective
end
