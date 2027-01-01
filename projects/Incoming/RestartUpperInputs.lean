/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import OpenUpperInputs
import PositiveTranslate
import TransportKahler

/-! # From the prescribed restart to distances on the full positive manifold -/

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

/-- The lift is fixed before taking the scalar limit. The comparison
at positive time uses distances in V, including paths that leave the image. -/
def RestartUpper (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (G V : Type)
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] : Prop :=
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
    (∀ K : Set G, IsCompact K → ∃ L : ℝ, 0 < L ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        let w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j x v
        (g t).inner (j x) w w ≤ L * h.inner x v v) →
    PairUpper (fun t x y => (riemannianEDistOf (g t) (j x) (j y)).toReal)
      (fun x y => (riemannianEDistOf g₀ x y).toReal)

end MMPCheck.Projective
end
