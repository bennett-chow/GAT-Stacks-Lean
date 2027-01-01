/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ComparisonSobolevInputs

/-! # Sobolev control using positivity at the initial endpoint -/

open Set Filter MeasureTheory Manifold Bundle
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Only the initial form must be positive on a nonempty open. At the other
endpoint semipositivity everywhere on the compact model is sufficient. -/
def InitialSegmentSobolev (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω], Nonempty Ω →
    (∀ᵐ x ∂riemannianVolumeMeasure II M h, x ∈ Ω) →
  ∀ (W : M → ℝ) (p : ℝ), 1 < p → MemLp W (ENNReal.ofReal p) (riemannianVolumeMeasure II M h) →
    Continuous (fun x : Ω => W x) → (∀ x : Ω, 0 < W x) →
  ∀ (A B : Form E M 2), IsClosedReal11 A → IsClosedReal11 B →
    (∀ y, SemiposAt A y) → (∀ y, SemiposAt B y) →
    (∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, PosAt A y) →
  ∀ (g : ℝ → SmoothRiemannianMetric II Ω) (χ : Form E Ω 2) (F : ℝ → C^∞⟮II, Ω; ℝ⟯)
    (U : M → ℝ) (b : C^∞⟮II, M; ℝ⟯) (T : ℝ), 0 < T → Continuous U →
  ∀ (ε : ℝ → ℝ), Tendsto ε (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ t in 𝓝[>] 0, ∀ x : Ω, |F t x - U x| ≤ ε t) →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) →
    let j := (Subtype.val : Ω → M)
    let R := fun α : Form E M 2 => DifferentialForm.pullback j contMDiff_subtype_val α
    R B = R A + T • χ + manifoldDdc J (b ∘ j) (b.contMDiff.comp contMDiff_subtype_val) →
    (∀ t ∈ Ioo 0 T, canonicalFundamentalForm (g t) =
      R A + t • χ + manifoldDdc J (F t) (F t).contMDiff) →
    ComparisonPoles T (R A) χ →
    (let ν := (riemannianVolumeMeasure II Ω (h.restrictOpen Ω)).withDensity
        (fun x : Ω => ENNReal.ofReal (W x))
     ∃ c : ℝ, 0 < c ∧ IsFiniteMeasure (ENNReal.ofReal c • ν) ∧
       ∀ᶠ t in 𝓝[>] (0 : ℝ), riemannianVolumeMeasure II Ω (g t) ≤ ENNReal.ofReal c • ν) →
    ∃ S Q : ℝ, 0 < S ∧ 1 < Q ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), OutgoingSobolev (g t) S Q

end MMPCheck.Projective
