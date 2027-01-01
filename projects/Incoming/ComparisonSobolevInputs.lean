/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import BallInputSobolev
import PolePullback

/-! # Outgoing Sobolev control with the poles of the volume comparison -/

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

/-- At each time use just a comparison pole of the affine class and the
bounded potential of the metric being tested. -/
def PoleCutoffs {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold 𝓘(ℂ, E) ∞ Z] [T2Space Z] [SigmaCompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (g : SmoothRiemannianMetric II Z) : Prop :=
  CanonicalKahlerPotential.IsKahler g →
    IsFiniteMeasure (riemannianVolumeMeasure II Z g) →
    ∀ (A χ : Form E Z 2) (T t : ℝ), t ∈ Ioo 0 T → ComparisonPoles T A χ →
    ∀ (φ : C^∞⟮II, Z; ℝ⟯) (B : ℝ), (∀ x, |φ x| ≤ B) →
      canonicalFundamentalForm g =
        A + t • χ + manifoldDdc J φ φ.contMDiff →
      let μ := riemannianVolumeMeasure II Z g
      ∃ η : ℕ → Z → ℝ, (∀ k, ContMDiff II 𝓘(ℝ) ∞ (η k) ∧ HasCompactSupport (η k)) ∧
        (∀ k x, η k x ∈ Icc (0 : ℝ) 1) ∧
        (∀ᵐ x ∂μ, Tendsto (fun k => η k x) atTop (𝓝 1)) ∧
        Tendsto (fun k => ∫ x, g.inner x (gradFun g (η k) x) (gradFun g (η k) x) ∂μ)
          atTop (𝓝 0)

/-- Use one transferred superlinear moment on the outgoing resolution.
The compact tests use the positive segment, while the capacity cutoffs
use the pole and potential before the endpoint correction. -/
def ComparisonSobolev (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω], Nonempty Ω →
    (∀ᵐ x ∂riemannianVolumeMeasure II M h, x ∈ Ω) →
  ∀ (W : M → ℝ) (p : ℝ), 1 < p → MemLp W (ENNReal.ofReal p) (riemannianVolumeMeasure II M h) →
    Continuous (fun x : Ω => W x) → (∀ x : Ω, 0 < W x) →
  ∀ (A B : Form E M 2), IsClosedReal11 A → IsClosedReal11 B →
    (∀ y, SemiposAt A y) → (∀ y, SemiposAt B y) →
    (∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, PosAt A y) →
    (∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, PosAt B y) →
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
