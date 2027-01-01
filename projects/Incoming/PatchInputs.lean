/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu initial-current restriction.
-/
import AmbientSolution
import ProperTrace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # The initial current tested on one ambient affine patch at a time

Take the original projective point space Y and its regular open immersion p.
Each test is a smooth form with compact support in a single ambient affine
chart. Its whole patch on Y is inside the regular locus. There is no
restriction on the behavior of the flow near the omitted points.
-/

noncomputable section
open Set Filter MeasureTheory Bundle IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.DifferentialForm (chartPullback contDiffOn_chartPullback)
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E V Y β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ V] [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    {m n : ℕ}
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- A single compact ambient test, recorded by its restriction. In the
ambient space the degree need not determine the type. The displayed
complex-linear factorization is through the original complex dimension. -/
def PatchTest (w : Y → β → ℂ) (p : V → Y) (σ : Form E V m) : Prop :=
  ∃ (x : V) (b : β),
    let c := chartAt E x
    let G := {j // j ≠ b} → ℂ
    let Z := fun y => affineRatios b (w y)
    let R := Z ∘ p ∘ c.symm
    ∃ (B : Set G) (η : G → G [⋀^Fin m]→L[ℝ] ℝ), IsOpen B ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (tsupport η ⊆ B) ∧
      (∀ z, ∃ (L : G →L[ℂ] E) (τ : E [⋀^Fin m]→L[ℝ] ℝ),
        (∀ v : Fin m → E, τ (fun i => Complex.I • v i) = τ v) ∧
        ∀ v : Fin m → G, η z v = τ (L ∘ v)) ∧
      (∀ y, w y b ≠ 0 → Z y ∈ B → ∃ u ∈ c.source, p u = y) ∧
      (∀ u, σ u ≠ 0 → w (p u) b ≠ 0 ∧ Z (p u) ∈ B) ∧
      ∀ z ∈ c.target, w (p (c.symm z)) b ≠ 0 → R z ∈ B →
        testPullback R η z = chartPullback c σ z

/-- The weak limit of the prescribed potential currents. The single
affine test is extended by zero. Only the support of its restriction is
integrated. No convergence of the values of the time-dependent potential
or choice of a time-dependent additive constant enters this hypothesis. -/
def PatchAttainment (w : Y → β → ℂ) (p : V → Y)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (A χ : Form E V 2) (φ : ℝ → C^∞⟮II, V; ℝ⟯) (u : Y → ℝ) : Prop :=
  ∀ σ : TestForm E V m, PatchTest w p σ.val →
    Tendsto (fun s => currentValue jPullbackSmooth b hm (A + s • χ) (φ s) σ.val)
      (𝓝[>] 0) (𝓝 (currentValue jPullbackSmooth b hm A (u ∘ p) σ.val))

/-- The restricted weak trace consumed by the incoming application. -/
def PatchRestriction (w : Y → β → ℂ) (p : V → Y) [T2Space Y] [T2Space V]
    [SecondCountableTopology V] : Prop :=
  RatioPatches w → (∀ y, w y ≠ 0) → Topology.IsOpenEmbedding p → AnalyticGerms E w p →
  ∀ {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    {T : ℝ}, 0 < T → ∀ (g : ℝ → SmoothRiemannianMetric II V) (A χ : Form E V 2)
      (φ : ℝ → C^∞⟮II, V; ℝ⟯) (u : Y → ℝ),
    UpperSemicontinuous u → (∃ C, ∀ y, |u y| ≤ C) →
    IsClosedReal11 A →
    (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
      canonicalFundamentalForm (g s) = A + s • χ +
        manifoldDdc (canonicalRealTangentJ (E := E) (M := V)) (φ s) (φ s).contMDiff) →
    PatchAttainment w p b hm A χ φ u →
    AmbientCurrentTests w p b hm (fun s => canonicalFundamentalForm (g s)) A (u ∘ p)

end MMPCheck.Projective
end
