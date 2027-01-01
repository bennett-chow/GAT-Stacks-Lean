/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison with the scalar equation on the outgoing regular model.
-/
import CoverGauge
import RegularCoverTrace
import ResolutionPositive

/-! # The trace of the prescribed solution after lifting the labels

Use the solution on the entire regular model. Its pullback by the
lift of the common labels solves the equation with the restricted
initial form. The supplied equality of classes gives the global
correction at the second endpoint. Only the uniform estimate for the
original normalized potential is asserted.
-/

noncomputable section
open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.DifferentialForm (pullback)
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck
open Projective
attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M V N S : Type}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    [TopologicalSpace S] [ChartedSpace E S]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

set_option maxHeartbeats 1400000 in
-- Three different manifolds carry the initial trace, solution and comparison volume.
/-- The bound is uniform in all resolution labels for the same time variable
and the same potentials as on the outgoing variety. -/
theorem lifted_cover_trace (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω] [ConnectedSpace Ω]
    (c : Ω ≃ₘ⟮IC, IC⟯ S) (k : S → V)
    (hk : nativeDiscPointForward E k) (hp : nativeDiscPrincipalRange E (range k))
    {X Y Z α ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Fintype α] [DecidableEq α] {n : ℕ}
    (p : X → Z) (f : X → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f) {w : Y → α → ℂ}
    {P : KahlerCover w ι} {Q : KahlerCover (fun x => (f x).rep) κ}
    (pM : M → Y) (qM : M → X) (lab₀ : V → Y) (lab : V → X)
    (cp : Continuous pM) (cq : Continuous qM) (cl₀ : Continuous lab₀) (cl : Continuous lab)
    (hY : ∀ x z, ProjectiveGerm w (pM x) z → ContMDiffAt IC 𝓘(ℂ) ∞ (z ∘ pM) x)
    (hX : ∀ x z, ProjectiveGerm (fun y => (f y).rep) (qM x) z →
      ContMDiffAt IC 𝓘(ℂ) ∞ (z ∘ qM) x)
    (compat₀ : ∀ x : Ω, lab₀ (k (c x)) = pM x.val)
    (compat : ∀ x : Ω, lab (k (c x)) = qM x.val)
    {A₀ B₀ χ : Form E V 2} (ha : ModelsCover P lab₀ A₀) (hb : ModelsCover Q lab B₀)
    {B : Form E M 2} (hB : ModelsCover Q qM B)
    {T L : ℝ} (hT : 0 < T) (ht : T < L)
    (hclass : let H := ambientDdc (F := E) p f hf (p ∘ lab)
              H.mkQ B₀ = H.mkQ A₀ + T • H.mkQ χ)
    (ℓ : C^∞⟮II, Ω; ℝ⟯) (hkℓ : ∀ z : ℝ, IsCompact {x | z ≤ ℓ x}) (hn : ∀ x, ℓ x ≤ 0)
    (hpole : ∀ x, SemiposAt (manifoldDdc J ℓ ℓ.contMDiff +
      (1 : ℝ) • pullback (Subtype.val : Ω → M) contMDiff_subtype_val B) x)
    {μ : Measure V} {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II V}
    (sol : PositiveSolution L A₀ χ μ φ g)
    {U : M → ℝ} (hU : Continuous U)
    (h₀ : SmoothRiemannianMetric II N) (D : TopologicalSpace.Opens N)
    (e : Ω ≃ₘ⟮IC, IC⟯ D) {G : ℝ → N → ℝ} {U₀ : N → ℝ}
    (he : ∀ t ∈ Ioo 0 T, ∀ x, φ t (k (c x)) = G t (e x))
    (hu : ∀ x : Ω, U x = U₀ (e x))
    (trace : Tendsto (fun t => eLpNorm (G t - U₀) 1 (riemannianVolumeMeasure II N h₀))
      (𝓝[>] 0) (𝓝 0))
    (hnull : riemannianVolumeMeasure II M h (Ω : Set M)ᶜ = 0) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : Ω, |φ t (k (c x)) - U x| ≤ ε t := by
  obtain ⟨A, ⟨hA, _⟩, _⟩ := pulled_cover P cp hY
  have hj : ContMDiff IC IC ∞ (k ∘ c) := hk.1.comp c.contMDiff
  obtain ⟨eA, _, b₁, hend⟩ :=
    cover_gauge p f hf lab qM cq hX Ω (k ∘ c) hj compat A B A₀ B₀ χ T
      hclass cl pM lab₀ cp cl₀ compat₀ hA ha hB hb
  obtain ⟨g', _, sol', _, _⟩ := resolution_positive c k hk hp sol
  rw [← eA] at sol'
  exact regular_cover_trace h hh Ω cp cq hY hX hA hB hT ht
    (pullback (k ∘ c) (SchwarzPotential.contMDiff_real_of_complex hj) χ)
    b₁ ℓ hkℓ hn hU h₀ D e he hu trace hnull hend hpole sol'

end MMPCheck
end
