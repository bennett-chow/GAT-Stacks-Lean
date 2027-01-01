/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted application of the trace estimate to the two covers.
-/
import RegularTraceApplication
import GlobalChartMeans
import PulledCover

/-! # The uniform trace with the two geometric endpoint forms

The first cover is on the contraction target and the second is on
the outgoing variety. Each gives one closed semipositive form on
the resolution. Their sum supplies all the smooth test inequalities.
-/

noncomputable section
open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)
variable {N : Type} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

open Projective
local notation "IC" => 𝓘(ℂ, E)

/-- Neither an averaging family nor positivity of the resolution
pullbacks is needed as a separate hypothesis. -/
theorem regular_cover_trace (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω]
    {Y X α β ι κ : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {f : Y → α → ℂ} {g' : X → β → ℂ}
    {P : KahlerCover f ι} {Q : KahlerCover g' κ} {p : M → Y} {q : M → X}
    (hp : Continuous p) (hq : Continuous q)
    (hY : ∀ x z, ProjectiveGerm f (p x) z → ContMDiffAt IC 𝓘(ℂ) ∞ (z ∘ p) x)
    (hX : ∀ x z, ProjectiveGerm g' (q x) z → ContMDiffAt IC 𝓘(ℂ) ∞ (z ∘ q) x)
    {A B : Form E M 2} (ha : ModelsCover P p A) (hb : ModelsCover Q q B)
    {T L : ℝ} (hT : 0 < T) (ht : T < L) (χ : Form E Ω 2) (b₁ : C^∞⟮II, M; ℝ⟯)
    (ℓ : C^∞⟮II, Ω; ℝ⟯) (hk : ∀ z : ℝ, IsCompact {x | z ≤ ℓ x}) (hn : ∀ x, ℓ x ≤ 0)
    {μ : Measure Ω} {φ : ℝ → C^∞⟮II, Ω; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II Ω}
    {U : M → ℝ} (hU : Continuous U)
    (h₀ : SmoothRiemannianMetric II N) (D : TopologicalSpace.Opens N)
    (e : Ω ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ D) {G : ℝ → N → ℝ} {U₀ : N → ℝ}
    (he : ∀ t ∈ Ioo 0 T, ∀ x, φ t x = G t (e x))
    (hu : ∀ x : Ω, U x = U₀ (e x))
    (trace : Tendsto (fun t => eLpNorm (G t - U₀) 1 (riemannianVolumeMeasure II N h₀))
      (𝓝[>] 0) (𝓝 0))
    (hnull : riemannianVolumeMeasure II M h (Ω : Set M)ᶜ = 0) :
    let i := (Subtype.val : Ω → M)
    let R := fun w : Form E M 2 => pullback i contMDiff_subtype_val w
    R B = R A - (2 * T) • ((-(1 / 2 : ℝ)) • χ) +
      manifoldDdc J (b₁ ∘ i) (b₁.contMDiff.comp contMDiff_subtype_val) →
    (∀ x, SemiposAt (manifoldDdc J ℓ ℓ.contMDiff + (1 : ℝ) • R B) x) →
    PositiveSolution L (R A) χ μ φ g →
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : Ω, |φ t x - U x| ≤ ε t := by
  exact regular_trace_application h hh Ω A B ha.1 hb.1
    (cover_semipos hp hY ha) (cover_semipos hq hX hb) hT ht χ b₁ ℓ hk hn hU h₀ D e he hu
    trace hnull (global_chart_means h ((cover_potentials hp ha).add (cover_potentials hq hb)))

end MMPCheck
end
