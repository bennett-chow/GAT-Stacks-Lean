/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import TerminalDensity
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


open private open_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints

/-- Restrict both metrics to the same open. The tangent bases, hence
the two Gram matrices, agree with those used before restriction. -/
theorem open_density (D : TopologicalSpace.Opens N) [SigmaCompactSpace D]
    (h k : SmoothRiemannianMetric II N) (x : D) :
    riemannianVolumeDensity (h.restrictOpen D) (k.restrictOpen D) x =
      riemannianVolumeDensity h k (x : N) := by
  let b := Module.finBasis ℝ E
  have hg (g : SmoothRiemannianMetric II N) :
      MixedTrace.metricGram (g.restrictOpen D) x b = MixedTrace.metricGram g (x : N) b := by
    ext i j
    exact SmoothRiemannianMetric.restrictOpen_inner g D x (b i) (b j)
  rw [MixedTrace.riemannianVolumeDensity_eq_gram_ratio _ _ x b,
    MixedTrace.riemannianVolumeDensity_eq_gram_ratio h k (x : N) b, hg, hg]

/-- The two bounds use the same constants on every smaller regular
open carrying the actual smooth limit. -/
theorem terminal_open (D : TopologicalSpace.Opens N) [SigmaCompactSpace D]
    (h : SmoothRiemannianMetric II N) (B : Form E N 2) (W : N → ℝ)
    (g : ℝ → SmoothRiemannianMetric II N) (k : SmoothRiemannianMetric II D)
    {T c C : ℝ} (hk : CanonicalKahler.Hermitian k)
    (lim : ∀ (x : D) (v w : TangentSpace II x),
      Tendsto (fun t => ((g t).restrictOpen D).inner x v w) (𝓝[<] T) (𝓝 (k.inner x v w)))
    (delayed : ∀ᶠ t in 𝓝[<] T, ∀ x, riemannianVolumeDensity h (g t) x ≤ C * W x ∧
      ∀ v : TangentSpace II x, c * B x ![v, J x v] ≤ (g t).inner x v v) :
    (∀ x : D, riemannianVolumeDensity (h.restrictOpen D) k x ≤ C * W x) ∧
    ∀ x, SemiposAt (canonicalFundamentalForm k - c •
      DifferentialForm.pullback (Subtype.val : D → N) contMDiff_subtype_val B) x := by
  constructor
  · intro x
    refine le_of_tendsto (terminal_density (h.restrictOpen D) x (lim x)) ?_
    filter_upwards [delayed] with t ht
    rw [open_density]
    exact (ht x).1
  intro x v
  rw [form_sub_apply, form_smul_apply, open_pair,
    HolomorphicPullbackHarmonic.canonicalJ_restrictOpen D x v]
  have he := metricOfForm_of_hermitian hk x v v
  rw [HolomorphicPullbackHarmonic.canonicalJ_restrictOpen D x v] at he
  rw [← he]
  apply sub_nonneg.mpr
  refine ge_of_tendsto (lim x v v) ?_
  filter_upwards [delayed] with t ht
  rw [SmoothRiemannianMetric.restrictOpen_inner]
  exact (ht x).2 v

end MMPCheck
end
