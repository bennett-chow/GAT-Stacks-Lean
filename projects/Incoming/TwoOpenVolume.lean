/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import TwoOpenVolumeInputs
import AmbientCeiling
import ResolutionMoment

/-! # One time-independent volume bound on the lift of the prescribed flow -/

noncomputable section

open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

open ComplexManifold.PotentialCurrent DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- Identical regular metrics and equality of the maps imply equality
of the pulled metrics, without an independent comparison constant. -/
theorem same_lift_metric {D Ω O : Type} [TopologicalSpace D] [TopologicalSpace Ω]
    [TopologicalSpace O] [ChartedSpace E D] [ChartedSpace E Ω] [ChartedSpace E O]
    [IsManifold IC ∞ D] [IsManifold IC ∞ Ω] [IsManifold IC ∞ O] [T2Space Ω]
    (b : Ω ≃ₘ⟮II, II⟯ D) (j : D → O) (j' : Ω → O) (hj : ContMDiff II II ∞ j)
    (he : ∀ x, j (b x) = j' x)
    {k : SmoothRiemannianMetric II O} {γ : SmoothRiemannianMetric II D}
    {g : SmoothRiemannianMetric II Ω} (hγ : nativeDiscPointIsometry γ k j)
    (hg : nativeDiscPointIsometry g k j') :
    Diffeomorph.pullbackMetricCross γ b = g := by
  have eq : j ∘ b = j' := funext he
  subst j'
  apply SmoothRiemannianMetric.ext_inner
  intro x v u
  rw [Diffeomorph.pullbackMetricCross_inner, hγ, hg,
    mfderiv_comp x (hj.mdifferentiable (by simp) _) (b.contMDiff.mdifferentiable (by simp) x)]
  rfl

variable (N M : Type) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M]

set_option maxHeartbeats 1200000 in
-- The Borel instances on the two opens are inferred from different carriers.
/-- Fix the target measure first and transfer the adapted volume, with
its higher moment, to the very metric used in the outgoing comparison. -/
theorem two_open_volume : TwoOpenVolume (E := E) N M := by
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro Y I J _ _ _ _ w P V _ _ _ _ p r hp hr B A hB hA i hi ι emb lab β k repr θ push
    h m hm hpos higher D Ω _ _
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let : MeasurableSpace Ω := borel Ω
  let : BorelSpace Ω := ⟨rfl⟩
  intro b hb compat H hH
  obtain ⟨pos, bound⟩ := ambient_ceiling (E := E) N M P p r hp hr B A hB hA i hi ι emb lab
    k repr θ push D Ω b hb compat H hH
  obtain ⟨W, s, hs, lp, cont, pw, _, _, transfer⟩ :=
    resolution_moment E N M ι emb h m hm hpos θ higher D Ω b H bound
  refine ⟨pos, ?_⟩
  intro O _ _ _ j j' hj he metric γ g hγ hg a ha μ fin hmajor
  obtain ⟨fin', major⟩ := transfer γ a ha fin hmajor
  refine ⟨W, s, hs, lp, cont, pw, a, ha, fin', ?_⟩
  filter_upwards [major] with t ht
  rw [same_lift_metric b j j' hj he (hγ t) (hg t)] at ht
  exact ht

end MMPCheck.Projective
end
