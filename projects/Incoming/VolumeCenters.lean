/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted use of the volume of the outgoing regular locus.
-/
import LiftRange
import LabelEstimates
import OutgoingBalls

/-! # Uniform covers using the original volume on the entire regular locus

The volume need not first be written in coordinates on the common open.
Full measure and the regular inclusion transport the ball inequality to
that open. The target embedding is evaluated on its original point labels.
-/

noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck
open Projective

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ, F) ∞ Z]
    [T2Space Z] [SigmaCompactSpace Z] [ConnectedSpace Z] {G N P : Type} [TopologicalSpace G]
    [TopologicalSpace N] [MetricSpace P] [CompactSpace P]

private local instance : MeasurableSpace Z := borel Z
private local instance : BorelSpace Z := ⟨rfl⟩
private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, F)
local notation "vol" => riemannianVolumeMeasure II Z

/-- It suffices to dominate the original smooth volume on the regular
source. There is no mass hypothesis at any added completion point. -/
theorem volume_centers (g : ℝ → SmoothRiemannianMetric II Z) (k : G → Z)
    (hk : Topology.IsOpenEmbedding k) (hf : ∀ t, ∀ᵐ z ∂vol (g t), z ∈ range k)
    (e : P ≃ₜ N) (l : G → N) (D : N → N → ℝ)
    (hD : ∀ u v, dist (e.symm u) (e.symm v) = D u v)
    (B : ℝ → Slice.{0} P) (a : ∀ t, G → (B t).space)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (a t) ∧ DenseRange (a t) ∧
      (∀ x, (B t).map (a t x) = e.symm (l x)) ∧
      (∀ x y, dist (a t x) (a t y) = (riemannianEDistOf (g t) (k x) (k y)).toReal)) :
    let d := fun t x y => (riemannianEDistOf (g t) (k x) (k y)).toReal
    let D₀ := fun x y => D (l x) (l y)
    ∀ {Q : Type*} [MetricSpace Q] (j : N → Q), Continuous j → Function.Injective j →
    ∀ C : ℝ, 0 < C →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y, dist (j (l x)) (j (l y)) ≤ C * d t x y) →
    ∀ ν : Measure Z, IsFiniteMeasure ν →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), vol (g t) ≤ ν) →
    ∀ S q : ℝ, 0 < S → 1 < q →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), OutgoingSobolev (g t) S q) →
    PairUpper d D₀ → RegularCenters d D₀ := by
  intro d D₀ Q _ j cj ij C hC hor ν hν dom S q hS hq sob up
  let b := e.symm ∘ l
  have hv := fun t => lift_volume hk (vol (g t)) (hf t)
  have cov := outgoing_centers_of_sobolev (l := 𝓝[>] (0 : ℝ))
    (fun t => (B t).map) a b (j ∘ e) (cj.comp e.continuous) (ij.comp e.injective)
    (h.mono fun _ ht => ⟨ht.1, ht.2.1⟩)
    (h.mono fun t ht => ⟨(B t).continuous, ht.2.2.1⟩) C hC
    (by
      filter_upwards [h, hor] with t ht hh
      simpa only [Function.comp_apply, b, e.apply_symm_apply, ht.2.2.2, d] using hh)
    g k (fun t => (vol (g t)).comap k) (ν.comap k)
    (dom.mono fun t ht => (hv t).2 ν ht) (Eventually.of_forall fun t => (hv t).1)
    (by
      filter_upwards [h] with t ht
      intro x y
      rw [edist_dist, ht.2.2.2]
      exact ENNReal.ofReal_toReal_le)
    hS hq sob (by
      intro x y r hr
      filter_upwards [h, up x y r hr] with t ht hu
      simpa only [b, Function.comp_apply, hD, ht.2.2.2, d, D₀] using hu)
  intro r hr
  obtain ⟨n, u, he⟩ := cov r hr
  refine ⟨n, u, ?_⟩
  filter_upwards [h, he] with t ht hh
  intro x
  simpa only [ht.2.2.1, ht.2.2.2, b, Function.comp_apply, hD, d, D₀] using hh (a t x)

end MMPCheck
end
