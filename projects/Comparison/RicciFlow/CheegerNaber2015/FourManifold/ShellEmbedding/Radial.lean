/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.RoundBand
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.OriginalLimit

/-! Radial identification of positive shells and control of the original pointed observations. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone HarmonicRadius
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z]

theorem mem_image_roundShell_of_radius (S : SmoothAngularLink 4 0 3 Z)
    (Q : RoundSphereQuotient V 3) {a b : ℝ} (ha : 0 < a) :
    letI := S.regionAtlas
    letI := S.linkAtlas
    ∀ (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q) (y : SplitCone 0 Z), a ≤ dist y vertex → dist y vertex ≤ b →
      y ∈ Subtype.val '' (roundRegularParameters S Q e '' roundShell Q a b) := by
  let := S.regionAtlas
  let := S.linkAtlas
  intro e y hy hy'
  have hr : dist y vertex = y.snd.radius := by
    rw [← (zeroIsometry Z).dist_eq,show zeroIsometry Z vertex = EuclideanCone.vertex from rfl,
      EuclideanCone.dist_vertex_right]; rfl
  let u : positiveRegion 0 Z := ⟨y,(mem_positiveRegion_iff y).mpr (ha.trans_le (hy.trans_eq hr))⟩
  let A := roundRegularParameters S Q e
  obtain ⟨w,hw⟩ := A.surjective u
  have hdist := roundRegularParameters_radius S Q e w
  change dist (A w).val vertex = w.1.val at hdist
  change A w = u at hw
  rw [hw] at hdist
  exact ⟨u,⟨w,⟨hy.trans_eq hdist,hdist.symm.trans_le hy'⟩,hw⟩,rfl⟩

/-- Original and marked distances to the center agree uniformly on every bounded original ball. -/
theorem eventually_radial_comparison {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)]
    {Y : Type*} [PseudoMetricSpace Y] {p : ∀ i, X i} {b : Y} (C : ExpandingPointedComparisons p b)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ x : X i, dist x (p i) ≤ B →
      |dist (C.map i x) b - dist x (p i)| < ε := by
  filter_upwards [C.radius_top.eventually_gt_atTop B,C.error_zero.eventually_lt_const hε]
    with i hR he x hx
  have h := C.distortion i x (hx.trans_lt hR) (p i) (mem_ball_self (C.radius_pos i))
  rw [C.base] at h
  exact h.trans_lt he

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]

/-- Agreement of the smooth round parameterization with both prescribed metric annuli.
The forward and inverse radial controls use the original Riemannian distance. -/
structure IsMarkedRoundShellApproximation (Q : RoundSphereQuotient V 3)
    (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (a b ε : ℝ)
    (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) : Prop where
  source : roundShell Q a b ⊆ e.source
  metric : IsRoundShellMetricApproximation Q g e ε
  forward : ∀ z ∈ roundShell Q a b,
    |(riemannianEDistOf g (e z) p).toReal - z.1.val| < ε
  capture : ∀ x : M, a ≤ (riemannianEDistOf g x p).toReal → (riemannianEDistOf g x p).toReal ≤ b →
    x ∈ e.target ∧ |(e.symm x).1.val - (riemannianEDistOf g x p).toReal| < ε

end DifferentialGeometry.FourManifold
