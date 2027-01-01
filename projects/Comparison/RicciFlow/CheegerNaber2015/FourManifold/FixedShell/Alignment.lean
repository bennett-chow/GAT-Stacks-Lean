/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedShell.Partial
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Compact
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.RoundBand

/-! Pulling C¹ comparison metrics through exact smooth coordinates on an open model shell. -/
noncomputable section
open Set Manifold Metric Filter Metric.SplitCone
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {Q : RoundSphereQuotient V 3} {N : Type*} [MetricSpace N]
  [ChartedSpace V N] [IsManifold (𝓡 4) ∞ N] {q : SmoothRiemannianMetric (𝓡 4) N}
  {A : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) N ∞}
  (hA : ∀ z ∈ A.source, ∀ u v : TangentSpace J z,
    q.inner (A z) (mfderiv J (𝓡 4) A z u) (mfderiv J (𝓡 4) A z v) =
      (smoothConeMetric Q.gQuot).inner z u v)

include hA

/-- The bilinear norm estimate is preserved under the isometric partial shell coordinates. -/
theorem isRoundShellMetricApproximation_partial_comp {X : Type*} [TopologicalSpace X]
    [ChartedSpace V X] [IsManifold (𝓡 4) ∞ X] (g : SmoothRiemannianMetric (𝓡 4) X)
    (e : PartialDiffeomorph (𝓡 4) (𝓡 4) N X ∞) {ε : ℝ} (he : IsMetricApproximation q g e ε) :
    IsRoundShellMetricApproximation Q g (A.trans e) ε := by
  intro z hz u v
  have hd := mfderiv_comp (f := (A : _ → _)) (g := (e : _ → _)) z
    (e.mdifferentiableAt (by simp) hz.2) (A.mdifferentiableAt (by simp) hz.1)
  have h := he (A z) hz.2 (mfderiv J (𝓡 4) A z u) (mfderiv J (𝓡 4) A z v)
  change |g.inner (e (A z)) (mfderiv J (𝓡 4) (e ∘ A) z u) (mfderiv J (𝓡 4) (e ∘ A) z v) -
    _| ≤ _
  rw [hd]
  simpa only [ContinuousLinearMap.comp_apply,hA z hz.1] using h

/-- Both derivatives in the compact C¹ comparison are preserved by exact smooth shell
coordinates. The coefficient identity holds on a neighborhood of every compact test point. -/
theorem hasC1PullbackConvergence_partial_comp {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace V (X i)] [∀ i, IsManifold (𝓡 4) ∞ (X i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (X i))
    (e : ∀ i, PartialDiffeomorph (𝓡 4) (𝓡 4) N (X i) ∞) {K : Set N}
    (h : HasC1PullbackConvergence q g (fun i => e i) K) {L : Set (positiveRadius × Q.Q)}
    (hL : L ⊆ A.source) (hm : MapsTo A L K) :
    HasC1PullbackConvergence (smoothConeMetric Q.gQuot) g (fun i => A.trans (e i)) L := by
  intro θ O B hO hθ hc hBO hBL
  let O' := O ∩ θ ⁻¹' A.source
  have ho : IsOpen O' := hθ.continuousOn.isOpen_inter_preimage hO A.open_source
  have hb : B ⊆ O' := fun x hx => ⟨hBO hx,hL (hBL hx)⟩
  have ht := h (A ∘ θ) O' B ho
    (A.contMDiffOn_toFun.comp (hθ.mono inter_subset_left) fun _ hx => hx.2)
    hc hb (hm.comp hBL)
  have heq (x : V) (hx : x ∈ O') :
      pullbackMetricCoefficients q (A ∘ θ) x =
        pullbackMetricCoefficients (smoothConeMetric Q.gQuot) θ x := by
    ext u v
    rw [pullbackMetricCoefficients_apply,pullbackMetricCoefficients_apply,
      mfderiv_comp x (A.mdifferentiableAt (by simp) hx.2)
        ((hθ.contMDiffAt (hO.mem_nhds hx.1)).mdifferentiableAt (by simp))]
    exact hA _ hx.2 _ _
  have hg x (hx : x ∈ B) : pullbackMetricCoefficients q (A ∘ θ) =ᶠ[𝓝 x]
      pullbackMetricCoefficients (smoothConeMetric Q.gQuot) θ :=
    Filter.eventually_of_mem (ho.mem_nhds (hb hx)) heq
  exact ⟨ht.1.congr_right (fun x hx => heq _ (hb hx)),
    ht.2.congr_right (fun x hx => (hg _ hx).fderiv_eq)⟩

end DifferentialGeometry.FourManifold
