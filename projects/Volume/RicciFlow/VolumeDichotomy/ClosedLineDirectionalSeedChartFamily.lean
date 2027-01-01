/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineDirectionalCompactSeed
import RicciFlow.VolumeDichotomy.ClosedLineLaterDirectionalPairing

/-! # The earlier directional derivative as a compact test family

The actual closed directional derivative pulls back to a family smooth on a tail,
with one compact support and one signed limit. Zero extension of those pullbacks
recovers the physical derivative everywhere on each late row.
-/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- These are precisely the earlier data for heat propagation of a signed
directional derivative of a compactly supported test on a prescribed chart. -/
theorem closedLine_directional_seed_chart_family (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (g : SmoothRiemannianMetric (𝓡 d) M) (e : ℕ → M → N)
    (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i)) (hin : ∀ i, Injective (e i))
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e i) (he i)) g g)
    (Y : ℕ → N → ℝ) (u a : M → ℝ) (hY : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Y i))
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) (ha : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ a) (hC : HasCompactSupport a)
    (hj : ∀ x : M, MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) x).target
      (fun i => scalarOnE (I := 𝓡 d) x (Y i ∘ e i)) (scalarOnE (I := 𝓡 d) x u)) :
    let f i := (e i).extend a 0
    let D i (z : N) := (G i).inner z (gradientFun (G i) (Y i) z) (gradientFun (G i) (f i) z)
    let v (x : M) := g.inner x (gradientFun g u x) (gradientFun g a x)
    (∀ᶠ i in atTop, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (D i ∘ e i) ∧ (e i).extend (D i ∘ e i) 0 = D i ∧
      ∀ x ∉ tsupport a, D i (e i x) = 0) ∧
      TendstoLocallyUniformly (fun i => D i ∘ e i) v atTop := by
  intro f D v
  have hf (i : ℕ) := closedLine_compact_chart_seed_smooth (e i) (he i) (hin i) ha hC
  have hfe (i : ℕ) : f i ∘ e i = a := funext ((hin i).extend_apply a 0)
  constructor
  · filter_upwards [hY] with i hi
    have hD : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (D i) := contMDiff_g_inner_of_smooth_sections (G i)
      ⟨_,gradientFun_smooth (G i) hi⟩ ⟨_,gradientFun_smooth (G i) (hf i)⟩
    let m := localPullMetric (G i) (e i) (he i)
    let w (z : M) := m.inner z (gradientFun m (Y i ∘ e i) z) (gradientFun m a z)
    have h := closedLine_directional_derivative_of_extended_compact_seed
      (G i) (e i) (he i) (hin i) (Y i) hi a ha hC
    have h₁ : D i = (e i).extend w 0 := h.1
    have h₂ : D i ∘ e i = w := by rw [h₁]; exact funext ((hin i).extend_apply w 0)
    refine ⟨hD.comp (he i).contMDiff, ?_, ?_⟩
    · rw [h₂, ← h₁]
    · intro x hx
      exact (congrFun h₂ x).trans (h.2 x hx)
  · apply closedLine_actual_later_gradient_pairing G g e he hg ![Y, f] ![u, a]
    · filter_upwards [hY] with i hi j
      fin_cases j <;> first | exact hi | exact hf i
    · intro j
      fin_cases j <;> first | exact hu | exact ha
    · intro j x
      fin_cases j
      · exact hj x
      · change MapCInfConvergenceOnCompacts _ (fun i => scalarOnE (I := 𝓡 d) x (f i ∘ e i)) _
        simp_rw [hfe]
        exact mapCInfConvergence_const _

end RicciFlow.VolumeDichotomy
