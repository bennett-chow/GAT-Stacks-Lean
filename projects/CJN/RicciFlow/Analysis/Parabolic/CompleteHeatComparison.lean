/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.CompleteRicciCutoffs
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.CompleteHeatComparison

/-!
# Complete-manifold heat comparison and uniqueness

The maximum principle uses constructed parabolic cutoffs on a complete connected
manifold of dimension at least two with a global Ricci lower bound. Comparison
requires a bounded-above difference; uniqueness requires a bounded difference.
Time derivatives within the closed time slab retain its terminal endpoint.
-/

noncomputable section
namespace DifferentialGeometry.Analysis.Parabolic
open Bundle _root_.Manifold Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem nonpositive_of_complete_heat_subsolution
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (a : ℝ) (ha : 0 < a)
    (hRic : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * a))
    (T : ℝ) (hT : 0 < T) (u : ℝ → M → ℝ) (C : ℝ)
    (hcont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (htime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hspace : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hinit : ∀ x, u 0 x ≤ 0)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ C)
    (hheat : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      derivWithin (fun s => u s x) (Icc 0 T) t -
        laplacian (LeviCivita g) g (u t) x ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ 0 := by
  apply nonpositive_of_heat_subsolution_and_cutoffs
    (stationaryMetricFamily g) T hT u C hcont htime hspace hinit hbound
  · intro t ht hp x
    simpa only [parabolicOperatorWithDrift, heatOperatorWithDrift_zero_drift,
      heatOperator_eq_laplacianAt, laplacianAt, stationaryMetricFamily,
      LeviCivita_eq_leviCivitaConnectionOfMetric] using hheat t ht hp x
  · intro o
    exact nonempty_stationary_parabolicBarrierCutoffSequence g hg hn o a ha hRic T
/-- Comparison of smooth sub- and supersolutions whose difference is bounded above. -/
theorem le_of_complete_heat_subsolution_supersolution
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (a : ℝ) (ha : 0 < a)
    (hRic : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * a))
    (T : ℝ) (hT : 0 < T) (u v : ℝ → M → ℝ) (C : ℝ)
    (hucont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc 0 T ×ˢ univ))
    (hutime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hvtime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 T) t)
    (huspace : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hvspace : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t))
    (hinit : ∀ x, u 0 x ≤ v 0 x)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, u t x - v t x ≤ C)
    (hheat : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      derivWithin (fun s => u s x) (Icc 0 T) t - laplacian (LeviCivita g) g (u t) x ≤
      derivWithin (fun s => v s x) (Icc 0 T) t - laplacian (LeviCivita g) g (v t) x) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ v t x := by
  have H := nonpositive_of_complete_heat_subsolution g hg hn a ha hRic T hT
    (fun t x => u t x - v t x) C (hucont.sub hvcont)
    (fun t ht hp x => (hutime t ht hp x).sub (hvtime t ht hp x))
    (fun t ht hp => (huspace t ht hp).sub (hvspace t ht hp))
    (fun x => sub_nonpos.mpr (hinit x)) hbound
  apply fun t ht x => sub_nonpos.mp (H ?_ t ht x)
  intro s hs hp y
  rw [derivWithin_fun_sub (hutime s hs hp y) (hvtime s hs hp y),
    laplacian_sub_at (LeviCivita g) g
      (Eventually.of_forall ((huspace s hs hp).mdifferentiable (by simp)))
      (Eventually.of_forall ((hvspace s hs hp).mdifferentiable (by simp)))
      ((gradientFun_contMDiffAt g (huspace s hs hp).contMDiffAt).mdifferentiableAt (by simp))
      ((gradientFun_contMDiffAt g (hvspace s hs hp).contMDiffAt).mdifferentiableAt (by simp))]
  linarith only [hheat s hs hp y]

/-- Smooth heat solutions with bounded difference and the same initial values coincide. -/
theorem eq_of_complete_heat_solutions
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (a : ℝ) (ha : 0 < a)
    (hRic : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * a))
    (T : ℝ) (hT : 0 < T) (u v : ℝ → M → ℝ) (C : ℝ)
    (hucont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc 0 T ×ˢ univ))
    (hutime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hvtime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 T) t)
    (huspace : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hvspace : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t))
    (hinit : ∀ x, u 0 x = v 0 x)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, |u t x - v t x| ≤ C)
    (huheat : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      derivWithin (fun s => u s x) (Icc 0 T) t = laplacian (LeviCivita g) g (u t) x)
    (hvheat : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      derivWithin (fun s => v s x) (Icc 0 T) t = laplacian (LeviCivita g) g (v t) x) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x := by
  have hle := le_of_complete_heat_subsolution_supersolution g hg hn a ha hRic T hT
    u v C hucont hvcont hutime hvtime huspace hvspace (fun x => (hinit x).le)
    (fun t ht x => (le_abs_self _).trans (hbound t ht x))
    (fun t ht hp x => by simp only [huheat t ht hp x, hvheat t ht hp x, sub_self, le_refl])
  have hge := le_of_complete_heat_subsolution_supersolution g hg hn a ha hRic T hT
    v u C hvcont hucont hvtime hutime hvspace huspace (fun x => (hinit x).ge)
    (fun t ht x => by linarith [(abs_le.mp (hbound t ht x)).1])
    (fun t ht hp x => by simp only [huheat t ht hp x, hvheat t ht hp x, sub_self, le_refl])
  exact fun t ht x => (hle t ht x).antisymm (hge t ht x)

end DifferentialGeometry.Analysis.Parabolic

end
