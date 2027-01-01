/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTimeLimit

/-! # Passing the positive Kähler chart identity to the terminal limit -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

/-- The changing positive chart may use a different extension
off its target. Require the true lower comparison at each
point, uniformly in the time variable near the endpoint. -/
def nativeDiscChartLimitContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (O U : Set E) (T : ℝ) (G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ)
    (H : E → E →L[ℝ] E →L[ℝ] ℝ),
    IsOpen U → U ⊆ O → ContDiffOn ℝ ∞ H U →
    (∀ᶠ t in 𝓝[<] T, ∃ Q, nativePositiveChart O Q ∧ EqOn Q (G t) O) →
    (∀ z ∈ U, ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ t in 𝓝[<] T, ∀ v, ‖v‖ ^ 2 ≤ R * G t z v v) →
    TendstoLocallyUniformlyOn G H (𝓝[<] T) U →
    TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ 1 (G t))
      (iteratedFDeriv ℝ 1 H) (𝓝[<] T) U →
    nativePositiveChart U H

open private metric_derivative from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection

/-- Use only pointwise comparisons and equality of germs on
the open set when taking the limit in the closedness identity. -/
theorem native_disc_chart_limit : nativeDiscChartLimitContract := by
  intro E _ _ O U T G H ho hsub hs hq hb hlim hd
  have hsm (z) (hz : z ∈ U) := hs.contDiffAt (ho.mem_nhds hz)
  have hu (z) (hz : z ∈ U) (a b : E) :
      Tendsto (fun t => G t z a b) (𝓝[<] T) (𝓝 (H z a b)) :=
    ((hlim.tendsto_at hz).eval_const a).eval_const b
  refine ⟨⟨ho, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz a b
    exact ((hsm z hz).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  · intro z hz a b
    apply tendsto_nhds_unique_of_eventuallyEq (hu z hz a b) (hu z hz b a)
    filter_upwards [hq] with t ht
    obtain ⟨Q, hp, he⟩ := ht
    rw [← he (hsub hz)]
    exact hp.1.2.2.1 z (hsub hz) a b
  · intro z hz a b
    apply tendsto_nhds_unique_of_eventuallyEq
      (hu z hz (Complex.I • a) (Complex.I • b)) (hu z hz a b)
    filter_upwards [hq] with t ht
    obtain ⟨Q, hp, he⟩ := ht
    rw [← he (hsub hz)]
    exact hp.1.2.2.2.1 z (hsub hz) a b
  · intro z hz a b u
    have hD (v w d : E) :
        Tendsto (fun t => fderiv ℝ (G t) z v w d) (𝓝[<] T) (𝓝 (fderiv ℝ H z v w d)) := by
      have h := (hd.tendsto_at hz).eval_const (fun _ => v)
      simp only [iteratedFDeriv_one_apply] at h
      exact (h.eval_const w).eval_const d
    simp only [metric_derivative H z ((hsm z hz).differentiableAt (by simp))]
    apply tendsto_nhds_unique_of_eventuallyEq (hD a b u)
      ((hD b a u).add (hD (Complex.I • u) a (Complex.I • b)))
    filter_upwards [hq] with t ht
    obtain ⟨Q, hp, he⟩ := ht
    have he' : Q =ᶠ[𝓝 z] G t := by
      filter_upwards [ho.mem_nhds hz] with y hy using he (hsub hy)
    have h := hp.1.2.2.2.2 z (hsub hz) a b u
    simp only [metric_derivative Q z ((hp.2 z (hsub hz)).1.differentiableAt (by simp))] at h
    rw [← he'.fderiv_eq]
    exact h
  intro z hz
  refine ⟨hsm z hz, ?_⟩
  intro v hv
  obtain ⟨R, hr, he⟩ := hb z hz
  have h : ‖v‖ ^ 2 ≤ R * H z v v :=
    ge_of_tendsto ((hu z hz v v).const_mul R) (he.mono fun _ ht => ht v)
  exact pos_of_mul_pos_right ((sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)).trans_le h)
    (zero_le_one.trans hr)

end DifferentialGeometry.PDE.RicciFlow
end
