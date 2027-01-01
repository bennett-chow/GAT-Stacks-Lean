/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MovingNodes
import RicciFlow.Analysis.Distribution.JointChart

/-! # Identifying the spatial entry of the block at a moving node -/

open Filter Set Function
open scoped ContDiff Topology RealInnerProductSpace

namespace MeasureTheory

variable {X E Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [MetricSpace Z]

/-- The metric identity uses a prescribed scalar potential f. Only the
actual parameter profiles have to give positive joint currents. -/
def HasPrescribedCharts (ν : Measure X) (μ : Measure E) (a : X → Z)
    (f : X → ℝ) (u : ℕ → X → ℝ → ℝ) : Prop :=
  ∀ x : X, ∀ C : ℝ, 1 < C →
    ∃ (W : Set X) (c : X → E) (ι : E → X) (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
      (J : E → E) (b : E → E → ℝ) (R : ℝ) (V : ℕ → E → ℝ → ℝ) (F : E → ℝ) (K : Set X),
      IsOpen W ∧ x ∈ W ∧ c x = 0 ∧ ContinuousOn c W ∧ LeftInvOn ι c W ∧
      Measure.QuasiMeasurePreserving c (ν.restrict W) μ ∧
      (∀ y ∈ W, ∀ z ∈ W, dist (c y) (c z) ≤ C * dist (a y) (a z)) ∧
      U ∈ 𝓝 (0 : E) ∧ Continuous g ∧ (∀ v, g 0 v v ≤ ‖v‖ ^ 2) ∧
      (∀ f : Lp ℝ 2 ν, LocallyIntegrable (fun y => f (ι y)) μ) ∧
      0 < R ∧ Continuous F ∧ IsCompact K ∧ MapsTo ι U K ∧ EqOn F (f ∘ ι) U ∧
      (∀ᶠ i in atTop, HasPositiveJointCurrent μ U R J b (V i) ∧
        ∀ y ∈ U, EqOn (V i y) (u i (ι y)) (Ioo (-R) R)) ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∀ y, 0 ≤ φ y) → (∫ y, φ y ∂μ) = 1 → ∀ v : E,
        (∫ y, φ y * b y v ∂μ) + (∫ y, Real.spatialWeight J φ v y * F y ∂μ) =
          (∫ y, φ y * g y v v ∂μ) ∧
        ∃ θ : Lp ℝ 2 ν, ∀ (f : Lp ℝ 2 ν) (h : X → ℝ), f =ᵐ[ν] h →
          (∫ y, fderiv ℝ φ y v * h (ι y) ∂μ) = ⟪θ, f⟫

/-- Apply uniform convergence on a single compact patch to get the
common error needed for every test direction in that chart. -/
theorem HasPrescribedCharts.joint {ν : Measure X} {μ : Measure E} {a : X → Z}
    {f : X → ℝ} {u : ℕ → X → ℝ → ℝ}
    (charts : HasPrescribedCharts ν μ a f u)
    (lim : ∀ K, IsCompact K → TendstoUniformlyOn (fun i x => u i x 0) f atTop K) :
    HasJointTentCharts ν μ a u := by
  intro x C hC
  obtain ⟨W, c, ι, U, g, J, b, R, V, F, K, op, mem, zero, cont, inv, quasi, near, hU, hg,
    h₀, localInt, hR, hF, hk, into, matchF, raw, tests⟩ := charts x C hC
  obtain ⟨e, he, common⟩ := (lim K hk).exists_abs_error
  refine ⟨W, c, ι, U, g, J, b, R, V, F, e, op, mem, zero, cont, inv, quasi, near, hU, hg,
    h₀, localInt, hR, hF, he, ?_, tests⟩
  filter_upwards [raw, common] with i h hi
  refine ⟨h.1, fun y hy => ⟨h.2 y hy, ?_⟩⟩
  rw [h.2 y hy (show (0 : ℝ) ∈ Ioo (-R) R from ⟨neg_neg_of_pos hR, hR⟩), matchF hy]
  exact hi _ (into hy)

end MeasureTheory
