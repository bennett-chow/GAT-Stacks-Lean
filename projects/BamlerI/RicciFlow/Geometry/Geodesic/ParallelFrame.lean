/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame.Basic
import DifferentialGeometry.Geometry.Geodesic.ParallelNormal
/-!
# A smooth parallel orthonormal frame containing the geodesic velocity
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set
open scoped Topology ContDiff
open DifferentialGeometry
namespace DifferentialGeometry.Geometry.Riemannian.Geodesic
open CovariantDerivativeAlong Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth full frame with first vector equal to the actual geodesic velocity.
It is orthonormal and parallel on the prescribed closed segment. -/
theorem exists_smooth_parallel_frame_with_velocity
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {L : ℝ} (hL : 0 < L)
    (hg : IsGeodesicOn g γ (Icc 0 L))
    (hu : ∀ r ∈ Icc 0 L, g.inner (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) = 1) :
    ∃ e : Fin (Module.finrank ℝ E - 1 + 1) → (r : ℝ) → TangentSpace I (γ r),
      (∀ r, e 0 r = mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun r => (⟨γ r, e i r⟩ : TangentBundle I M))) ∧
      (∀ i r, DifferentiableAt ℝ (chartRepAt (I := I) γ (e i) r) r) ∧
      (∀ i r, r ∈ Icc 0 L → covDerivAlong g γ (e i) r = 0) ∧
      ∀ r ∈ Icc 0 L, ∀ i j, g.inner (γ r) (e i r) (e j r) = if i = j then 1 else 0 := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨e, _, hpar, hON, hperp, hsm⟩ :=
    exists_parallel_perp_frame g γ hγ hL hg (hu 0 ⟨le_rfl, hL.le⟩)
  let F : Fin (Module.finrank ℝ E - 1 + 1) → (r : ℝ) → TangentSpace I (γ r) :=
    Fin.cases (fun r => mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (fun i => (e i).toFun)
  have hFsm (i : Fin (Module.finrank ℝ E - 1 + 1)) :
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun r => (⟨γ r, F i r⟩ : TangentBundle I M)) := by
    cases i using Fin.cases with
    | zero => exact velocity_contMDiff hγ
    | succ i => exact hsm i
  refine ⟨F, fun _ => rfl, hFsm, ?_, ?_, ?_⟩
  · intro i r
    exact chartRepAt_differentiableAt_of_total_contMDiffAt
      ((hFsm i).contMDiffAt.of_le (by decide))
  · intro i r hr
    cases i using Fin.cases with
    | zero =>
      exact covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 g γ r
        (hγ.contMDiffAt.of_le (by decide)) (hg r hr)
    | succ i => exact hpar i r hr
  · intro r hr i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        change g.inner (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) = 1
        exact hu r hr
      | succ j =>
        change g.inner (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) ((e j).toFun r) =
          if (0 : Fin (Module.finrank ℝ E - 1 + 1)) = j.succ then 1 else 0
        rw [ite_eq_right (Ne.symm (Fin.succ_ne_zero j))]
        exact (g.symm (γ r) _ _).trans (hperp r hr j)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change g.inner (γ r) ((e i).toFun r) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) =
          if i.succ = (0 : Fin (Module.finrank ℝ E - 1 + 1)) then 1 else 0
        rw [ite_eq_right (Fin.succ_ne_zero i)]
        exact hperp r hr i
      | succ j =>
        change g.inner (γ r) ((e i).toFun r) ((e j).toFun r) =
          if i.succ = j.succ then 1 else 0
        simpa only [Fin.succ_inj] using hON r hr i j

end DifferentialGeometry.Geometry.Riemannian.Geodesic
