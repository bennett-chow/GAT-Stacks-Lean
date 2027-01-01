/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedSpatialWindows

/-! # Pointed spatial windows for a fixed Hamilton normalization of the original metric -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff
universe u
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Prescribing any positive fixed homothety before scalar normalization
produces exactly the same rescaled metric on every source window. -/
theorem SmoothCylindricalModel.exists_subsequence_pointed_cylinder_windows_scaleMetric
    (H : SmoothCylindricalModel g f) (C : ℝ) (hC : 0 < C) (p : ℕ → M) (r : ℕ → ℝ)
    (hp : Tendsto p atTop (cocompact M)) (hr : ∀ n, 0 < r n)
    (hsc : Tendsto (fun n => r n * metricScalarAt (scaleMetric C hC g) (p n))
      atTop (𝓝 (3 / 2 : ℝ))) (α : RoundLink) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Nonempty (PointedCylinderWindowLimit (scaleMetric C hC g) (p ∘ σ) (r ∘ σ) α) := by
  let r' n := r n / C
  have hr' (n : ℕ) : 0 < r' n := div_pos (hr n) hC
  have hsc' : Tendsto (fun n => r' n * metricScalarAt g (p n)) atTop (𝓝 (3 / 2 : ℝ)) := by
    apply hsc.congr
    intro n
    rw [metricScalarAt_scaleMetric]
    dsimp [r']
    ring
  obtain ⟨σ,hσ,⟨D⟩⟩ := H.exists_subsequence_pointed_cylinder_windows p r' hp hr' hsc' α
  refine ⟨σ,hσ,⟨⟨fun n => hr _,D.chart,D.pointed,?_⟩⟩⟩
  intro k
  obtain ⟨N,hs,hconv⟩ := D.windows k
  refine ⟨N,hs,?_⟩
  intro _ L
  let W := (k : ℝ) + 1
  have heq (n : ℕ) :
      markedWindowMetric g ((Real.sqrt (r' (σ (n+N))))⁻¹) (by positivity [hr' (σ (n+N))])
        (D.chart (n+N)) W (hs n) =
      markedWindowMetric (scaleMetric C hC g) ((Real.sqrt (r (σ (n+N))))⁻¹)
        (by positivity [hr (σ (n+N))]) (D.chart (n+N)) W (hs n) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    let ψ := fun z : cylinderWindow ((k : ℝ)+1) => D.chart (n+N) z.val
    let u := mfderiv ((𝓡 3).prod 𝓘(ℝ)) I₄ ψ x v
    let u' := mfderiv ((𝓡 3).prod 𝓘(ℝ)) I₄ ψ x w
    change (Real.sqrt (r' (σ (n+N))))⁻¹ ^ 2 * g.inner (ψ x) u u' =
      (Real.sqrt (r (σ (n+N))))⁻¹ ^ 2 * (C * g.inner (ψ x) u u')
    rw [inv_pow,inv_pow,Real.sq_sqrt (hr' _).le,Real.sq_sqrt (hr _).le]
    dsimp [r']
    field_simp [hC.ne',(hr _).ne']
  exact (congrArg (fun G => MetricCInfConvergenceOnCompacts G L L) (funext heq)).mp hconv

end BryantBlueprint
