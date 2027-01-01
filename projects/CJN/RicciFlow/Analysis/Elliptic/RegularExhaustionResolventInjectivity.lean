/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularExhaustionResolventContinuity

/-!
# Injectivity and dense range of the canonical exhaustion resolvent

The resolvent identity and the strong limit at parameter zero force injectivity.
Self-adjointness then gives dense range in the actual ambient L² space.
-/
noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Topology.Morse
open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- Every positive-parameter canonical exhaustion resolvent is injective. -/
theorem regularExhaustionResolvent_injective (σ : ℝ) (hσ : 0 < σ) :
    Function.Injective (regularExhaustionResolvent I g σ hσ) := by
  let l : Filter {τ : ℝ // 0 < τ} := comap Subtype.val (𝓝 (0 : ℝ))
  have hl : NeBot l := by
    apply (Filter.map_neBot_iff (Subtype.val : {τ : ℝ // 0 < τ} → ℝ)).mp
    have hr : range (Subtype.val : {τ : ℝ // 0 < τ} → ℝ) = Ioi 0 := by
      ext t
      constructor
      · rintro ⟨u, rfl⟩; exact u.2
      · intro ht; exact ⟨⟨t, ht⟩, rfl⟩
    change NeBot (map Subtype.val (comap Subtype.val (𝓝 (0 : ℝ))))
    rw [map_comap, hr]
    change NeBot (𝓝[Ioi 0] (0 : ℝ))
    infer_instance
  have hker (x : L2) (hx : regularExhaustionResolvent I g σ hσ x = 0) : x = 0 := by
    have hall (τ : {τ : ℝ // 0 < τ}) : regularExhaustionResolvent I g τ.1 τ.2 x = 0 := by
      have heq := congrArg (fun T => T x)
        (regularExhaustionResolvent_resolventIdentity I g τ.1 τ.2 σ hσ)
      change τ.1 • regularExhaustionResolvent I g τ.1 τ.2 x -
        σ • regularExhaustionResolvent I g σ hσ x =
          (τ.1 - σ) • regularExhaustionResolvent I g τ.1 τ.2
            (regularExhaustionResolvent I g σ hσ x) at heq
      simp only [hx, map_zero, smul_zero, sub_zero] at heq
      exact (smul_eq_zero.mp heq).resolve_left τ.2.ne'
    have hlim := tendsto_regularExhaustionResolvent_zero I g x
    change Tendsto (fun τ : {τ : ℝ // 0 < τ} => regularExhaustionResolvent I g τ.1 τ.2 x)
      l (𝓝 x) at hlim
    have hconst : Tendsto (fun τ : {τ : ℝ // 0 < τ} => regularExhaustionResolvent I g τ.1 τ.2 x)
        l (𝓝 0) := by
      simpa only [hall] using (tendsto_const_nhds : Tendsto (fun _ : {τ : ℝ // 0 < τ} => (0 : L2))
        l (𝓝 0))
    exact tendsto_nhds_unique hlim hconst
  intro x y hxy
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, hxy, sub_self]

/-- Every positive-parameter canonical exhaustion resolvent has dense range. -/
theorem regularExhaustionResolvent_denseRange (σ : ℝ) (hσ : 0 < σ) :
    DenseRange (regularExhaustionResolvent I g σ hσ) := by
  let R := regularExhaustionResolvent I g σ hσ
  have hadj : R.adjoint = R := regularExhaustionResolvent_isSelfAdjoint I g σ hσ
  have hker : R.ker = ⊥ := LinearMap.ker_eq_bot.mpr
    (regularExhaustionResolvent_injective I g σ hσ)
  have hcl : R.range.topologicalClosure = ⊤ := by
    calc R.range.topologicalClosure = R.adjoint.range.topologicalClosure := by rw [hadj]
         _ = R.kerᗮ := R.orthogonal_ker.symm
         _ = ⊤ := by rw [hker]; simp
  rw [denseRange_iff_closure_range]
  change closure (R.range : Set L2) = Set.univ
  rw [← Submodule.topologicalClosure_coe, hcl]
  rfl
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
