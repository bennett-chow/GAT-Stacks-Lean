/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.DenseFourierHeatNormal

/-! # Canonical-coordinate stationarity on an actual ordinary whole-slice flow -/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Actual bounded Fourier heat equations determine the same canonical
coordinate on the entire ordinary past flow, by bounded-window exhaustion. -/
theorem wholeSlice_coordinate_time_eq
    (g : ℝ → SmoothRiemannianMetric I M) (b : ℝ → M → ℝ) {τ : ℝ}
    (hsmooth : ∀ r < τ, ContMDiff I 𝓘(ℝ, ℝ) ∞ (b r))
    (hlap : ∀ r < τ, ∀ x, laplacian (LeviCivita (g r)) (g r) (b r) x = 0)
    (hunit : ∀ r < τ, ∀ x,
      (g r).inner x (gradientFun (g r) (b r) x) (gradientFun (g r) (b r) x) = 1)
    (hheat : ∀ k a c, c < τ → ∀ d, d < τ → ∀ hcd : c ≤ d,
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g)
        (fun r x => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r x-a))))
    {s t : ℝ} (hs : s < τ) (ht : t < τ) (x : M) : b s x = b t x := by
  let l := min s t - 1
  let u := (max s t + τ)/2
  have humax : max s t < τ := max_lt hs ht
  have hu : u < τ := by dsimp [u]; linarith
  have hsJ : s ∈ Ioo l u := by
    dsimp [l, u]
    constructor <;> linarith [min_le_left s t, le_max_left s t]
  have htJ : t ∈ Ioo l u := by
    dsimp [l, u]
    constructor <;> linarith [min_le_right s t, le_max_right s t]
  have hsub : ∀ r ∈ Ioo l u, r < τ := fun r hr => hr.2.trans hu
  exact lineCoordinate_time_eq_of_dense_good_slices_and_classical_heat g b
    (G := Ioo l u) Subset.rfl subset_closure
    (fun r hr => hsmooth r (hsub r hr))
    (fun r hr => hlap r (hsub r hr))
    (fun r hr => hunit r (hsub r hr))
    (fun k a c hc d hd hcd => hheat k a c (hsub c hc) d (hsub d hd) hcd) hsJ htJ x

/-- Native Ricci flow and the genuine whole-slice Fourier heat equations
produce one global smooth coordinate and a common parallel unit normal. -/
theorem wholeSlice_exists_common_parallel_coordinate_normal
    {g : ℝ → SmoothRiemannianMetric I M} {τ : ℝ} (hτ : 0 < τ)
    (hg : RicciFlow.Geometry.IsRicciFlowOn g (Iio τ))
    (hRic : ∀ r < τ, ∀ x : M, ∀ v : TangentSpace I x, 0 ≤ ricciTensor (g r) x v v)
    (b : ℝ → M → ℝ)
    (hsmooth : ∀ r < τ, ContMDiff I 𝓘(ℝ, ℝ) ∞ (b r))
    (hlap : ∀ r < τ, ∀ x, laplacian (LeviCivita (g r)) (g r) (b r) x = 0)
    (hunit : ∀ r < τ, ∀ x,
      (g r).inner x (gradientFun (g r) (b r) x) (gradientFun (g r) (b r) x) = 1)
    (hheat : ∀ k a c, c < τ → ∀ d, d < τ → ∀ hcd : c ≤ d,
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g)
        (fun r x => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r x-a)))) :
    ∃ (B : C^∞⟮I, M; ℝ⟯) (V : Cₛ^∞⟮I; E, TangentSpace I⟯),
      (∀ r < τ, ∀ x, b r x = B x) ∧
      (∀ x, (g 0).inner x (V x) (V x) = 1) ∧
      (∀ r < τ, ∀ x, (LeviCivita (g r)).toFun V x = 0) ∧
      (∀ r < τ, ∀ x v, (g r).inner x (V x) v = (g 0).inner x (V x) v) ∧
      ∀ r < τ, ∀ x, V x = gradientFun (g r) B x := by
  let B : C^∞⟮I, M; ℝ⟯ := ⟨b 0, hsmooth 0 hτ⟩
  have hstat (r : ℝ) (hr : r < τ) (x : M) : b r x = B x :=
    wholeSlice_coordinate_time_eq g b hsmooth hlap hunit hheat hr hτ x
  have hfun (r : ℝ) (hr : r < τ) : b r = (B : M → ℝ) := funext (hstat r hr)
  have hBlap (r : ℝ) (hr : r < τ) (x : M) :
      laplacian (LeviCivita (g r)) (g r) B x = 0 := by
    rw [← hfun r hr]
    exact hlap r hr x
  have hBunit (r : ℝ) (hr : r < τ) (x : M) :
      (g r).inner x (gradientFun (g r) B x) (gradientFun (g r) B x) = 1 := by
    rw [← hfun r hr]
    exact hunit r hr x
  obtain ⟨V, hVunit, hVpar, hVdual, hVgrad⟩ :=
    exists_common_parallel_unit_normal_of_harmonic_unit_coordinate hg (convex_Iio τ)
      hRic B 0 hτ hBlap hBunit
  exact ⟨B, V, hstat, hVunit, hVpar, hVdual, hVgrad⟩
end RicciFlow.VolumeDichotomy
