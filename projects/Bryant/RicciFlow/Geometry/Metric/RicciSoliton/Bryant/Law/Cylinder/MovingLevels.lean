/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PotentialLevels
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RoundHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.Normalization

/-! # Capturing a full moving potential level in the angular chart

The supremum used in Law's blow-down is over the entire level. On a spherical
normal end a maximizing point can always be written in the fixed unit sphere
coordinates, even when the Ricci correction varies between levels. Compactness
of the fixed sphere gives a converging sequence of maximizing directions. -/

noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Cov" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Polar representation of every point on a regular potential level of the end. -/
theorem exists_polar_direction (C : NormalEndChart g f) {r : ℝ} (hr : C.start < r)
    (p : M) (hp : f p = r) : ∃ θ : RoundLink, C.chart (r • (θ : Euc 4)) = p := by
  have hpt : p ∈ C.chart.target := by
    rw [C.target_eq]
    change C.start < f p
    rwa [hp]
  let v := C.chart.symm p
  have hv : ‖v‖ = r := (C.potential_eq v (C.chart.map_target hpt)).symm.trans
    (by rw [show C.chart v = p from C.chart.right_inv hpt, hp])
  have hpos := C.start_pos.trans hr
  refine ⟨⟨r⁻¹ • v, ?_⟩, ?_⟩
  · simp [norm_smul, hv, abs_of_pos hpos, hpos.ne']
  · simpa [smul_smul, hpos.ne', v] using C.chart.right_inv hpt

/-- The intrinsic sup norm is attained at a single angular point. -/
theorem exists_norm_maximizing_direction (C : NormalEndChart g f) {k : ℕ}
    (A : Cov k) {r : ℝ} (hr : C.start < r) :
    ∃ θ : RoundLink, let x := C.chart (r • (θ : Euc 4))
      ‖onLevel C A r‖ = Real.sqrt (normSq0S g x k (A x)) := by
  have hn : (endLevel C r).Nonempty :=
    ⟨_, hr, C.potential_ray hr NormalEndChart.norm_north⟩
  obtain ⟨p,hp,hm⟩ := (endLevel_compact C r).exists_isMaxOn hn
    (normSq0S_smooth g A).continuous.sqrt.continuousOn
  obtain ⟨θ,hθ⟩ := exists_polar_direction C hr p hp.2
  refine ⟨θ, ?_⟩
  dsimp only
  rw [hθ]
  apply le_antisymm
  · exact (levelSection_norm_le_iff g _ _ A (Real.sqrt_nonneg _)).mpr (fun _ hx => hm hx)
  · exact point_norm_le_onLevel C A hr hp.2

/-- Exact capture of the corrected suprema and subsequential compactness of
their maximizing directions for an arbitrary sequence of moving levels. -/
theorem exists_convergent_maximizing_directions (C : NormalEndChart g f) {k : ℕ}
    (A : ℕ → Cov k) (r : ℕ → ℝ) (hr : ∀ i, C.start < r i) :
    ∃ (θ : ℕ → RoundLink) (θ₀ : RoundLink) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (θ ∘ φ) atTop (𝓝 θ₀) ∧ ∀ i,
        let x := C.chart (r i • (θ i : Euc 4))
        ‖onLevel C (A i) (r i)‖ = Real.sqrt (normSq0S g x k (A i x)) := by
  choose θ hθ using fun i => exists_norm_maximizing_direction C (A i) (hr i)
  obtain ⟨θ₀,_,φ,hφ,hlim⟩ := isCompact_univ.tendsto_subseq (fun i => mem_univ (θ i))
  exact ⟨θ,θ₀,φ,hφ,hlim,hθ⟩

end BryantLaw
