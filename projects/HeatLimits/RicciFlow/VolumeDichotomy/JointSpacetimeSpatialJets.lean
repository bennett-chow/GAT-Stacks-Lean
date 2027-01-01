/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Parameter
import DifferentialGeometry.Analysis.Calculus.MapConvergence.UniformParameter

/-! # Joint smooth convergence controls spatial jets on closed parameter windows

The input is ordinary `MapCInfConvergenceOnCompacts` of the joint coefficient
maps on an open product neighborhood. The output is uniform in the entire
compact parameter set, including its boundary. No covariant metric-jet
convergence is assumed here. The codomain can be the continuous bilinear forms
representing metric coefficients in a fixed spatial chart.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint smooth convergence remains smooth after taking spatial slices at
moving parameters converging to a parameter in the same open neighborhood. -/
theorem mapCInf_moving_spatial_slices_of_joint
    {A : Set P} {U : Set E} (hA : IsOpen A) (hU : IsOpen U)
    {f : ℕ → P × E → F} {f₀ : P × E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (A ×ˢ U))
    (hf₀ : ContDiffOn ℝ ∞ f₀ (A ×ˢ U))
    (hconv : MapCInfConvergenceOnCompacts (A ×ˢ U) f f₀)
    (θ : ℕ → ℕ) (hθ : Tendsto θ atTop atTop)
    (τ : ℕ → P) (hτ : ∀ n, τ n ∈ A) {t : P} (ht : t ∈ A)
    (htend : Tendsto τ atTop (𝓝 t)) :
    MapCInfConvergenceOnCompacts U
      (fun n y => f (θ n) (τ n,y)) (fun y => f₀ (t,y)) := by
  have hinc : MapCInfConvergenceOnCompacts U
      (fun n y => (τ n,y)) (fun y => (t,y)) :=
    mapCInfConvergenceOnCompacts_of_tendsto_parameter
      (G := fun q y => (q,y)) hU contDiffOn_id τ hτ ht htend
  exact hinc.comp_of_finiteDimensional hU (hA.prod hU)
    (hconv.comp_tendsto_atTop hθ)
    (fun _ => contDiffOn_const.prodMk contDiffOn_id)
    (contDiffOn_const.prodMk contDiffOn_id)
    (fun n => hf (θ n)) hf₀
    (fun _ hy => ⟨ht,hy⟩) (fun n _ hy => ⟨hτ n,hy⟩)

/-- Ordinary joint smooth convergence implies uniform spatial jets on compact
parameter windows. In particular a closed time slab retains its terminal slice. -/
theorem uniform_spatial_jets_of_joint_mapCInf
    {A : Set P} {U : Set E} (hA : IsOpen A) (hU : IsOpen U)
    {J : Set P} (hJ : IsSeqCompact J) (hJA : J ⊆ A)
    {f : ℕ → P × E → F} {f₀ : P × E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (A ×ˢ U))
    (hf₀ : ContDiffOn ℝ ∞ f₀ (A ×ˢ U))
    (hconv : MapCInfConvergenceOnCompacts (A ×ˢ U) f f₀)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => f n (t,x)) y -
        iteratedFDeriv ℝ r (fun x => f₀ (t,x)) y‖ ≤ ε := by
  refine uniform_spatial_jets_of_sequential_convergence hU hJ
    (fun n t y => f n (t,y)) (fun t y => f₀ (t,y)) ?_ ?_ ?_ ?_ hK hKU r
  · intro n t ht
    exact (hf n).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨hJA ht,hy⟩)
  · intro t ht
    exact hf₀.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨hJA ht,hy⟩)
  · intro θ hθ τ hτ t ht htend
    exact mapCInf_moving_spatial_slices_of_joint hA hU hf hf₀ hconv θ hθ τ
      (fun n => hJA (hτ n)) (hJA ht) htend
  · intro τ hτ t ht htend
    exact mapCInfConvergenceOnCompacts_of_tendsto_parameter
      (G := fun t y => f₀ (t,y)) hU hf₀ τ
      (fun n => hJA (hτ n)) (hJA ht) htend

end RicciFlow.VolumeDichotomy
