/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitCoordinates
import DifferentialGeometry.Analysis.Calculus.Compactness.EventuallyBounded

/-! # Recovering genuine scalar jets from the coordinate differential -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped BigOperators ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fixed bounded linear reconstruction of the forcing covector system. -/
def centeredCoordinateMatrixMap :
    (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) →L[ℝ]
      E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := centeredCoordinateMatrix
    map_add' := by
      intro A B
      ext v j
      simp [centeredCoordinateMatrix_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c A
      ext v j
      simp [centeredCoordinateMatrix_apply, Finset.mul_sum, mul_left_comm] }

/-- Fixed bounded linear reconstruction of a covector from its model-basis values. -/
def centeredCoordinateCovectorMap :
    (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun d => ∑ i, d i • ((chartModelBasis E).coord i).toContinuousLinearMap
    map_add' := by
      intro d e
      ext v
      simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro c d
      ext v
      simp [Finset.mul_sum, mul_assoc] }

@[simp] theorem centeredCoordinateCovectorMap_apply
    (d : Fin (Module.finrank ℝ E) → ℝ) (v : E) :
    centeredCoordinateCovectorMap d v = ∑ i, d i * (chartModelBasis E).repr v i := by
  simp [centeredCoordinateCovectorMap]

/-- This reconstruction is exactly the actual Fréchet differential, without
an additional differentiability assumption or a proxy differential. -/
theorem centeredCoordinateCovectorMap_differential (u : E → ℝ) (z : E) :
    centeredCoordinateCovectorMap (centeredCoordinateDifferential u z) = fderiv ℝ u z := by
  apply ContinuousLinearMap.coe_injective
  apply (chartModelBasis E).ext
  intro i
  have hh := centeredCoordinateCovectorMap_apply
    (centeredCoordinateDifferential u z) (chartModelBasis E i)
  simp only [(chartModelBasis E).repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hh
  exact hh

/-- One more scalar jet is controlled by a coordinate-differential jet through
one fixed bounded linear map. -/
theorem centeredLimit_scalar_successor_jet_bound
    (u : E → ℝ) {z : E} {r : ℕ}
    (hD : ContDiffAt ℝ r (centeredCoordinateDifferential u) z) :
    ‖iteratedFDeriv ℝ (r+1) u z‖ ≤ ‖centeredCoordinateCovectorMap (E := E)‖ *
      ‖iteratedFDeriv ℝ r (centeredCoordinateDifferential u) z‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  have he : fderiv ℝ u = centeredCoordinateCovectorMap ∘ centeredCoordinateDifferential u := by
    funext y
    exact (centeredCoordinateCovectorMap_differential u y).symm
  rw [he]
  exact centeredCoordinateCovectorMap.norm_iteratedFDeriv_comp_left hD le_rfl

/-- Smooth extraction needs only the scalar C⁰ bound plus the actual coordinate
first-order-system jet bounds. -/
theorem centeredLimit_extract_scalar_of_differential_bounds
    {W : Set E} (hW : IsOpen W) (u : ℕ → E → ℝ)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) W)
    (hzero : ∀ K : Set E, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, |u n z| ≤ C)
    (hD : ∀ r : ℕ, ∀ K : Set E, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ r (centeredCoordinateDifferential (u n)) z‖ ≤ C) :
    ∃ (ρ : ℕ → ℕ) (uLim : E → ℝ), StrictMono ρ ∧ ContDiffOn ℝ ∞ uLim W ∧
      MapCInfConvergenceOnCompacts W (fun n => u (ρ n)) uLim := by
  apply exists_cInf_subseq_on_of_eventually_bdd hW u hu
  intro r K hK hKW
  cases r with
  | zero =>
      obtain ⟨C, hC⟩ := hzero K hK hKW
      refine ⟨C, hC.mono fun n hn z hz => ?_⟩
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hn z hz
  | succ r =>
      obtain ⟨C, hC⟩ := hD r K hK hKW
      refine ⟨‖centeredCoordinateCovectorMap (E := E)‖ * C, ?_⟩
      filter_upwards [hC] with n hn
      intro z hz
      have hc : ContDiffAt ℝ ∞ (u n) z := (hu n).contDiffAt (hW.mem_nhds (hKW hz))
      have hdc : ContDiffAt ℝ r (centeredCoordinateDifferential (u n)) z := by
        apply contDiffAt_pi.mpr
        intro i
        have hdc := (hc.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply
          (contDiffAt_const (c := chartModelBasis E i))
        exact hdc.of_le (by simp)
      exact (centeredLimit_scalar_successor_jet_bound _ hdc).trans
        (mul_le_mul_of_nonneg_left (hn z hz)
          (ContinuousLinearMap.opNorm_nonneg centeredCoordinateCovectorMap))

omit [FiniteDimensional ℝ E] in
/-- A fixed bounded linear reconstruction preserves actual local jet bounds. -/
theorem centeredLimit_linear_postcompose_bounds
    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : V →L[ℝ] Z) {W : Set E} (hW : IsOpen W) (f : ℕ → E → V)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) W)
    (hbdd : ∀ r, ∀ K : Set E, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ r (f n) z‖ ≤ C)
    (r : ℕ) {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ r (L ∘ f n) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hbdd r K hK hKW
  refine ⟨‖L‖*C, ?_⟩
  filter_upwards [hC] with n hn
  intro z hz
  exact (L.norm_iteratedFDeriv_comp_left
    ((hf n).contDiffAt (hW.mem_nhds (hKW hz))) (by simp)).trans
    (mul_le_mul_of_nonneg_left (hn z hz) (norm_nonneg _))

end RicciFlow.VolumeDichotomy
