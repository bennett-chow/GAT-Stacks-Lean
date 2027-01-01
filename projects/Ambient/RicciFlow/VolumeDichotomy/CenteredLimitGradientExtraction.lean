/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitScalarJets
import RicciFlow.VolumeDichotomy.CenteredLimitCoefficients

/-! # Smooth extraction from an actual coordinate Hessian system

Only zeroth-order bounds on the unknown scalar and its actual differential
are inputs. All higher unknown-field jets are derived by the linear system.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual coordinate Hessian equation and actual coefficient jet bounds
produce a smooth scalar limit, without assuming any higher unknown-field bound. -/
theorem centeredLimit_extract_of_coordinate_hessian
    {W : Set E} (hW : IsOpen W) (u : ℕ → E → ℝ)
    (Γ : ℕ → E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ)
    (H : ℕ → E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) W)
    (hΓs : ∀ i j k n, ContDiffOn ℝ ∞ (fun z => Γ n z i j k) W)
    (hHs : ∀ i j n, ContDiffOn ℝ ∞ (fun z => H n z i j) W)
    (heq : ∀ n z, z ∈ W → ∀ i j,
      partialDeriv i (partialDeriv j (u n)) z =
        (∑ k, Γ n z i j k * partialDeriv k (u n) z) + H n z i j)
    (hΓb : ∀ i j k r, ∀ K : Set E, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ r (fun y => Γ n y i j k) z‖ ≤ C)
    (hHb : ∀ i j r, ∀ K : Set E, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ r (fun y => H n y i j) z‖ ≤ C)
    (hzero : ∀ K : Set E, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, |u n z| ≤ C)
    (hDzero : ∀ K : Set E, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖centeredCoordinateDifferential (u n) z‖ ≤ C) :
    ∃ (ρ : ℕ → ℕ) (uLim : E → ℝ), StrictMono ρ ∧ ContDiffOn ℝ ∞ uLim W ∧
      MapCInfConvergenceOnCompacts W (fun n => u (ρ n)) uLim := by
  let D := fun n => centeredCoordinateDifferential (u n)
  let B := fun n => centeredCoordinateMatrixMap ∘ H n
  have hΓsmooth (n : ℕ) : ContDiffOn ℝ ∞ (Γ n) W :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      contDiffOn_pi.mpr fun k => hΓs i j k n
  have hHsmooth (n : ℕ) : ContDiffOn ℝ ∞ (H n) W :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => hHs i j n
  have hDsmooth (n : ℕ) : ContDiffOn ℝ ∞ (D n) W := by
    apply contDiffOn_pi.mpr
    intro i
    exact ((hu n).fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := chartModelBasis E i))
  have hBsmooth (n : ℕ) : ContDiffOn ℝ ∞ (B n) W :=
    centeredCoordinateMatrixMap.contDiff.comp_contDiffOn (hHsmooth n)
  have hΓj (i j r : _) (K : Set E) (hK : IsCompact K) (hKW : K ⊆ W) :=
    centeredLimit_pi_jet_bounds hW (fun k n z => Γ n z i j k)
      (fun k n => hΓs i j k n) (fun k => hΓb i j k) r hK hKW
  have hΓi (i r : _) (K : Set E) (hK : IsCompact K) (hKW : K ⊆ W) :=
    centeredLimit_pi_jet_bounds hW (fun j n z k => Γ n z i j k)
      (fun j n => contDiffOn_pi.mpr fun k => hΓs i j k n)
      (fun j r K hK hKW => by obtain ⟨C, _, hC⟩ := hΓj i j r K hK hKW; exact ⟨C, hC⟩)
      r hK hKW
  have hΓall (r : ℕ) (K : Set E) (hK : IsCompact K) (hKW : K ⊆ W) :
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ r (Γ n) z‖ ≤ C := by
    obtain ⟨C, _, hC⟩ := centeredLimit_pi_jet_bounds hW (fun i n z j k => Γ n z i j k)
      (fun i n => contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr fun k => hΓs i j k n)
      (fun i r K hK hKW => by obtain ⟨C, _, hC⟩ := hΓi i r K hK hKW; exact ⟨C, hC⟩)
      r hK hKW
    exact ⟨C, hC⟩
  have hHj (i r : _) (K : Set E) (hK : IsCompact K) (hKW : K ⊆ W) :=
    centeredLimit_pi_jet_bounds hW (fun j n z => H n z i j)
      (fun j n => hHs i j n) (fun j => hHb i j) r hK hKW
  have hHall (r : ℕ) (K : Set E) (hK : IsCompact K) (hKW : K ⊆ W) :
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ r (H n) z‖ ≤ C := by
    obtain ⟨C, _, hC⟩ := centeredLimit_pi_jet_bounds hW (fun i n z j => H n z i j)
      (fun i n => contDiffOn_pi.mpr fun j => hHs i j n)
      (fun i r K hK hKW => by obtain ⟨C, _, hC⟩ := hHj i r K hK hKW; exact ⟨C, hC⟩)
      r hK hKW
    exact ⟨C, hC⟩
  have hBall := centeredLimit_linear_postcompose_bounds
    centeredCoordinateMatrixMap hW H hHsmooth hHall
  have hsystem (n : ℕ) (z : E) (hz : z ∈ W) :
      fderiv ℝ (D n) z = centeredCoordinateConnectionAction (Γ n z) (D n z) + B n z := by
    have hh := centeredCoordinateDifferential_system (u n)
      ((hu n).contDiffAt (hW.mem_nhds hz)) (Γ n z)
    have hforce : (fun i j => partialDeriv i (partialDeriv j (u n)) z -
        ∑ k, Γ n z i j k * partialDeriv k (u n) z) = H n z := by
      funext i j
      linarith [heq n z hz i j]
    rw [hforce] at hh
    exact hh
  have hcoeff (r : ℕ) (K : Set E) (hK : IsCompact K) (hKW : K ⊆ W) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j ≤ r, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ j (Γ n) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ j (B n) z‖ ≤ C := by
    obtain ⟨C, hC, hAC⟩ := centeredLimit_prefix_jet_bounds Γ hΓall r hK hKW
    obtain ⟨F, _, hBF⟩ := centeredLimit_prefix_jet_bounds B hBall r hK hKW
    refine ⟨max C F, hC.trans (le_max_left _ _), ?_⟩
    filter_upwards [hAC, hBF] with n hn hm
    intro j hj z hz
    exact ⟨(hn j hj z hz).trans (le_max_left _ _), (hm j hj z hz).trans (le_max_right _ _)⟩
  have hDall := centeredLimit_linear_system_jet_bounds hW
    centeredCoordinateConnectionAction Γ B D hΓsmooth hBsmooth hDsmooth hsystem hDzero hcoeff
  apply centeredLimit_extract_scalar_of_differential_bounds hW u hu hzero
  intro r K hK hKW
  obtain ⟨C, _, hC⟩ := hDall r K hK hKW
  exact ⟨C, hC.mono fun n hn z hz => hn r le_rfl z hz⟩

end RicciFlow.VolumeDichotomy
