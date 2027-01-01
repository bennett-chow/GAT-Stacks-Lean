/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitGradientExtraction
import RicciFlow.VolumeDichotomy.LocalSignChartForcing

/-! # Scalar extraction from genuine metric convergence and the shrinker Hessian -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A genuine intrinsic centered Hessian equation and actual smooth metric convergence
upgrade only scalar/differential zeroth-order bounds to a smooth subsequential limit.
The patch metric need not be complete. -/
theorem centeredLimit_extract_of_intrinsic_hessian
    (g : ℕ → SmoothRiemannianMetric I M) (gLim : SmoothRiemannianMetric I M)
    (u : ℕ → C^∞⟮I, M; ℝ⟯) (p : M) {W : Set E}
    (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) (g n) p i j)
      (chartGramOnE (I := I) gLim p i j))
    (Q f₀ θ : ℕ → ℝ) {m B : ℝ} (hm : 0 < m)
    (hQ : ∀ᶠ n in atTop, m ≤ Q n) (hf : Tendsto f₀ atTop atTop)
    (hscale : Tendsto (fun n => Q n / f₀ n) atTop (𝓝 0))
    (hθ : ∀ᶠ n in atTop, |θ n| ≤ B)
    (hH : ∀ n y, ∀ v w : TangentSpace I y,
      hessFun (g n) (u n) y v w =
        ((g n).inner y v w / 2-Q n*θ n*ricciTensor (g n) y v w) /
          Real.sqrt (Q n*f₀ n))
    (hzero : ∀ K : Set E, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, |scalarOnE (I := I) p (u n) z| ≤ C)
    (hDzero : ∀ K : Set E, IsCompact K → K ⊆ W →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K,
        ‖centeredCoordinateDifferential (scalarOnE (I := I) p (u n)) z‖ ≤ C) :
    ∃ (ρ : ℕ → ℕ) (uLim : E → ℝ), StrictMono ρ ∧ ContDiffOn ℝ ∞ uLim W ∧
      MapCInfConvergenceOnCompacts W
        (fun n => scalarOnE (I := I) p (u (ρ n))) uLim := by
  have hWi : W ⊆ interior (extChartAt I p).target := interior_maximal hWt hW
  let Γ := fun n z i j k => chartChristoffel (g n) p i j k z
  let F := fun n z i j => (chartGramOnE (g n) p i j z / 2 -
    Q n*θ n*chartRicciTensor (g n) p i j z) / Real.sqrt (Q n*f₀ n)
  apply centeredLimit_extract_of_coordinate_hessian hW
    (fun n => scalarOnE (I := I) p (u n)) Γ F
  · exact fun n => (scalarOnE_contDiffOn p (u n).contMDiff).mono hWt
  · exact fun i j k n => (chartChristoffel_contDiffOn_interior (g n) p i j k).mono hWi
  · intro i j n
    exact (((chartGramOnE_contDiffOn (g n) p i j).mono hWt).div_const 2 |>.sub
      (contDiffOn_const.mul
        ((chartRicciTensor_contDiffOn_interior (g n) p i j).mono hWi))).div_const _
  · intro n z hz i j
    have hh := centeredLimit_hessian_forcing_in_chart (g n) (u n) p
      (1/2) (Q n*θ n) (Real.sqrt (Q n*f₀ n))
      (by intro y v w; simpa only [one_div, mul_comm (2⁻¹ : ℝ), ← div_eq_mul_inv]
            using hH n y v w) (hWt hz) i j
    rw [chartHessianTensor_def, (extChartAt I p).right_inv (hWt hz),
      chartIteratedPartialDeriv_def] at hh
    change _ = _ + F n z i j
    dsimp only [F]
    have he : (1/2 : ℝ)*chartGramOnE (g n) p i j z =
        chartGramOnE (g n) p i j z / 2 := by ring
    rw [he] at hh
    linarith
  · intro i j k r K hK hKW
    obtain ⟨C, _, hC⟩ := centeredLimit_christoffel_jet_bounds
      g gLim p hW hWt hgram i j k hK hKW
    exact ⟨C r, Filter.Eventually.of_forall (fun n z hz => hC r n z hz)⟩
  · exact fun i j r K hK hKW => centeredLimit_geometric_forcing_jet_bounds
      g gLim p hW hWt hgram Q f₀ θ hm hQ hf hscale hθ i j r hK hKW
  · exact hzero
  · exact hDzero

end RicciFlow.VolumeDichotomy
