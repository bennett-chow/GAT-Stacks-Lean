/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Estimates.TerminalShi
import RicciFlow.Pseudolocality.Contradiction.RescaledCylinder

/-! # Uniform Shi bounds on fixed balls of the same selected rescaled flows -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Flow RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Pseudolocality.Contradiction

/-- On every fixed terminal radius-r ball, the same curvature-normalized
selected flow has all curvature derivatives bounded by a constant independent
of its selection parameter A, once 40*r <= A. The time zero slice is included. -/
theorem SelectedCounterexample.rescaled_curvature_derivatives
    {n : ℕ} {a δ e α A r : ℝ} {c : CompleteCounterexample.{u} n a δ e}
    (s : SelectedCounterexample c α A) (hn : 2 ≤ n) (hα : 0 < α)
    (hr : 0 < r) (hA : 40 * r ≤ A) :
    let ĝ := rescaledMetricFamily c.g s.Q s.Q_pos s.time
    ∀ m : ℕ, ∀ t ∈ Icc (-α / 4) 0,
      ∀ x ∈ riemannianClosedBallOf (ĝ 0) s.point r,
      curvDerivNorm m (ĝ t) x ≤ terminalBallShiBound n m 4 (4 * r) (α / 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let _ : NeZero (Module.finrank ℝ E) := ⟨by simpa [E] using (by omega : n ≠ 0)⟩
  let ĝ := rescaledMetricFamily c.g s.Q s.Q_pos s.time
  obtain ⟨hg, hcomplete, _, _, hcurv⟩ := s.rescaled_cylinder hα
  have hball : riemannianClosedBallOf (ĝ 0) s.point (4 * r) ⊆
      riemannianClosedBallOf (ĝ 0) s.point (A / 10) := by
    intro x hx
    exact hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hb := hg.curvature_derivatives_on_terminal_ball (by linarith : -α / 2 < 0)
    (by norm_num : (0 : ℝ) < 4) (by positivity : 0 < 4 * r) s.point
    ((hcomplete 0 ⟨by linarith, le_rfl⟩).closedEBall_isCompact s.point (4 * r))
    (fun t ht y hy => hcurv y (hball hy) t ht)
  have htime : (-α / 2 + 0) / 2 = -α / 4 := by ring
  have hlen : 0 - -α / 2 = α / 2 := by ring
  have hrad : 4 * r / 4 = r := by ring
  simpa only [htime, hlen, hrad, finrank_euclideanSpace_fin] using hb

/-- Along the actual selected sequence, each fixed radius is eventually
controlled for every derivative order with constants depending only on that
radius, order, dimension and alpha. No sequence-uniform global curvature
bound is used. -/
theorem eventually_rescaled_curvature_derivatives
    {n : ℕ} {a α : ℝ} (δ e A : ℕ → ℝ)
    (c : ∀ i, CompleteCounterexample.{u} n a (δ i) (e i))
    (s : ∀ i, SelectedCounterexample (c i) α (A i))
    (hn : 2 ≤ n) (hα : 0 < α) (hA : Tendsto A atTop atTop) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop,
      let ĝ := rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time
      ∀ m : ℕ, ∀ t ∈ Icc (-α / 4) 0,
        ∀ x ∈ riemannianClosedBallOf (ĝ 0) (s i).point r,
        curvDerivNorm m (ĝ t) x ≤ terminalBallShiBound n m 4 (4 * r) (α / 2) := by
  exact (hA.eventually_ge_atTop (40 * r)).mono fun i hi =>
    (s i).rescaled_curvature_derivatives hn hα hr hi

end RicciFlow.Pseudolocality.Contradiction
