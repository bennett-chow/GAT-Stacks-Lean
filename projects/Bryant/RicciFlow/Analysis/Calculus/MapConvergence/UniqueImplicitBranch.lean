/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit

/-! # Smooth convergence of a globally selected branch of regular zeros -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open DifferentialGeometry DifferentialGeometry.Analysis
namespace DifferentialGeometry.CheegerGromovCompactness
variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- If every zero in the open collar belongs to the selected graph, those
graphs converge smoothly on compacta to the simple limiting branch. Only the
equations, the limiting branch and uniqueness need to be checked in coordinates. -/
theorem MapCInfConvergenceOnCompacts.implicit_branch_of_unique
    {D : Set (P × X)} {U : Set P} (hD : IsOpen D) (hU : IsOpen U)
    {F : ℕ → P × X → Y} {G : P × X → Y}
    (hF : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (F n) D) (hc : MapCInfConvergenceOnCompacts D F G)
    (hG : ContDiffOn ℝ ∞ G D) {v : P → X} (hv : ContDiffOn ℝ ∞ v U)
    (hg : MapsTo (fun p => (p, v p)) U D) (hroot : ∀ p ∈ U, G (p, v p) = 0)
    (hinv : ∀ p ∈ U, (partialFDeriv₂ G p (v p)).IsInvertible) {w : ℕ → P → X}
    (hu : ∀ᶠ n in atTop, ∀ p ∈ U, ∀ x, (p, x) ∈ D → F n (p, x) = 0 → x = w n p) :
    MapCInfConvergenceOnCompacts U w v := by
  intro K hK hKU k
  obtain ⟨T⟩ := exists_compactRootTube hD hU hK hKU hG hv hg hroot
    (fun p hp => hinv p (hKU hp))
  obtain ⟨N, φ, hφ, _, he, _⟩ := T.exists_cInf_tail hF hc
  apply (hφ.congr_eventually T.isOpen_parameterDomain _ (fun _ _ => rfl)) K hK
    T.K_subset_parameterDomain k
  filter_upwards [eventually_ge_atTop N, hu] with n hn huniq
  intro p hp
  have hz := he n hn p (subset_closure hp)
  have hρ := T.rho_pos
  have hmem := T.tube_subset p (subset_closure hp) (show φ n p ∈ Metric.closedBall (v p) T.rho
    from Metric.mem_closedBall.mpr (hz.1.le.trans (by linarith)))
  exact (huniq p (T.closure_parameterDomain_subset (subset_closure hp)) _ hmem hz.2.1).symm

end DifferentialGeometry.CheegerGromovCompactness
