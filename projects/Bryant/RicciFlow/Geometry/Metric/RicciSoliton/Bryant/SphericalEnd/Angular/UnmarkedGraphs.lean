/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit

/-! # Recentered potential levels as smooth graphs

In product cylinder coordinates a normalized, centered splitting potential
converges to the axial coordinate. Qin's compact-uniform implicit theorem
constructs its exact zero levels, with smooth convergence and the prescribed
center. Pulling back any smoothly convergent ambient two-tensors by these
graphs also preserves smooth convergence.
-/

open Set Filter
open scoped ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.CheegerGromovCompactness

noncomputable section
namespace BryantBlueprint.SphericalEnd

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {D : Set (P × ℝ)} {F : ℕ → P × ℝ → ℝ}

/-- The true zero level of a centered function in a cylinder chart, on a common
neighborhood of the angular origin and after discarding finitely many indices. -/
structure CenteredCylindricalGraphs (F : ℕ → P × ℝ → ℝ) (D : Set (P × ℝ)) where
  start : ℕ
  angular : Set P
  open_angular : IsOpen angular
  center_mem : (0 : P) ∈ angular
  radius : ℝ
  radius_pos : 0 < radius
  height : ℕ → P → ℝ
  smooth : ∀ n, ContDiffOn ℝ ∞ (height n) angular
  convergence : MapCInfConvergenceOnCompacts angular height (fun _ => 0)
  center : ∀ n, height n 0 = 0
  limit_in_chart : MapsTo (fun p => (p, (0 : ℝ))) angular D
  graph_in_chart : ∀ n, MapsTo (fun p => (p, height n p)) angular D
  small : ∀ n p, p ∈ angular → |height n p| < radius
  zero : ∀ n p, p ∈ angular → F (n + start) (p, height n p) = 0
  unique : ∀ n p, p ∈ angular → ∀ t : ℝ, |t| < radius →
    (F (n + start) (p, t) = 0 ↔ t = height n p)

/-- In a centered chart where the normalized potential converges to the axial
coordinate, solve its zero level. The angular domain and the axial radius
work for every member of one tail. -/
theorem exists_centered_cylindrical_graphs (hD : IsOpen D) (h0 : ((0 : P), (0 : ℝ)) ∈ D)
    (hF : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (F n) D)
    (h : MapCInfConvergenceOnCompacts D F Prod.snd)
    (hcenter : ∀ n, F n (0, 0) = 0) : Nonempty (CenteredCylindricalGraphs F D) := by
  let W := (fun p : P => (p, (0 : ℝ))) ⁻¹' D
  have hW : IsOpen W := hD.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨T⟩ := exists_compactRootTube (W₀ := W) (FInf := Prod.snd) (PhiInf := fun _ => 0)
    hD hW (isCompact_singleton (x := (0 : P))) (singleton_subset_iff.mpr h0)
    contDiffOn_snd contDiffOn_const (fun _ hp => hp) (fun _ _ => rfl) (fun p _ => by
      rw [partialFDeriv₂_eq differentiableAt_snd (hasFDerivAt_id (0 : ℝ))]
      exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩)
  obtain ⟨N, phi, hphi, hc, hroot, huniq⟩ := T.exists_cInf_tail hF h
  have hN (n : ℕ) : N ≤ n + N := Nat.le_add_left _ _
  have hz : (0 : P) ∈ T.parameterDomain := T.K_subset_parameterDomain (mem_singleton _)
  have hdist (n : ℕ) (p : P) (hp : p ∈ T.parameterDomain) :
      dist (phi (n + N) p) 0 < T.rho :=
    ((hroot (n + N) (hN n) p (subset_closure hp)).1).trans (by linarith [T.rho_pos])
  refine ⟨⟨N, T.parameterDomain, T.isOpen_parameterDomain, hz, T.rho, T.rho_pos,
    fun n => phi (n + N), fun n => hc _, hphi.comp_tendsto_atTop (tendsto_add_atTop_nat N),
    ?_, fun p hp => T.closure_parameterDomain_subset (subset_closure hp), ?_, ?_, ?_, ?_⟩⟩
  · intro n
    exact ((huniq _ (hN n) _ (subset_closure hz) 0 (by simpa using T.rho_pos)).mp (hcenter _)).symm
  · intro n p hp
    exact T.tube_subset p (subset_closure hp) ((hdist n p hp).le)
  · intro n p hp
    simpa using hdist n p hp
  · intro n p hp
    exact (hroot _ (hN n) _ (subset_closure hp)).2.1
  · intro n p hp t ht
    exact huniq _ (hN n) _ (subset_closure hp) _ (by simpa using ht)

namespace CenteredCylindricalGraphs
variable (G : CenteredCylindricalGraphs F D)

/-- Parametrization in the ambient cylindrical coordinates. -/
def graph (n : ℕ) (p : P) : P × ℝ := (p, G.height n p)

omit [FiniteDimensional ℝ P] in
theorem graph_smooth (n : ℕ) : ContDiffOn ℝ ∞ (G.graph n) G.angular :=
  contDiffOn_id.prodMk (G.smooth n)

omit [FiniteDimensional ℝ P] in
theorem graph_convergence :
    MapCInfConvergenceOnCompacts G.angular G.graph (fun p => (p, (0 : ℝ))) :=
  mapCInfConvergence_prodMk G.open_angular (mapCInfConvergence_const id) G.convergence
    (fun _ => contDiffOn_id) contDiffOn_id G.smooth contDiffOn_const

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Restriction of any convergent ambient coefficient along the genuine level graphs. -/
theorem restrict_convergence (hD : IsOpen D) {a : ℕ → P × ℝ → Y} {b : P × ℝ → Y}
    (h : MapCInfConvergenceOnCompacts D a b) (ha : ∀ n, ContDiffOn ℝ ∞ (a n) D)
    (hb : ContDiffOn ℝ ∞ b D) :
    MapCInfConvergenceOnCompacts G.angular (fun n p => a (n + G.start) (G.graph n p))
      (fun p => b (p, 0)) :=
  MapCInfConvergenceOnCompacts.comp_of_finiteDimensional G.open_angular hD
    G.graph_convergence (h.comp_tendsto_atTop (tendsto_add_atTop_nat _)) G.graph_smooth
    (contDiffOn_id.prodMk contDiffOn_const) (fun n => ha (n + G.start)) hb
    G.limit_in_chart G.graph_in_chart

/-- Covariant pullback of ambient bilinear forms, including both factors of
the derivative of the moving graph. This applies to the Gram matrix and Ricci
in smooth product coordinates. -/
theorem pullback_form_convergence (hD : IsOpen D)
    {a : ℕ → P × ℝ → (P × ℝ →L[ℝ] P × ℝ →L[ℝ] ℝ)}
    {b : P × ℝ → (P × ℝ →L[ℝ] P × ℝ →L[ℝ] ℝ)}
    (h : MapCInfConvergenceOnCompacts D a b) (ha : ∀ n, ContDiffOn ℝ ∞ (a n) D)
    (hb : ContDiffOn ℝ ∞ b D) :
    MapCInfConvergenceOnCompacts G.angular
      (fun n p => pullbackForm (a (n + G.start) (G.graph n p), fderiv ℝ (G.graph n) p))
      (fun p => pullbackForm (b (p, 0), fderiv ℝ (fun t : P => (t, (0 : ℝ))) p)) := by
  let z := fun t : P => (t, (0 : ℝ))
  have hz : ContDiffOn ℝ ∞ z G.angular := contDiffOn_id.prodMk contDiffOn_const
  have hf := G.restrict_convergence hD h ha hb
  have hdf := MapCInfConvergenceOnCompacts.fderivOn G.open_angular G.graph_convergence
    G.graph_smooth hz
  have hAc (n : ℕ) := (ha (n + G.start)).comp (G.graph_smooth n) (G.graph_in_chart n)
  have hBc := hb.comp hz G.limit_in_chart
  have hdc (n : ℕ) := (G.graph_smooth n).fderiv_of_isOpen G.open_angular (m := ∞) (by simp)
  have hdc' := hz.fderiv_of_isOpen G.open_angular (m := ∞) (by simp)
  have hpair := mapCInfConvergence_prodMk G.open_angular hf hdf hAc hBc hdc hdc'
  exact MapCInfConvergenceOnCompacts.comp_of_finiteDimensional G.open_angular isOpen_univ hpair
    (mapCInfConvergence_const pullbackForm) (fun n => (hAc n).prodMk (hdc n))
    (hBc.prodMk hdc') (fun _ => pullbackForm.contDiff.contDiffOn) pullbackForm.contDiff.contDiffOn
    (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)

end CenteredCylindricalGraphs
end BryantBlueprint.SphericalEnd
