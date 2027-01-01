/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LineCoordinateFourierLaplacian
import RicciFlow.VolumeDichotomy.LineCoordinateTimeRigidity
import RicciFlow.Analysis.Heat.EvolvingHeatPDE

/-! # Classical Fourier heat equations identify a common line coordinate -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Genuine classical heat equations for all bounded Fourier modes, together
with actual slice harmonicity and unit gradient, imply one coordinate at every
time of the open interval. No time derivative of the coordinate is assumed. -/
theorem lineCoordinate_time_eq_of_classical_fourier_heat
    (g : ℝ → SmoothRiemannianMetric I M) (b : ℝ → C^∞⟮I, M; ℝ⟯)
    {l u : ℝ}
    (hlap : ∀ t ∈ Ioo l u, ∀ x, laplacian (LeviCivita (g t)) (g t) (b t) x = 0)
    (hunit : ∀ t ∈ Ioo l u, ∀ x,
      (g t).inner x (gradientFun (g t) (b t) x) (gradientFun (g t) (b t) x) = 1)
    (hheat : ∀ k a c, c ∈ Ioo l u → ∀ d, d ∈ Ioo l u → ∀ hcd : c ≤ d,
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g)
        (fun r x => Real.exp (-k^2*r) * Real.cos (k*(b r x-a))))
    {s t : ℝ} (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l u) (x : M) :
    b s x = b t x := by
  apply lineCoordinate_eq_of_fourier_mode_odes (fun r => b r x)
    isOpen_Ioo (convex_Ioo l u).isPreconnected ?_ hs ht
  intro k a r hr
  let c := (l+r)/2
  let d := (r+u)/2
  have hc : c ∈ Ioo l u := by dsimp [c]; constructor <;> linarith [hr.1,hr.2]
  have hd : d ∈ Ioo l u := by dsimp [d]; constructor <;> linarith [hr.1,hr.2]
  have hcd : c ≤ d := by dsimp [c,d]; linarith [hr.1,hr.2]
  have hreg : r ∈ (RealTimeInterval.closed c d hcd).regular := by
    change c < r ∧ r < d
    dsimp [c,d]
    constructor <;> linarith [hr.1,hr.2]
  have he := (hheat k a c hc d hd hcd).equation r hreg x
  simp only [zero_mul,add_zero,laplacianAt_leviCivitaFamily] at he
  have hcos : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.cos (k*(b r y-a))) :=
    Real.contDiff_cos.contMDiff.comp (contMDiff_const.mul ((b r).contMDiff.sub contMDiff_const))
  have hscaled := laplacian_const_smul (LeviCivita (g r)) (g r) (Real.exp (-k^2*r))
    (hcos.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt (g r) (hcos x)).mdifferentiableAt (by simp))
  have hl := laplacian_cos_harmonic_unit_coordinate (g r) (b r) k a x
    (hlap r hr x) (hunit r hr x)
  change HasDerivAt _ (laplacian (LeviCivita (g r)) (g r)
    (Real.exp (-k^2*r) • fun y => Real.cos (k*(b r y-a))) x) r at he
  rw [hscaled,hl] at he
  convert he using 1; ring
end RicciFlow.VolumeDichotomy
