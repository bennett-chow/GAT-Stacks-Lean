/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClassicalHeatTimeRegularity
import RicciFlow.VolumeDichotomy.LineCoordinateDenseTimes
import RicciFlow.VolumeDichotomy.LineCoordinateFourierLaplacian

/-! # Actual classical heat equations propagate the coordinate from dense good slices -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual heat equation gives the Fourier mode ODE at one genuinely
harmonic unit-gradient slice. No time derivative of b is assumed. -/
theorem fourier_mode_ode_of_classical_heat_harmonic_unit_slice
    (g : ℝ → SmoothRiemannianMetric I M) (b : ℝ → M → ℝ) (k a : ℝ)
    {D : RealTimeInterval}
    (hheat : IsHeatOn D (leviCivitaFamily g)
      (fun r x => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r x - a))))
    {t : ℝ} (ht : t ∈ D.regular) (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ (b t))
    (x : M) (hlap : laplacian (LeviCivita (g t)) (g t) (b t) x = 0)
    (hunit : (g t).inner x (gradientFun (g t) (b t) x) (gradientFun (g t) (b t) x) = 1) :
    HasDerivAt (fun r => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r x - a)))
      (-k ^ 2 * (Real.exp (-k ^ 2 * t) * Real.cos (k * (b t x - a)))) t := by
  let B : C^∞⟮I, M; ℝ⟯ := ⟨b t,hb⟩
  have he := hheat.equation t ht x
  simp only [zero_mul,add_zero,laplacianAt_leviCivitaFamily] at he
  have hcos : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.cos (k * (b t y - a))) :=
    Real.contDiff_cos.contMDiff.comp (contMDiff_const.mul (hb.sub contMDiff_const))
  have hscaled := laplacian_const_smul (LeviCivita (g t)) (g t) (Real.exp (-k ^ 2 * t))
    (hcos.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt (g t) (hcos x)).mdifferentiableAt (by simp))
  have hl := laplacian_cos_harmonic_unit_coordinate (g t) B k a x hlap hunit
  change laplacian (LeviCivita (g t)) (g t) (fun y => Real.cos (k * (b t y - a))) x =
    -k ^ 2 * Real.cos (k * (b t x - a)) at hl
  change HasDerivAt _ (laplacian (LeviCivita (g t)) (g t)
    (Real.exp (-k ^ 2 * t) • fun y => Real.cos (k * (b t y - a))) x) t at he
  rw [hscaled,hl] at he
  convert he using 1; ring

/-- Dense genuinely smooth harmonic unit-gradient slices suffice to identify
one common coordinate on every regular time line. No spatial or temporal
smoothness of b at the remaining times is a premise. -/
theorem lineCoordinate_time_eq_of_dense_good_slices_and_classical_heat
    (g : ℝ → SmoothRiemannianMetric I M) (b : ℝ → M → ℝ) {l u : ℝ} {G : Set ℝ}
    (hG : G ⊆ Ioo l u) (hdense : Ioo l u ⊆ closure G)
    (hsmooth : ∀ r ∈ G, ContMDiff I 𝓘(ℝ, ℝ) ∞ (b r))
    (hlap : ∀ r ∈ G, ∀ x, laplacian (LeviCivita (g r)) (g r) (b r) x = 0)
    (hunit : ∀ r ∈ G, ∀ x,
      (g r).inner x (gradientFun (g r) (b r) x) (gradientFun (g r) (b r) x) = 1)
    (hheat : ∀ k a c, c ∈ Ioo l u → ∀ d, d ∈ Ioo l u → ∀ hcd : c ≤ d,
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g)
        (fun r x => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r x - a))))
    {s t : ℝ} (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l u) (x : M) : b s x = b t x := by
  apply lineCoordinate_eq_of_dense_fourier_mode_odes (fun r => b r x) isOpen_Ioo
    (convex_Ioo l u).isPreconnected hG hdense _ _ hs ht
  · intro k a
    exact contDiffOn_time_of_classical_heat_subslabs g _ (hheat k a) x
  · intro k a r hr
    have hrJ := hG hr
    let c := (l+r)/2
    let d := (r+u)/2
    have hc : c ∈ Ioo l u := by dsimp [c]; constructor <;> linarith [hrJ.1,hrJ.2]
    have hd : d ∈ Ioo l u := by dsimp [d]; constructor <;> linarith [hrJ.1,hrJ.2]
    have hcd : c ≤ d := by dsimp [c,d]; linarith [hrJ.1,hrJ.2]
    have hreg : r ∈ (RealTimeInterval.closed c d hcd).regular := by
      change c < r ∧ r < d
      dsimp [c,d]
      constructor <;> linarith [hrJ.1,hrJ.2]
    exact fourier_mode_ode_of_classical_heat_harmonic_unit_slice g b k a
      (hheat k a c hc d hd hcd) hreg (hsmooth r hr) x (hlap r hr x) (hunit r hr x)
end RicciFlow.VolumeDichotomy
