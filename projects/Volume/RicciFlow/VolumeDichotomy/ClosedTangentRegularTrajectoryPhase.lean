/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The actual Gaussian phase along a differentiable pole curve

The squared Riemannian distance is the native smooth normal-domain phase.
Its nonnegative minimum on the diagonal supplies its vanishing first derivative.
No kernel asymptotic or spatial distance-comparison hypothesis is introduced.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry HeatParametrix
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A genuinely differentiable moving pole has zero normalized Gaussian phase.
The metric is the same actual terminal-slice metric used by the parametrix. -/
theorem regularTrajectory_fixed_slice_gaussian_phase_tendsto_zero
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) {T : ℝ} (hT : T ∈ J)
    (p : M) (γ : ℝ → M) (hγ : MDifferentiableAt 𝓘(ℝ) I γ 0) (hγ0 : γ 0 = p) :
    Tendsto (fun r : ℝ => (riemannianEDistOf (g T) p (γ r)).toReal ^ 2 / r)
      (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → ℝ := fun r => (riemannianEDistOf (g T) p (γ r)).toReal ^ 2
  have hzero : F 0 = 0 := by simp only [F, hγ0,
    riemannianEDistOf_self, ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0)]
  have hdiag : (T, p, γ 0) ∈ d.domain := by
    simpa only [hγ0] using (d.diagonal T hT p).1
  have hphase := (d.smooth_phase (T, p, γ 0) hdiag).contMDiffAt
    (d.isOpen_domain.mem_nhds hdiag)
  have hmap : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod (I.prod I))
      (fun r : ℝ => (T, p, γ r)) 0 :=
    mdifferentiableAt_const.prodMk (mdifferentiableAt_const.prodMk hγ)
  have hphaseDiff : MDifferentiableAt (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ)
      (fun q : ℝ × (M × M) =>
        (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) (T, p, γ 0) :=
    hphase.mdifferentiableAt (by norm_num)
  have hdiff : DifferentiableAt ℝ F 0 := by
    simpa only [Function.comp_def, F] using (hphaseDiff.comp 0 hmap).differentiableAt
  have hmin : IsLocalMin F 0 := Eventually.of_forall fun r => by
    rw [hzero]
    exact sq_nonneg _
  have hd : HasDerivAt F 0 0 := by
    simpa only [hmin.deriv_eq_zero] using hdiff.hasDerivAt
  simpa only [zero_add, hzero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
    using hd.tendsto_slope_zero_right

end RicciFlow.VolumeDichotomy
