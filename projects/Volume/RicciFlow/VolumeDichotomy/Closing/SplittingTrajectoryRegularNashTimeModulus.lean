/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashBoundedSpatialJets
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryEuclideanHeatJetLift

/-! # Uniform time modulus for the actual kernel limit -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open scoped Topology NNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The actual ordinary time derivative is uniformly Lipschitz in time on
any closed positive-age band, with one constant for all spatial points. -/
theorem RegularNativeKernelBlowupLimit.exists_uniform_time_derivative_modulus
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Icc a b, ∀ τ ∈ Icc a b, ∀ x : φ.Coord,
      ‖deriv (fun s => B.kernelLimit s x) τ -
        deriv (fun s => B.kernelLimit s x) σ‖ ≤ C * ‖τ - σ‖ := by
  obtain ⟨C,hC,hbound⟩ := B.exists_ordinary_mixed_jet_bound ha hab 2 0
  refine ⟨C,hC,?_⟩
  intro σ hσ τ hτ x
  have hderiv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (deriv (fun z => B.kernelLimit z x))
        (iteratedDeriv 2 (fun z => B.kernelLimit z x) s) s := by
    have hsm := B.time_smooth (ha.trans_le hs.1) x
    have hds : ContDiffAt ℝ ∞ (deriv (fun z => B.kernelLimit z x)) s :=
      hsm.derivWithin (by simp)
    have hd : DifferentiableAt ℝ (deriv (fun z => B.kernelLimit z x)) s :=
      hds.differentiableAt (by simp)
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one,iteratedDeriv_zero] using hd.hasDerivAt
  have hnorm (s : ℝ) (hs : s ∈ Icc a b) :
      ‖iteratedDeriv 2 (fun z => B.kernelLimit z x) s‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using hbound s hs x
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hderiv s hs).hasDerivWithinAt) hnorm (convex_Icc a b) hσ hτ

end RicciFlow.VolumeDichotomy.Closing
