/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothPostcomposition
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothPair
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Compact smooth convergence of the actual Perelman potential -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Pseudolocality.Kernel
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Calculus.Compactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual Perelman potential, regarded as a function of positive backward
time and positive density value, is jointly smooth. -/
theorem contDiffOn_perelmanPotential_value (d : ℕ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => perelmanPotential d p.1 (fun _ : Unit => p.2) ())
      (Ioi 0 ×ˢ Ioi 0) := by
  have hp : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => perelmanDensityPrefactor d p.1)
      (Ioi 0 ×ˢ Ioi 0) := by
    unfold perelmanDensityPrefactor
    exact (contDiffOn_const.mul contDiff_fst.contDiffOn).rpow_const_of_ne
      (fun p hp => ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) hp.1))
  have hratio := contDiff_snd.contDiffOn.div hp
    (fun p hp => (prefactor_pos d hp.1).ne')
  exact (hratio.log (fun p hp => (div_pos hp.2 (prefactor_pos d hp.1)).ne')).neg

/-- Along one original sequence, the actual Perelman potentials converge
smoothly on compact subsets wherever the limiting density and backward time
are positive. Initial finite prefixes and values outside the local domain are
unrestricted. -/
theorem mapCInfConvergenceOnCompacts_perelmanPotential [LocallyCompactSpace E]
    {U : Set E} (hU : IsOpen U) (d : ℕ) (τ : E → ℝ)
    (hτ : ContDiffOn ℝ ∞ τ U) (hτpos : ∀ x ∈ U, 0 < τ x)
    (u : ℕ → E → ℝ) (v : E → ℝ)
    (hconv : MapCInfConvergenceOnCompacts U u v)
    (hu : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (u n) U)
    (hv : ContDiffOn ℝ ∞ v U) (hvpos : ∀ x ∈ U, 0 < v x) :
    MapCInfConvergenceOnCompacts U
      (fun n x => perelmanPotential d (τ x) (u n) x)
      (fun x => perelmanPotential d (τ x) v x) := by
  have hpair := mapCInfConvergenceOnCompacts_prodMk_of_eventually_smooth hU
    (fun _ => τ) τ u v (mapCInfConvergence_const τ) hconv
    (Eventually.of_forall (fun _ => hτ)) hτ hu hv
  exact mapCInfConvergenceOnCompacts_postcomp_of_limit_mapsTo hU
    (isOpen_Ioi.prod isOpen_Ioi) (fun n x => (τ x, u n x)) (fun x => (τ x, v x))
    (fun p : ℝ × ℝ => perelmanPotential d p.1 (fun _ : Unit => p.2) ())
    hpair (hu.mono (fun _ hn => hτ.prodMk hn)) (hτ.prodMk hv)
    (contDiffOn_perelmanPotential_value d) (fun x hx => ⟨hτpos x hx, hvpos x hx⟩)

end RicciFlow.Pseudolocality.Kernel
