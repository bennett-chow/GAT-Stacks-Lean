/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBufferMoments
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Identifying every compact-inner kernel candidate

The analytic inputs are separated: relative compactness in the compact-open
function topology; compact-domain Dirichlet stability; and comparison with
those Dirichlet kernels. The theorem proves convergence to the minimal
stochastic density. The desired limit is not part of the compactness premise.

For the geometric application, compact-open precompactness comes from local
parabolic L1 bounds and interior estimates on uniform coordinate cylinders.
The local mean-value input is MSM163, Chapter 25, Theorem 25.2, source
`chapters/chapter25.tex`, label `notes_and_commentary:lbl1187`. Li--Wang I,
arXiv:1901.05691v1, Theorem 3.4, proof Steps 1--2, supplies Dirichlet exhaustion
and minimality; equation (3.23) supplies the mass-one minimal kernel. Stability
of compact-domain Dirichlet kernels under smooth coefficient perturbation
remains an explicit analytic input here, not a consequence of that equation.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Positive subprobability densities with compact-open precompactness converge
to the stochastic minimal density once compact Dirichlet kernels converge and
remain below them. Fatou prevents extra mass; minimality prevents missing mass.
This is the based-kernel identification step, independent of an F-limit. -/
theorem tendsto_density_of_dirichlet_and_precompactness
    (m : Measure X) [SigmaFinite m] [m.IsOpenPosMeasure]
    (r : ℕ → C(X, ℝ≥0∞)) (rmin : C(X, ℝ≥0∞))
    [IsProbabilityMeasure (m.withDensity rmin)]
    (hmass : ∀ j, ∫⁻ x, r j x ∂m ≤ 1)
    (d : ℕ → ℕ → X → ℝ≥0∞) (dlim : ℕ → X → ℝ≥0∞)
    (hdir : ∀ n x, Tendsto (fun j => d n j x) atTop (𝓝 (dlim n x)))
    (hcomparison : ∀ n, ∀ᶠ j in atTop, ∀ x, d n j x ≤ r j x)
    (hminimal : ∀ x, rmin x = ⨆ n, dlim n x)
    (hcompact : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ (ms : ℕ → ℕ), StrictMono ms ∧ ∃ rlim : C(X, ℝ≥0∞),
        Tendsto (fun j => r (ns (ms j))) atTop (𝓝 rlim)) :
    Tendsto r atTop (𝓝 rmin) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, rlim, hlim⟩ := hcompact ns hns
  have hindex := hns.comp hms.tendsto_atTop
  have hpoint (x : X) : Tendsto (fun j => r (ns (ms j)) x) atTop (𝓝 (rlim x)) :=
    (continuous_eval_const x).tendsto rlim |>.comp hlim
  have hdom : ∀ x, rmin x ≤ rlim x := by
    intro x
    rw [hminimal x]
    apply iSup_le
    intro n
    exact le_of_tendsto_of_tendsto ((hdir n x).comp hindex) (hpoint x)
      ((hindex.eventually (hcomparison n)).mono (fun _ hj => hj x))
  have hfatou : ∫⁻ x, rlim x ∂m ≤ 1 := by
    have he : (fun x => liminf (fun j => r (ns (ms j)) x) atTop) = rlim :=
      funext fun x => (hpoint x).liminf_eq
    calc
      _ = ∫⁻ x, liminf (fun j => r (ns (ms j)) x) atTop ∂m := by rw [he]
      _ ≤ liminf (fun j => ∫⁻ x, r (ns (ms j)) x ∂m) atTop :=
        lintegral_liminf_le (fun j => (r (ns (ms j))).continuous.measurable)
      _ ≤ 1 := liminf_le_of_frequently_le' (Frequently.of_forall (fun j => hmass _))
  have heq : m.withDensity rmin = m.withDensity rlim :=
    probability_eq_of_domination_and_mass_le_one _ _
      (withDensity_mono (Eventually.of_forall hdom)) (by
        simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hfatou)
  have hae : (rmin : X → ℝ≥0∞) =ᵐ[m] rlim :=
    (withDensity_eq_iff_of_sigmaFinite rmin.continuous.measurable.aemeasurable
      rlim.continuous.measurable.aemeasurable).mp heq
  have hfun := MeasureTheory.Measure.eq_of_ae_eq hae rmin.continuous rlim.continuous
  have hr : rlim = rmin := ContinuousMap.ext (fun x => (congrFun hfun x).symm)
  exact ⟨ms, hr ▸ hlim⟩

end RicciFlow.VolumeDichotomy
