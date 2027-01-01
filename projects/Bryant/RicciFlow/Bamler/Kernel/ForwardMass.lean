/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClosedKernelLaterMass
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Analysis.Heat.Evolving.KernelRicciEquation
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-!
# Forward mass of the actual Ricci-flow heat kernel

Bamler I arXiv:2008.07093v3, proof of `Thm_HK_Linfty_bound`,
equation `eq_int_u_L_infty_HK`: the later-volume mass is controlled by the
initial scalar lower bound. The scalar estimate is propagated on the actual
flow, and the same kernel is restricted to the interval where it applies.

The exact bound is `exp (-Rmin * (t-s))`, for either sign of `Rmin`.
Both outer slab endpoints are allowed. The density statement requires a
strictly positive gap: values of the total kernel function at equal times
are unspecified. At equal time the actual adjoint evolution is the identity,
so its value on the constant function one is one.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped ContDiff Manifold

namespace RicciFlow.Bamler
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The later-volume mass of the same actual kernel is bounded by the
exponential of an initial scalar lower bound, which is propagated from `s`.
No sign condition on `Rmin` or connectedness assumption is needed. -/
theorem kernel_later_mass_le_exp_of_initial_scalar_lower
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t Rmin : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hR : ∀ x, Rmin ≤ metricScalarAt (S.family.metric s) x) (y : M) :
    (∫ x, K x t y s ∂sliceVolume S.family.metric t) ≤ Real.exp (-Rmin * (t - s)) := by
  let : Nonempty M := ⟨y⟩
  have hcar : Icc s t ⊆ D.carrier :=
    fun r hr => hcarrier ⟨has.trans hr.1, hr.2.trans htb⟩
  have hreg : Ioo s t ⊆ D.regular :=
    fun r hr => hflow ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩
  have hsc : ∀ r ∈ Icc s t, ∀ x, Rmin ≤ S.scalar r x := by
    intro r hr x
    obtain ⟨hden, hbar⟩ := scalar_lower_bound_slab S hS hcar hreg hR r hr
    apply le_trans ?_ (hbar x)
    apply (le_div_iff₀ hden).mpr
    have hgap : 0 ≤ r - s := sub_nonneg.mpr hr.1
    calc
      Rmin * (1 - (2 / (Module.finrank ℝ E : ℝ)) * Rmin * (r - s)) =
          Rmin - (2 / (Module.finrank ℝ E : ℝ)) * Rmin ^ 2 * (r - s) := by ring
      _ ≤ Rmin := sub_le_self _ (by positivity)
  have hKst := hK.restrict hg has hst htb
  have hgst := hg.mono has htb
  have hA := (Pseudolocality.analyticOutputs_of_full_kernel hKst hst hgst).adjointData
  have hvol : ∀ r ∈ Icc s t, ∀ x : M,
      volumeRateWithin S.family.metric s t r x ≤ -Rmin := by
    intro r hr x
    change volumeRateWithin S.base.metric s t r x ≤ -Rmin
    rw [Pseudolocality.ricci_volumeRateWithin_eq_neg_scalar S hS hst hcar hreg hgst hr x]
    exact neg_le_neg (hsc r hr x)
  exact closed_kernel_later_mass_le_exp S.family.metric hA hvol le_rfl hst le_rfl y

end RicciFlow.Bamler
