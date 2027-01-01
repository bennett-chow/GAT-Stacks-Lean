/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceDensitySmoothness
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetimeCoverage
import RicciFlow.VolumeDichotomy.ClosedNativeSliceDensityPotential

/-! # The actual distinguished density and its calibrated potential on the covered spacetime -/
noncomputable section
open Set Filter Function Topology Manifold RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (S : MetricFlowPair.{u} I) (ord : S.times.OrdConnected)
  (A : Set S.flow.RegularChart) (n : ℕ)

/-- The normalized potential with the fixed Nash entropy anchor subtracted, evaluated
using the actual density at the covered regular point and its physical time. -/
def coveredDistinguishedPotential (W : ℝ) (x : CoveredRegularSpacetime S.flow A n) : ℝ :=
  -Real.log (nonterminalDensity ord S.conjugate (CoveredRegularSpacetime.nativePoint x).val) -
    (n : ℝ) / 2 * Real.log (4 * Real.pi * (0 - CoveredSpacetime.clock x)) - W

set_option backward.isDefEq.respectTransparency false in
-- The native and regular-part charts carry the same spatial model and topology.
/-- On any selected family of native regular charts the actual distinguished density is
strictly positive and jointly smooth on the entire covered spacetime. -/
theorem covered_distinguished_density_positive_and_joint_smooth
    {H : ℝ≥0} (conc : S.flow.IsHConcentrated H) :
    let v (x : CoveredRegularSpacetime S.flow A n) :=
      nonterminalDensity ord S.conjugate (CoveredRegularSpacetime.nativePoint x).val
    (∀ x, 0 < v x) ∧ ContMDiff (coveredSpacetimeModel n) 𝓘(ℝ) ∞ v := by
  intro v
  constructor
  · intro x
    let z := CoveredRegularSpacetime.nativePoint x
    have inside : (z.val.time : ℝ) ∈ interior S.times := x.property.1
    obtain ⟨a,b,⟨at',tb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (mem_interior_iff_mem_nhds.mp inside)
    obtain ⟨s, as', st⟩ := exists_between at'
    obtain ⟨q, tq, qb⟩ := exists_between tb
    exact nonterminalDensity_pos_of_mem_regularPart S ord z.property
      ⟨s, sub ⟨as', st.trans tb⟩, st⟩ ⟨q, sub ⟨at'.trans tq, qb⟩, tq⟩
  · intro x
    obtain ⟨φ, hφ, hn, p, rfl⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime x
    apply φ.toRegularPartChart.contMDiffAt_of_comp_toCoveredSpacetime
      (A := RegularChart.toRegularPartChart '' A) (by
        rintro _ ⟨ψ, _, rfl⟩ _ ⟨χ, _, rfl⟩
        exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
          conc.transitionsTimeIndependent χ) (mem_image_of_mem _ hφ) hn
    let g (q : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier) : ℝ × φ.Carrier :=
      ((q.1 : ℝ), q.2)
    have smoothG : ContMDiff ((𝓘(ℝ)).prod (𝓡 φ.dim)) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞ g :=
      (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
    have atP : (p.1 : ℝ) ∈ interior φ.times := interior_mono (fun _ h => h.1) p.1.property
    have op : IsOpen {q : ℝ × φ.Carrier | q.1 ∈ interior φ.times} :=
      isOpen_interior.preimage continuous_fst
    have smooth := (closedRegularChart_density_smooth_on_interior ord S.conjugate φ).contMDiffAt
      (op.mem_nhds (show g p ∈ {q : ℝ × φ.Carrier | q.1 ∈ interior φ.times} from atP))
    have agree : v ∘ φ.toCoveredRegularSpacetime hφ hn =
        pullFun φ id (nonterminalDensity ord S.conjugate) ∘ g := by
      funext q
      have adm : (q.1 : ℝ) ∈ φ.times := (interior_subset q.1.property).1
      simpa only [Function.comp_apply, g, SmoothConvergence.pullFun, dite_eq_left adm, id_eq] using
        (show v (φ.toCoveredRegularSpacetime hφ hn q) =
          nonterminalDensity ord S.conjugate (φ.toSpaceTime (q.2, ⟨q.1, adm⟩)) from rfl)
    change ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ (v ∘ φ.toCoveredRegularSpacetime hφ hn) p
    rw [agree]
    exact smooth.comp p smoothG.contMDiffAt

/-- The calibrated potential for the strict negative clock is jointly smooth on the actual
covered spacetime, including the original radius-zero set wherever the chart is regular. -/
theorem covered_distinguished_potential_joint_smooth {H : ℝ≥0} (conc : S.flow.IsHConcentrated H)
    (past : S.times ⊆ Iio (0 : ℝ)) (W : ℝ) :
    ContMDiff (coveredSpacetimeModel n) 𝓘(ℝ) ∞ (coveredDistinguishedPotential S ord A n W) := by
  obtain ⟨pos, density⟩ := covered_distinguished_density_positive_and_joint_smooth S ord A n conc
  have clock := CoveredRegularSpacetime.contMDiff_clock (A := A) (n := n) conc
  intro x
  have age : 0 < 4 * Real.pi * (0 - CoveredSpacetime.clock x) := mul_pos
    (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr (past (interior_subset x.property.1)))
  have smAge : ContMDiff (coveredSpacetimeModel n) 𝓘(ℝ) ∞
      (fun y : CoveredRegularSpacetime S.flow A n =>
        4 * Real.pi * (0 - CoveredSpacetime.clock y)) :=
    contMDiff_const.mul (contMDiff_const.sub clock)
  have logV := (Real.contDiffAt_log.mpr (pos x).ne').comp_contMDiffAt
    (f := fun y : CoveredRegularSpacetime S.flow A n =>
      nonterminalDensity ord S.conjugate (CoveredRegularSpacetime.nativePoint y).val) (density x)
  have logAge := (Real.contDiffAt_log.mpr age.ne').comp_contMDiffAt
    (f := fun y : CoveredRegularSpacetime S.flow A n =>
      4 * Real.pi * (0 - CoveredSpacetime.clock y))
    (smAge x)
  exact (logV.neg.sub (contMDiffAt_const.mul logAge)).sub contMDiffAt_const

end RicciFlow.VolumeDichotomy
