/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitRegularSlab

/-! # Radius amplification on actual interior closed source rows

Only the regular slab covering the entropy age and the TESTED forward cylinder
is used. The original full solution and its curvature radius are retained;
there is no full-domain `IsRicciFlowOn` or kernel-extension premise.

This closes the final entropy-regularity implication in the factor-ten route.
Production of large near-Euclidean entropy scales remains a separate problem.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Near-maximal entropy controls an actual admissible original radius when
the required past and forward windows lie on a regular slab. -/
theorem exists_original_radius_bound_of_regular_slab_entropy (hdim : Module.finrank ℝ E = 4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ X : ClosedUnitRicciSource.{u} E,
      ∀ R r : ℝ, 0 < R → 0 < r → r < ε * R →
        Icc (X.time - R ^ 2) (X.time + r ^ 2) ⊆ X.domain.regular →
        X.kernelStart ≤ X.time - R ^ 2 →
        -ε ≤ pointedNashEntropy X.data.S.base.metric X.kernel
          (X.time - R ^ 2) X.time X.data.basepoint →
        ENNReal.ofReal r ≤ X.radius := by
  obtain ⟨ε, hε, hbound⟩ := exists_entropy_regularity_on_original_regular_slabs.{u} hdim
  refine ⟨min ε 1, lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro X R r hR hr hsmall hreg hstart hN
  have hsmall' : r < ε * R := hsmall.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  have hrR : r < R := by
    exact hsmall.trans_le (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_right ε 1) hR.le)
  have hsquares : r ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hr.le hR.le).mpr hrR.le
  have hN' : -ε ≤ pointedNashEntropy X.data.S.base.metric X.kernel
      (X.time - R ^ 2) X.time X.data.basepoint :=
    (neg_le_neg (min_le_left _ _)).trans hN
  have hadm : IsCurvatureRadius X.data.S X.data.basepoint X.time r := by
    refine ⟨hr, ?_⟩
    intro s _ htime y hy
    have hs : s ∈ Icc (X.time - R ^ 2) (X.time + r ^ 2) := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp htime
      constructor <;> linarith
    have hm := hbound X (X.time - R ^ 2) (X.time + r ^ 2) X.time R hR
      hreg le_rfl (by nlinarith [sq_nonneg r]) le_rfl hstart hN' r ⟨hr, hsmall'⟩
      s hs (abs_le.mp htime |>.elim (fun h₁ h₂ => ⟨by linarith, by linarith⟩)) y hy
    simpa only [SolutionFamily.rm04, metricRm04_apply] using hm
  exact hadm.le_radius

/-- Every fixed multiplier, including ten, eventually holds for the ORIGINAL
two-sided radii on actual regular rows. Only the slabs used by that multiplier
are required regular. The same supplied kernels occur in the entropy bounds. -/
theorem eventually_original_radius_ge_mul_of_regular_slab_entropy_scales
    (hdim : Module.finrank ℝ E = 4)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (r R : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hR : ∀ i, 0 < R i)
    (hstart : ∀ i, (X i).kernelStart ≤ (X i).time - R i ^ 2)
    (hnear : ∀ ε > 0, ∀ᶠ i in atTop,
      -ε ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
        ((X i).time - R i ^ 2) (X i).time (X i).data.basepoint)
    (hlarge : Tendsto (fun i => R i / r i) atTop atTop) :
    ∀ factor > 0,
      (∀ᶠ i in atTop, Icc ((X i).time - R i ^ 2) ((X i).time + (factor * r i) ^ 2) ⊆
        (X i).domain.regular) →
      ∀ᶠ i in atTop, ENNReal.ofReal (factor * r i) ≤ (X i).radius := by
  obtain ⟨ε, hε, _, hbound⟩ := exists_original_radius_bound_of_regular_slab_entropy hdim
  intro factor hfactor hregular
  filter_upwards [hnear ε hε, hlarge.eventually (eventually_gt_atTop (factor / ε)),
    hregular] with i hNi hratio hreg
  have hsmall : factor * r i < ε * R i := by
    simpa only [mul_comm] using (div_lt_div_iff₀ hε (hr i)).mp hratio
  exact hbound (X i) (R i) (factor * r i) (hR i) (mul_pos hfactor (hr i)) hsmall
    hreg (hstart i) hNi

end RicciFlow.Bamler.Structure
