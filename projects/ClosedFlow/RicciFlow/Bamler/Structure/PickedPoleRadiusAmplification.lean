/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.RegularSlabRadiusAmplification

/-! # Original-radius amplification at the actual picked fiber poles

Only the spatial basepoint of the packed data is changed. The solution,
carrier, supplied kernel and original two-sided curvature radius are retained.
The physical terminal time may be any earlier pole in the supplied kernel slab.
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

/-- Near-maximal entropy at an arbitrary original point and pole time gives
an admissible radius for the same original full solution. -/
theorem exists_picked_original_radius_bound_of_regular_slab_entropy
    (hdim : Module.finrank ℝ E = 4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ X : ClosedUnitRicciSource.{u} E,
      ∀ q : X.data.M, ∀ τ R r : ℝ, 0 < R → 0 < r → r < ε * R →
        Icc (τ - R ^ 2) (τ + r ^ 2) ⊆ X.domain.regular →
        τ ≤ X.time → X.kernelStart ≤ τ - R ^ 2 →
        -ε ≤ pointedNashEntropy X.data.S.base.metric X.kernel (τ - R ^ 2) τ q →
        ENNReal.ofReal r ≤ curvatureRadius X.data.S q τ := by
  obtain ⟨ε, hε, hbound⟩ := exists_entropy_regularity_on_original_regular_slabs.{u} hdim
  refine ⟨min ε 1, lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro X q τ R r hR hr hsmall hreg hτ hstart hN
  let Y : ClosedUnitRicciSource.{u} E :=
    { X with data := { X.data with basepoint := q } }
  have hsmall' : r < ε * R := hsmall.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  have hrR : r < R := by
    calc
      r < min ε 1 * R := hsmall
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right (min_le_right ε 1) hR.le
      _ = R := one_mul R
  have hsquares : r ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hr.le hR.le).mpr hrR.le
  have hN' : -ε ≤ pointedNashEntropy X.data.S.base.metric X.kernel (τ - R ^ 2) τ q :=
    (neg_le_neg (min_le_left _ _)).trans hN
  have hadm : IsCurvatureRadius X.data.S q τ r := by
    refine ⟨hr, ?_⟩
    intro s _ htime y hy
    have hs : s ∈ Icc (τ - R ^ 2) (τ + r ^ 2) := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp htime
      constructor <;> linarith
    have hm := hbound Y (τ - R ^ 2) (τ + r ^ 2) τ R hR hreg le_rfl
      (by nlinarith [sq_nonneg r]) hτ hstart hN' r ⟨hr, hsmall'⟩ s hs
      (abs_le.mp htime |>.elim (fun h₁ h₂ => ⟨by linarith, by linarith⟩)) y hy
    simpa only [SolutionFamily.rm04, metricRm04_apply] using hm
  exact hadm.le_radius

/-- For the SAME actual picked points and times, every fixed multiplier
(in particular ten) follows from produced near-maximal entropy scales.
Only the single tested multiplier's regular slab is required. -/
theorem eventually_picked_original_radius_ge_mul_of_regular_slab_entropy_scales
    (hdim : Module.finrank ℝ E = 4) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (q : ∀ i, (X i).data.M) (τ r R : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hR : ∀ i, 0 < R i)
    (hτ : ∀ i, τ i ≤ (X i).time)
    (hstart : ∀ i, (X i).kernelStart ≤ τ i - R i ^ 2)
    (hnear : ∀ ε > 0, ∀ᶠ i in atTop,
      -ε ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
        (τ i - R i ^ 2) (τ i) (q i))
    (hlarge : Tendsto (fun i => R i / r i) atTop atTop) :
    ∀ factor > 0,
      (∀ᶠ i in atTop, Icc (τ i - R i ^ 2) (τ i + (factor * r i) ^ 2) ⊆
        (X i).domain.regular) →
      ∀ᶠ i in atTop, ENNReal.ofReal (factor * r i) ≤
        curvatureRadius (X i).data.S (q i) (τ i) := by
  obtain ⟨ε, hε, _, hbound⟩ := exists_picked_original_radius_bound_of_regular_slab_entropy hdim
  intro factor hfactor hregular
  filter_upwards [hnear ε hε, hlarge.eventually (eventually_gt_atTop (factor / ε)),
    hregular] with i hNi hratio hreg
  have hsmall : factor * r i < ε * R i := by
    simpa only [mul_comm] using (div_lt_div_iff₀ hε (hr i)).mp hratio
  exact hbound (X i) (q i) (τ i) (R i) (factor * r i) (hR i)
    (mul_pos hfactor (hr i)) hsmall hreg (hτ i) (hstart i) hNi

end RicciFlow.Bamler.Structure
