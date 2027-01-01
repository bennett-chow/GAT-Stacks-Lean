import Continuation.SpinCCompatibility.DeterminantCompatibility
import Continuation.SpinCCompatibility.Donor.CotangentSmoothness

/-! # Smoothness of the actual flat determinant connection -/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
open IndexTheory.Index IndexTheory.Index.Spin4

namespace Smoothability.SpinSpinCCompatibility
local notation "V" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

local instance DeterminantRegularity_local_1
    (x : M) : IsTopologicalAddGroup ((spinCCocycle c).determinantCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup ℂ)
local instance DeterminantRegularity_local_2
    (x : M) : ContinuousSMul ℝ ((spinCCocycle c).determinantCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- The flat determinant connection sends actual smooth sections to smooth Hom-bundle sections. -/
theorem contMDiff_determinantCovariantDerivative
    (f : ∀ x, (spinCCocycle c).determinantCore.Fiber x)
    (hf : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun y => (⟨y, f y⟩ : TotalSpace ℂ (spinCCocycle c).determinantCore.Fiber))) :
    ContMDiff I (I.prod 𝓘(ℝ, V →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, (spinCConnectionForms c).determinantCovariantDerivative f y⟩ :
        TotalSpace (V →L[ℝ] ℂ)
          (fun y => TangentSpace I y →L[ℝ] (spinCCocycle c).determinantCore.Fiber y))) := by
  have hf' := (determinantSection_contMDiff_iff c f).mp hf
  intro x
  have hd := DeterminantConnection4.Helpers.contMDiffAt_mvfderiv_hom (hf' x)
  rw [contMDiffAt_hom_bundle] at hd ⊢
  refine ⟨contMDiffAt_id, hd.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [(c.cover x).isOpen.mem_nhds (c.mem_cover x)] with y hy
  ext v
  simp only [ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rw [(spinCCocycle c).determinantRealCore.trivializationAt_continuousLinearMapAt hy]
  change coreChartCoordinates (spinCCocycle c).determinantRealCore x
    (fun z => (spinCConnectionForms c).determinantCovariantDerivative f z
      ((trivializationAt V (TangentSpace I) x).symmL ℝ z v)) y = _
  rw [determinantCoordinates_eq, determinantCovariantDerivative_eq]
  rfl

/-- The exact smooth determinant-connection input required by the donor index theorem. -/
theorem determinantCovariantDerivative_contMDiff :
    (spinCConnectionForms c).determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ := by
  constructor
  constructor
  intro f hf
  rw [contMDiffOn_univ] at hf ⊢
  exact contMDiff_determinantCovariantDerivative c f (by simpa using hf)

end Smoothability.SpinSpinCCompatibility
