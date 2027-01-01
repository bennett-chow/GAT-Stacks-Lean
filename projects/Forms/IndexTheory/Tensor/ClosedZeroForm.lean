import DifferentialGeometry.Tensor.Exterior.ZeroForm
import Mathlib.Analysis.Calculus.MeanValue

/-! # Closed zero-forms are precisely locally constant functions

The chart mean-value argument is adapted from the existing private local
potential-uniqueness proof in `DifferentialGeometry.Tensor.Exterior.GlobalPoincare`.
No compactness, connectedness, orientation or positive dimension is assumed.
-/
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Function Filter DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem eventuallyEq_const_of_mvfderiv_eq_zero
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hdf : ∀ y ∈ U, ∀ v : TangentSpace I y,
      mvfderiv (I := I) f y v = 0) :
    f =ᶠ[𝓝 x] fun _ => f x := by
  let z0 : E := extChartAt I x x
  have htarget : (extChartAt I x).target ∈ 𝓝 z0 :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  have hUcoord : (extChartAt I x).symm ⁻¹' U ∈ 𝓝 z0 := by
    apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
    simpa only [z0, (extChartAt I x).left_inv (mem_extChartAt_source x)] using
      hU.mem_nhds hxU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem htarget hUcoord)
  let B : Set E := Metric.ball z0 r
  let q : E → ℝ := f ∘ (extChartAt I x).symm
  have hBtarget : B ⊆ (extChartAt I x).target := fun z hz =>
    (hball (by simpa only [B] using hz)).1
  have hBU : ∀ z ∈ B, (extChartAt I x).symm z ∈ U := fun z hz =>
    (hball (by simpa only [B] using hz)).2
  have hqdiff : DifferentiableOn ℝ q B := by
    intro z hz
    let y := (extChartAt I x).symm z
    have hytarget : z ∈ (extChartAt I x).target := hBtarget hz
    have hyU : y ∈ U := hBU z hz
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm z :=
      (mdifferentiableWithinAt_extChartAt_symm hytarget).mdifferentiableAt
        (by simp [I.range_eq_univ])
    have hfAt : MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
      ((hf y hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)
    have hqAt : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) q z :=
      hfAt.comp z hsymm
    exact hqAt.differentiableAt.differentiableWithinAt
  have hqderiv : ∀ z ∈ B, fderiv ℝ q z = 0 := by
    intro z hz
    let y := (extChartAt I x).symm z
    have hytarget : z ∈ (extChartAt I x).target := hBtarget hz
    have hyU : y ∈ U := hBU z hz
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm z :=
      (mdifferentiableWithinAt_extChartAt_symm hytarget).mdifferentiableAt
        (by simp [I.range_eq_univ])
    have hfAt : MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
      ((hf y hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)
    apply ContinuousLinearMap.ext
    intro w
    let v : TangentSpace 𝓘(ℝ, E) z :=
      (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm w
    have hchain := mvfderiv_comp_apply z hfAt hsymm v
    have hzero := hdf y hyU
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm z v)
    rw [hzero] at hchain
    have hmodel := mvfderiv_model_apply_eq_fderiv (f := q) v
    rw [hchain] at hmodel
    have hv : tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z v = w :=
      ContinuousLinearEquiv.apply_symm_apply _ w
    rw [hv] at hmodel
    change fderiv ℝ q z w = 0
    exact hmodel.symm
  have hconst : ∀ z ∈ B, q z = q z0 := by
    intro z hz
    exact (convex_ball z0 r).is_const_of_fderivWithin_eq_zero hqdiff
      (fun y hy => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, hqderiv y hy]) hz
      (Metric.mem_ball_self hr)
  have hpre : (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' B ∈ 𝓝 x :=
    (isOpen_extChartAt_preimage' x Metric.isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩
  filter_upwards [hpre] with y hy
  have hyright : (extChartAt I x).symm (extChartAt I x y) = y :=
    (extChartAt I x).left_inv hy.1
  have hxright : (extChartAt I x).symm z0 = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  simpa only [q, Function.comp_apply, hyright, hxright] using hconst _ hy.2


/-- The actual exterior derivative of a zero-form is the ordinary manifold
 derivative of its corresponding smooth function. -/
theorem exteriorDerivative_zeroForm_apply (α : DifferentialForm I M 0)
    (x : M) (v : TangentSpace I x) :
    exteriorDerivative α x (fun _ : Fin 1 => v) = mvfderiv I (toFunction α) x v := by
  have h := exteriorDerivative_ofFunction_apply (toFunction α) (contMDiff_toFunction α) x v
  change (exteriorDerivative α x).toFun (fun _ : Fin 1 => v) = _
  simpa only [ofFunction_toFunction] using h

/-- Closed zero-forms are locally constant; a disconnected manifold need not
have a single common constant value. -/
theorem exteriorDerivative_zeroForm_eq_zero_iff (α : DifferentialForm I M 0) :
    exteriorDerivative α = 0 ↔ IsLocallyConstant (toFunction α) := by
  constructor
  · intro h
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    apply eventuallyEq_const_of_mvfderiv_eq_zero isOpen_univ (mem_univ x)
      (contMDiff_toFunction α).contMDiffOn
    intro y _ v
    rw [← exteriorDerivative_zeroForm_apply, h]
    rfl
  · intro h
    ext x v
    change exteriorDerivative α x v = 0
    have hv : v = fun _ : Fin 1 => v 0 := by
      funext i
      have hi : i = 0 := Fin.fin_one_eq_zero i
      rw [hi]
    rw [hv, exteriorDerivative_zeroForm_apply]
    have he : toFunction α =ᶠ[𝓝 x] fun _ => toFunction α x := h.eventually_eq x
    have hm : mfderiv I 𝓘(ℝ, ℝ) (toFunction α) x = 0 := by
      rw [he.mfderiv_eq, mfderiv_const]
      simp
    simp [mvfderiv, hm]

end DifferentialGeometry.DifferentialForm
