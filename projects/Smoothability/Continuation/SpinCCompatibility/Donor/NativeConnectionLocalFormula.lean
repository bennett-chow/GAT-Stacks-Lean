import Continuation.SpinCCompatibility.Donor.MvfderivCLM
import Continuation.SpinCCompatibility.Donor.NativeConnection4

/-! Selected donor NativeConnectionLocalFormula declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*}

section Core
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]
variable [∀ x, IsTopologicalAddGroup (Z.Fiber x)] [∀ x, ContinuousSMul ℝ (Z.Fiber x)]

theorem coreChartCovariantDerivative_localFormula
    (A : ι → ∀ x : M, TangentSpace I x →L[ℝ] (F →L[ℝ] F))
    (hA : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ X : TangentSpace I x,
      mvfderiv I (Z.coordChange i j) x X + (A j x X).comp (Z.coordChange i j x) =
        (Z.coordChange i j x).comp (A i x X))
    {s : ∀ x, Z.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, s y⟩ : TotalSpace F Z.Fiber)) x)
    (i : ι) (hx : x ∈ Z.baseSet i) (X : TangentSpace I x) :
    Z.coordChange (Z.indexAt x) i x (coreChartCovariantDerivative Z A s x X) =
      mvfderiv I (coreChartCoordinates Z i s) x X +
        A i x X (coreChartCoordinates Z i s x) := by
  let k := Z.indexAt x
  have hxk : x ∈ Z.baseSet k := Z.mem_baseSet_at x
  have hcoord := mdifferentiableAt_coreChartCoordinates Z hs k hxk
  have hU : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) (Z.coordChange k i) x :=
    ((Z.contMDiffOn_coordChange (n := ∞) I k i).contMDiffAt
      (((Z.isOpen_baseSet k).inter (Z.isOpen_baseSet i)).mem_nhds ⟨hxk, hx⟩)).mdifferentiableAt
        (by simp)
  have heq : (fun y => Z.coordChange k i y (coreChartCoordinates Z k s y)) =ᶠ[𝓝 x]
      coreChartCoordinates Z i s := by
    filter_upwards [(Z.isOpen_baseSet k).mem_nhds hxk, (Z.isOpen_baseSet i).mem_nhds hx]
      with y hyk hyi
    exact coreChartCoordinates_overlap Z s k i y ⟨hyk, hyi⟩
  have hd : mvfderiv I (coreChartCoordinates Z i s) x =
      (Z.coordChange k i x).comp (mvfderiv I (coreChartCoordinates Z k s) x) +
        (ContinuousLinearMap.apply ℝ F (coreChartCoordinates Z k s x)).comp
          (mvfderiv I (Z.coordChange k i) x) := by
    rw [← hU.mvfderiv_clm_apply hcoord]
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  have hcoeff := congrArg (fun L : F →L[ℝ] F => L (show F from s x))
    (hA k i x ⟨hxk, hx⟩ X)
  change mvfderiv I (Z.coordChange k i) x X (s x) +
    A i x X (Z.coordChange k i x (s x)) = Z.coordChange k i x (A k x X (s x)) at hcoeff
  rw [coreChartCovariantDerivative_apply, map_add, hd]
  change Z.coordChange k i x (mvfderiv I (coreChartCoordinates Z k s) x X) +
    Z.coordChange k i x (A k x X (s x)) =
    (Z.coordChange k i x (mvfderiv I (coreChartCoordinates Z k s) x X) +
      mvfderiv I (Z.coordChange k i) x X (coreChartCoordinates Z k s x)) +
        A i x X (coreChartCoordinates Z i s x)
  have hsel : coreChartCoordinates Z k s x = s x := coreChartCoordinates_selected Z s x
  rw [hsel]
  change _ = _ + A i x X (Z.coordChange k i x (s x))
  rw [add_assoc, hcoeff]

end Core

end
end IndexTheory.Index.Spin4
