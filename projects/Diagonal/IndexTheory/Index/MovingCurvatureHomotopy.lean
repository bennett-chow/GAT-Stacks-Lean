import IndexTheory.Index.RestrictedCurvatureHomotopy
import IndexTheory.Index.SplitKernelFamily
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.Linter

/-! Joint parameter/point continuity on actual moving derivative kernels.
The fixed carrier is the actual kernel at the center, transported to each
nearby literal kernel by the already proved bounded kernel frame. -/
noncomputable section
set_option Elab.async false
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MovingCurvatureHomotopy
open Set Topology
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (G : P × E → F) (x₀ : P × E)
  (R : F →L[ℝ] P × E)
  (hR : (fderiv ℝ G x₀).comp R = ContinuousLinearMap.id ℝ F)

/-- Actual nearby points where the center projection and varying derivative
still give invertible coordinates. -/
def domain : Set (P × E) := (fderiv ℝ G) ⁻¹'
  SplitKernelFamily.domain (fderiv ℝ G x₀) R hR

theorem center_mem_domain : x₀ ∈ domain G x₀ R hR :=
  SplitKernelFamily.center_mem_domain (fderiv ℝ G x₀) R hR

theorem isOpen_domain [CompleteSpace (P × E)] (hG : ContDiff ℝ ∞ G) :
    IsOpen (domain G x₀ R hR) :=
  (SplitKernelFamily.isOpen_domain (fderiv ℝ G x₀) R hR).preimage
    (hG.continuous_fderiv (by simp))

/-- Exact CLE from the actual center kernel onto the actual nearby kernel. -/
def kernelEquiv (x : domain G x₀ R hR) :
    (fderiv ℝ G x₀).ker ≃L[ℝ] (fderiv ℝ G x.val).ker :=
  SplitKernelFamily.kernelEquiv (fderiv ℝ G x₀) R hR x.property

/-- The actual restricted curvature homotopy written on the fixed center
kernel, using the genuine ambient-valued nearby kernel frame. -/
def family (f1 f2 : P × E → Z) (xt : domain G x₀ R hR × ℝ) :
    (fderiv ℝ G x₀).ker →L[ℝ] Z :=
  (fderiv ℝ f2 xt.1.val + xt.2 • (fderiv ℝ f1 xt.1.val - fderiv ℝ f2 xt.1.val)).comp
    (SplitKernelFamily.frame (fderiv ℝ G x₀) R hR (fderiv ℝ G xt.1.val))

/-- The fixed-model map is exactly the original restricted map composed with
the actual kernel equivalence, not a same-dimensional replacement. -/
theorem family_identification (f1 f2 : P × E → Z) (xt : domain G x₀ R hR × ℝ) :
    family G x₀ R hR f1 f2 xt =
      (RestrictedCurvatureHomotopy.family G f1 f2 xt.1.val xt.2).comp
        (kernelEquiv G x₀ R hR xt.1).toContinuousLinearMap := by
  ext v
  rfl

/-- Operator-norm continuity jointly in the actual point and real homotopy
parameter, on the open original point neighborhood times the real line. -/
theorem continuous_family [CompleteSpace (P × E)]
    (hG : ContDiff ℝ ∞ G) (f1 f2 : P × E → Z)
    (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) :
    Continuous (family G x₀ R hR f1 f2) := by
  have hmap : Continuous (fun x : domain G x₀ R hR =>
      (⟨fderiv ℝ G x.val, x.property⟩ : SplitKernelFamily.domain (fderiv ℝ G x₀) R hR)) :=
    ((hG.continuous_fderiv (by simp)).comp continuous_subtype_val).subtype_mk _
  have hframe : Continuous (fun xt : domain G x₀ R hR × ℝ =>
      SplitKernelFamily.frame (fderiv ℝ G x₀) R hR (fderiv ℝ G xt.1.val)) :=
    (SplitKernelFamily.continuousOn_frame (fderiv ℝ G x₀) R hR).domRestrict.comp
      (hmap.comp continuous_fst)
  have ha := (h2.continuous_fderiv (by simp)).comp
    (continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : domain G x₀ R hR × ℝ → _)))
  have hb := (h1.continuous_fderiv (by simp)).comp
    (continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : domain G x₀ R hR × ℝ → _)))
  exact (ha.add (continuous_snd.smul (hb.sub ha))).clm_comp hframe

/-- The exact center frame is the original kernel inclusion. -/
theorem family_center (f1 f2 : P × E → Z) (t : ℝ) :
    family G x₀ R hR f1 f2 (⟨x₀,center_mem_domain G x₀ R hR⟩,t) =
      RestrictedCurvatureHomotopy.family G f1 f2 x₀ t := by
  ext v
  change (fderiv ℝ f2 x₀ + t • (fderiv ℝ f1 x₀ - fderiv ℝ f2 x₀))
    (SplitKernelFamily.frame (fderiv ℝ G x₀) R hR (fderiv ℝ G x₀) v) = _
  rw [SplitKernelFamily.frame_center]
  rfl

/-- Actual Fredholmness and index transport through the actual kernel CLE. -/
theorem fredholm_index [CompleteSpace (P × E)] [CompleteSpace Z]
    (f1 f2 : P × E → Z) (xt : domain G x₀ R hR × ℝ)
    (hbase : (LevelSetFredholmCriticalValues.restrictedDerivative G f2 xt.1.val).IsFredholm)
    (hc : IsCompactOperator (fderiv ℝ f1 xt.1.val - fderiv ℝ f2 xt.1.val)) :
    (family G x₀ R hR f1 f2 xt).IsFredholm ∧
      (family G x₀ R hR f1 f2 xt).toLinearMap.index =
        (LevelSetFredholmCriticalValues.restrictedDerivative G f2 xt.1.val).toLinearMap.index := by
  have h := RestrictedCurvatureHomotopy.fredholm_index G f1 f2 xt.1.val hbase hc xt.2
  let e := kernelEquiv G x₀ R hR xt.1
  rw [family_identification]
  refine ⟨h.1.comp e.isFredholm,?_⟩
  have hz : e.toContinuousLinearMap.toLinearMap.index = 0 :=
    LinearMap.index_of_bijective e.bijective
  rw [h.1.index_comp e.isFredholm, hz, add_zero]
  exact h.2

end IndexTheory.Index.MovingCurvatureHomotopy
#lint- only unusedArguments simpNF synTaut
