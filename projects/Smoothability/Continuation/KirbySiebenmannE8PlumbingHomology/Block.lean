import Continuation.KirbySiebenmannE8Plumbing.Disk
import Smoothability.Kummer.ResolutionHomology
import Smoothability.Kummer.ResolutionBallRetraction

/-! The compact vertex disk retracts onto its actual projective-line core. -/
noncomputable section
open Set Topology Metric unitInterval
open scoped ContinuousMap
namespace Smoothability.EightPlumbing
open Kummer DifferentialGeometry.Topology

private theorem scale_mem (a : ℂ) (ha : ‖a‖ ≤ 1) (x : DiskBundle) :
    resolutionScale (a, x.val) ∈ diskSet := by
  have hs (s : ℂ) (h : s ∈ closedBall (0 : ℂ) 1) : a * s ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (mem_closedBall_zero_iff.mp h)
  rcases x.property with ⟨⟨s, t⟩, ⟨h₁, h₂⟩, he⟩ | ⟨⟨s, t⟩, ⟨h₁, h₂⟩, he⟩
  · rw [← he, resolutionScale_left]
    exact Or.inl ⟨(a * s, t), ⟨hs _ h₁, h₂⟩, rfl⟩
  · rw [← he, resolutionScale_right]
    exact Or.inr ⟨(a * s, t), ⟨hs _ h₁, h₂⟩, rfl⟩

private theorem zeroSection_resolutionBase (x : Resolution) :
    resolutionZeroSection (resolutionBase x) = resolutionScale (0, x) := by
  rcases exists_resolution_chart_norm_le_one x with ⟨z, _, rfl⟩ | ⟨z, _, rfl⟩
  · rw [resolutionBase_left, resolutionZeroSection_left, resolutionScale_left, zero_mul]
  · rw [resolutionBase_right, resolutionZeroSection_right, resolutionScale_right, zero_mul]

def vertexBase : C(DiskBundle, ProjectiveLine) :=
  resolutionBase.comp (ContinuousMap.subtypeVal diskSet)

private theorem boundedScale (t : I) : ‖1 - (t.val : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  exact sub_le_self _ t.property.1

/-- The complete compact vertex block contracts its normal fibers through actual disk points,
fixing the entire zero section, including for all boundary points of the constituent bidisks. -/
def blockDeformation : ContinuousMap.HomotopyRel (ContinuousMap.id DiskBundle)
    (zeroSection.comp vertexBase) (range zeroSection) where
  toFun p := ⟨resolutionScale (1 - (p.1.val : ℂ), p.2.val), scale_mem _ (boundedScale p.1) p.2⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by
    apply Subtype.ext
    change resolutionScale (1 - ((1 : I).val : ℂ), x.val) =
      resolutionZeroSection (resolutionBase x.val)
    simp [zeroSection_resolutionBase]
  prop' t x hx := by
    obtain ⟨p, rfl⟩ := hx
    apply Subtype.ext
    exact resolutionScale_fix_exceptional _ _
      (exceptionalProjectiveLineHomeomorph.symm p).property

def coreBlockHomotopyEquiv : ProjectiveLine ≃ₕ DiskBundle where
  toFun := zeroSection
  invFun := vertexBase
  left_inv := by
    have he : vertexBase.comp zeroSection = ContinuousMap.id ProjectiveLine := by
      ext p
      exact resolutionBase_zeroSection p
    rw [he]
  right_inv := ⟨blockDeformation.toHomotopy.symm⟩

/-- The map on integral singular homology induced by the geometric zero section is an
equivalence in every degree, in particular in degree two. -/
theorem homologyMap_zeroSection_bijective (n : ℕ) :
    Function.Bijective (integralSingularHomologyMap n zeroSection) :=
  (integralSingularHomologyHomotopyEquiv n coreBlockHomotopyEquiv).bijective

end Smoothability.EightPlumbing
