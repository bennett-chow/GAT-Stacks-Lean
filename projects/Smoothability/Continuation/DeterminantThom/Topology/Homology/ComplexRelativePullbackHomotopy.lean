/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineContractibleChart

/-! # ComplexRelativePullbackHomotopy
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.ComplexRelativePullbackHomotopy
open Set Topology DifferentialGeometry.Topology ComplexLocalThomClass
variable {Y : Type} [TopologicalSpace Y] (S : Set Y)

/-- For maps to the genuine punctured complex-plane pair, an actual homotopy
of the punctured restrictions determines the WHOLE relative degree-two map.
This uses surjectivity of the original connecting map, not a Thom axiom. -/
theorem map_eq_of_punctured_homotopic (f g : C(Y, ℂ))
    (hf : MapsTo f S puncturedPlane) (hg : MapsTo g S puncturedPlane)
    (H : (singularPairRestriction f hf).Homotopic (singularPairRestriction g hg)) :
    integralRelativeCohomologyMap 2 f hf = integralRelativeCohomologyMap 2 g hg := by
  have hs := (integralRelativeCohomologyConnecting_bijective_of_contractibleSpace
    1 (by decide) puncturedPlane).surjective
  have hm := integralSingularCohomologyMap_eq_of_homotopic H 1
  apply LinearMap.ext
  intro α
  obtain ⟨β, rfl⟩ := hs α
  have h₁ := LinearMap.congr_fun (integralRelativeCohomologyConnecting_natural 1 f hf) β
  have h₂ := LinearMap.congr_fun (integralRelativeCohomologyConnecting_natural 1 g hg) β
  rw [hm] at h₁
  exact h₁.trans h₂.symm

/-- A continuously varying nonzero scalar homotopy gives an actual homotopy
on the punctured source, preserving the original cohomology class. -/
theorem scalar_homotopy (f : C(Y, ℂ)) (hf : MapsTo f S puncturedPlane)
    (a b : C(Y, ℂ)) (ha : ∀ y, a y ≠ 0) (hb : ∀ y, b y ≠ 0)
    (H : a.Homotopy b) (hH : ∀ t y, H (t, y) ≠ 0) :
    integralRelativeCohomologyMap 2 (a*f) (show MapsTo (a*f) S puncturedPlane from fun y hy =>
      mul_ne_zero (ha y) (hf hy)) =
      integralRelativeCohomologyMap 2 (b*f) (show MapsTo (b*f) S puncturedPlane from fun y hy
        => mul_ne_zero (hb y) (hf hy)) := by
  apply map_eq_of_punctured_homotopic
  refine ⟨{
    toFun := fun p => ⟨H (p.1, p.2.val)*f p.2.val,
      mul_ne_zero (hH p.1 p.2.val) (hf p.2.property)⟩,
    continuous_toFun := ?_,
    map_zero_left := ?_,
    map_one_left := ?_ }⟩
  · exact ((H.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).mul
      (f.continuous.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · intro y
    apply Subtype.ext
    exact congrArg (fun z => z*f y.val) (H.map_zero_left y.val)
  · intro y
    apply Subtype.ext
    exact congrArg (fun z => z*f y.val) (H.map_one_left y.val)

end IndexTheory.Index.ComplexRelativePullbackHomotopy
