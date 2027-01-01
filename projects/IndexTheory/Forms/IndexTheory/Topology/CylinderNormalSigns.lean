import IndexTheory.Topology.CylinderBoundaryFaces
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Orientation
import DifferentialGeometry.Geometry.Boundary.ExtremumNormal

/-! # Signs of the actual outward normal on a cylinder

The coordinate t is regular because the domain inclusion has an invertible
differential. Its global maximum and minimum are the two end faces. Thus its
derivative on the actual outward unit normal has the expected strict sign,
for every smooth metric on the cylinder.
-/

noncomputable section
open Set Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {a b : ℝ}
  (C : SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ, ℝ)) (n+1)
    (univ ×ˢ Icc a b : Set (M × ℝ)))

/-- The time coordinate on the literal cylinder has no critical points,
including at its boundary. -/
theorem cylinder_time_mfderiv_ne_zero (x : ↥(univ ×ˢ Icc a b : Set (M × ℝ))) :
    let _ := C.toChartedSpace
    mfderiv (𝓡∂ (n+1)) 𝓘(ℝ, ℝ)
      (fun y : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) => y.val.2) x ≠ 0 := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  have he := mfderiv_comp x
    ((contMDiff_snd : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Prod.snd : M × ℝ → ℝ)).mdifferentiableAt (by simp))
    (C.contMDiff_subtype_val.mdifferentiableAt (by simp))
  obtain ⟨v,hv⟩ := (C.mfderiv_subtypeVal_bijective x).surjective (0,1)
  dsimp only
  intro hz
  have hval := congrArg (fun L => L v) hz
  have hc := congrArg (fun L => (L v : ℝ)) he
  have hs := congrArg (fun L => (L (mfderiv (𝓡∂ (n+1))
    ((𝓡 n).prod 𝓘(ℝ, ℝ)) (Subtype.val : K → M × ℝ) x v) : ℝ))
    (mfderiv_snd (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x := x.val))
  have hp : (mfderiv (𝓡∂ (n+1)) ((𝓡 n).prod 𝓘(ℝ, ℝ))
    (Subtype.val : K → M × ℝ) x v).2 = 1 := congrArg Prod.snd hv
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (hp.symm.trans (hs.symm.trans (hc.symm.trans hval)))

/-- Time increases strictly along the outward normal at the upper face. -/
theorem cylinder_time_outwardNormal_pos :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (g : SmoothRiemannianMetric (𝓡∂ (n+1)) ↥(univ ×ˢ Icc a b : Set (M × ℝ)))
      (x : BoundaryManifold (𝓡∂ (n+1)) ↥(univ ×ˢ Icc a b : Set (M × ℝ))),
      x.val.val.2 = b →
      0 < mvfderiv (I := 𝓡∂ (n+1))
        (fun y : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) => y.val.2) x.val
        (outwardNormal g x) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro g x hx
  let f := fun y : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) => y.val.2
  have hf : ContMDiff (𝓡∂ (n+1)) 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_snd.comp C.contMDiff_subtype_val
  have hm : IsLocalMax f x.val := Filter.Eventually.of_forall fun y => by
    change y.val.2 ≤ x.val.val.2
    rw [hx]
    exact y.property.2.2
  rw [outwardNormal_eq_levelSetOutwardNormal_of_isLocalMax g hm
    (hf.mdifferentiableAt (by simp)) (C.cylinder_time_mfderiv_ne_zero x.val)]
  change 0 < mvfderiv (I := 𝓡∂ (n+1)) f x.val (levelSetOutwardNormal g f x.val)
  rw [mvfderiv_levelSetOutwardNormal]
  apply Real.sqrt_pos.mpr
  exact lt_of_le_of_ne (normGradSqFun_nonneg g f x.val)
    (Ne.symm (mt normGradSqFun_eq_zero_iff.mp (C.cylinder_time_mfderiv_ne_zero x.val)))

/-- Time decreases strictly along the outward normal at the lower face. -/
theorem cylinder_time_outwardNormal_neg :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (g : SmoothRiemannianMetric (𝓡∂ (n+1)) ↥(univ ×ˢ Icc a b : Set (M × ℝ)))
      (x : BoundaryManifold (𝓡∂ (n+1)) ↥(univ ×ˢ Icc a b : Set (M × ℝ))),
      x.val.val.2 = a →
      mvfderiv (I := 𝓡∂ (n+1))
        (fun y : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) => y.val.2) x.val
        (outwardNormal g x) < 0 := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro g x hx
  let f := fun y : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) => y.val.2
  have hf : ContMDiff (𝓡∂ (n+1)) 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_snd.comp C.contMDiff_subtype_val
  have hm : IsLocalMax (-f) x.val := Filter.Eventually.of_forall fun y => by
    change -y.val.2 ≤ -x.val.val.2
    rw [hx]
    exact neg_le_neg y.property.2.1
  have hreg : mfderiv (𝓡∂ (n+1)) 𝓘(ℝ, ℝ) (-f) x.val ≠ 0 := by
    rw [mfderiv_neg]
    exact neg_ne_zero.mpr (C.cylinder_time_mfderiv_ne_zero x.val)
  have he := outwardNormal_eq_levelSetOutwardNormal_of_isLocalMax g hm
    (hf.neg.mdifferentiableAt (by simp)) hreg
  have hp : 0 < mvfderiv (I := 𝓡∂ (n+1)) (-f) x.val (outwardNormal g x) := by
    rw [he, mvfderiv_levelSetOutwardNormal]
    apply Real.sqrt_pos.mpr
    exact lt_of_le_of_ne (normGradSqFun_nonneg g (-f) x.val)
      (Ne.symm (mt normGradSqFun_eq_zero_iff.mp hreg))
  change 0 < mvfderiv (I := 𝓡∂ (n+1)) (-f) x.val (outwardNormal g x) at hp
  rw [mvfderiv_neg] at hp
  exact neg_pos.mp hp

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
