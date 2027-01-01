/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Product

/-! # Four-slot reconstruction of curvature

The sign convention has a positive value on the slots X,Y,Y,X of the unit
sphere. The identities are intrinsic to a metric at a point. In dimension
three the Einstein error determines the full four-slot error. On a genuine
surface product the horizontal components compute even the mixed entries. -/

noncomputable section

namespace RicciFlow.FourSlotCurvature

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The covariant metric curvature evaluated in the order of the book's box,
on arbitrary tangent vectors, including coordinate vectors of a nonorthogonal chart. -/
theorem riemann_from_ricci
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (X Y Z W : TangentSpace I x) :
    metricRm04StandardAt g x X Y Z W =
      metricRicciAt g x (vec2 X W) * g.inner x Y Z -
        metricRicciAt g x (vec2 Y W) * g.inner x X Z -
        metricRicciAt g x (vec2 X Z) * g.inner x Y W +
        metricRicciAt g x (vec2 Y Z) * g.inner x X W -
        metricScalarAt g x / 2 *
          (g.inner x X W * g.inner x Y Z - g.inner x Y W * g.inner x X Z) := by
  rw [metricRm04StdAt_eq_ricci3 g x hdim X Y Z W]
  ring
-- End of riemann_from_ricci

/-- Subtract the local constant-curvature model from all four slots at once.
The scalar coefficient is allowed to vary from point to point. -/
theorem four_slot_round_error
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (X Y Z W : TangentSpace I x) :
    let R := metricScalarAt g x
    let E := fun u v => metricRicciAt g x (vec2 u v) - R / 3 * g.inner x u v
    metricRm04StandardAt g x X Y Z W -
      R / 6 * (g.inner x X W * g.inner x Y Z - g.inner x Y W * g.inner x X Z) =
      E X W * g.inner x Y Z - E Y W * g.inner x X Z -
        E X Z * g.inner x Y W + E Y Z * g.inner x X W := by
  dsimp only
  rw [riemann_from_ricci g x hdim X Y Z W]
  ring
-- End of four_slot_round_error

private theorem sum_round_error_sq
    (e : Fin 3 → Fin 3 → ℝ) (hs : ∀ i j, e i j = e j i)
    (htrace : e 0 0 + e 1 1 + e 2 2 = 0) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      (e i l * delta3 j k - e j l * delta3 i k -
        e i k * delta3 j l + e j k * delta3 i l) ^ 2) =
      4 * ∑ i, ∑ j, (e i j) ^ 2 := by
  have h22 : e 2 2 = -(e 0 0 + e 1 1) := by linarith
  norm_num [Fin.sum_univ_three, delta3, hs 1 0, hs 2 0, hs 2 1, h22]
  ring

/-- In any orthonormal frame the complete squared error, summed over every
ordered curvature component, is four times the squared trace-free Ricci norm. -/
theorem full_round_error_norm [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (he : OrthonormalBasisAt g x e) :
    let R := metricScalarAt g x
    let E := fun i j => metricRicciAt g x (vec2 (e i) (e j)) - R / 3 * delta3 i j
    let G := fun i j k l => delta3 i l * delta3 j k - delta3 j l * delta3 i k
    (∑ i, ∑ j, ∑ k, ∑ l,
      (metricRm04StandardAt g x (e i) (e j) (e k) (e l) - R / 6 * G i j k l) ^ 2) =
      4 * ∑ i, ∑ j, (E i j) ^ 2 := by
  dsimp only
  let f := fun i j => metricRicciAt g x (vec2 (e i) (e j)) -
    metricScalarAt g x / 3 * delta3 i j
  have hsym (i j : Fin 3) : f i j = f j i := by
    have hd : delta3 i j = delta3 j i := by simp [delta3, eq_comm]
    simp only [f, metricRicciAt_symm g x (e i) (e j), hd]
  have hR := metricScalarAt_eq_orthonormal_trace g x e he
  rw [Fin.sum_univ_three] at hR
  have htrace : f 0 0 + f 1 1 + f 2 2 = 0 := by
    simp only [f, metricRicciAt_apply_eq_ricciTensor]
    norm_num [delta3]
    linarith
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  have hcomponent (i j k l : Fin 3) := four_slot_round_error g x hdim (e i) (e j) (e k) (e l)
  dsimp only at hcomponent
  have hinner (i j : Fin 3) : g.inner x (e i) (e j) = delta3 i j := he i j
  simp only [hinner] at hcomponent
  simp_rw [hcomponent]
  exact sum_round_error_sq f hsym htrace
-- End of full_round_error_norm

section Surface

variable [I.Boundaryless]

set_option backward.isDefEq.respectTransparency false in
/-- On the actual metric product of a surface and a line, all four vectors
project to the surface. Their two pairings give the full signed curvature. -/
theorem product_four_slots
    (h : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2) (x : M × ℝ)
    (X Y Z W : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x) :
    metricRm04StandardAt (h.prod (euclideanMetric (E := ℝ))) x X Y Z W =
      metricScalarAt h x.1 / 2 *
        (h.inner x.1 X.1 W.1 * h.inner x.1 Y.1 Z.1 -
          h.inner x.1 X.1 Z.1 * h.inner x.1 Y.1 W.1) := by
  have hflat := riemannOp_eq_zero_of_finrank_le_one
    (LeviCivita (euclideanMetric (E := ℝ))) (by simp : Module.finrank ℝ ℝ ≤ 1)
    x.2 X.2 Y.2 Z.2
  calc
    _ = metricRm04StandardAt h x.1 X.1 Y.1 Z.1 W.1 := by
      rw [rm04_eq_inner_riem (h.prod (euclideanMetric (E := ℝ))) x X Y Z W,
        rm04_eq_inner_riem h x.1 X.1 Y.1 Z.1 W.1, riemannOp_productMetric,
        SmoothRiemannianMetric.prod_inner]
      simp [hflat]
    _ = _ := metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two h hdim x.1 X.1 Y.1 Z.1 W.1
-- End of product_four_slots

set_option backward.isDefEq.respectTransparency false in
/-- The mixed curvature in a rotated cylinder frame. The sphere normalization
is expressed by its scalar curvature two at this point. -/
theorem rotated_product_mixed_entry
    (h : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2) (x : M × ℝ)
    (a b : TangentSpace I x.1) (ha : h.inner x.1 a a = 1)
    (hb : h.inner x.1 b b = 1) (hab : h.inner x.1 a b = 0)
    (hscalar : metricScalarAt h x.1 = 2) (θ : ℝ) :
    let e₁ : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x := (Real.cos θ • a, Real.sin θ)
    let e₂ : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x := (Real.sin θ • a, -Real.cos θ)
    let e₃ : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x := (b, 0)
    metricRm04StandardAt (h.prod (euclideanMetric (E := ℝ))) x e₂ e₃ e₁ e₃ =
      -(Real.sin θ * Real.cos θ) := by
  dsimp only
  rw [product_four_slots h hdim]
  have hba : h.inner x.1 b a = 0 := (h.symm x.1 b a).trans hab
  simp [hscalar, map_smul, smul_apply, smul_eq_mul, ha, hb, hab, hba, mul_comm]
-- End of rotated_product_mixed_entry

end Surface

end RicciFlow.FourSlotCurvature
