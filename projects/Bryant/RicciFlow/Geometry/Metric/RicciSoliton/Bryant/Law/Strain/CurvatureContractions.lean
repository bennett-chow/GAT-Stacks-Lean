/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Differentiated

/-! # Contractions of the curvature endomorphism in an orthonormal frame -/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.TensorLieDeriv DifferentialGeometry.Integral.DivergenceTheorem
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The coordinate expansion in a basis orthonormal for the given Riemannian metric. -/
theorem tangent_eq_sum_orthonormal (g : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (v : TangentSpace I x) :
    v = ∑ i, g.inner x v (e i) • e i := by
  conv_lhs => rw [← e.sum_repr v]
  apply Finset.sum_congr rfl
  intro i _
  rw [basis_repr_eq_sum_inv_inner g x e _ (metricInverseInBasis_of_orthonormal g e he)]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

omit [I.Boundaryless] in
theorem metricRm04_swap_last (g : SmoothRiemannianMetric I M) (x : M)
    (a b c d : TangentSpace I x) :
    metricRm04StandardAt g x a b c d = -metricRm04StandardAt g x a b d c :=
  rm04OutputSkewAt_of_leviCivita_realizes g (metricRm04 g)
    (metricCurvatureSections g).rm04Realizes a b c d

omit [I.Boundaryless] in
theorem metricRm04_swap_pairs (g : SmoothRiemannianMetric I M) (x : M)
    (a b c d : TangentSpace I x) :
    metricRm04StandardAt g x a b c d = metricRm04StandardAt g x c d a b :=
  rm04PairSymmAt_of_leviCivita_realizes g (metricRm04 g)
    (metricCurvatureSections g).rm04Realizes a b c d

omit [I.Boundaryless] in
theorem metricRm04_swap_both (g : SmoothRiemannianMetric I M) (x : M)
    (a b c d : TangentSpace I x) :
    metricRm04StandardAt g x a b c d = metricRm04StandardAt g x b a d c := by
  have hi := rm04InputSkewAt_of_leviCivita_realizes g (metricRm04 g)
    (metricCurvatureSections g).rm04Realizes b a c d
  change metricRm04StandardAt g x a b c d = -metricRm04StandardAt g x b a c d at hi
  rw [hi, metricRm04_swap_last g x b a c d, neg_neg]

/-- The trace of the curvature endomorphism over its first and third slots. -/
theorem sum_riemannOp_eq_neg_ricEndo (g : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (v : TangentSpace I x) :
    (∑ i, riemannOp (LeviCivita g) x (e i) v (e i)) = -ricEndoRaisedFib g x v := by
  apply tangentFlatLinear_injective g x
  ext z
  change g.inner x (∑ i, riemannOp (LeviCivita g) x (e i) v (e i)) z =
    g.inner x (-ricEndoRaisedFib g x v) z
  rw [map_sum, sum_apply, (g.inner x).map_neg]
  change _ = -(g.inner x (ricEndoRaisedFib g x v) z)
  rw [inner_ricEndoRaisedFib, ← sum_orthonormal_curvature_eq_ricci g x e he,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [g.symm x _ z, ← CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp]
  exact metricRm04_swap_last g x (e i) v (e i) z

/-- The first slot of a covariant two-tensor as a linear functional with the second fixed. -/
def twoTensorFirst {x : M} (A : Tensor0SSpace 2 I x) (z : TangentSpace I x) :=
  A.toMultilinearMap.toLinearMap (vec2 (I := I) 0 z) (0 : Fin 2)

/-- The second slot of a covariant two-tensor as a linear functional with the first fixed. -/
def twoTensorSecond {x : M} (A : Tensor0SSpace 2 I x) (v : TangentSpace I x) :=
  A.toMultilinearMap.toLinearMap (vec2 (I := I) v 0) (1 : Fin 2)

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] in
theorem twoTensorFirst_apply {x : M} (A : Tensor0SSpace 2 I x) (v z : TangentSpace I x) :
    twoTensorFirst A z v = A (vec2 (I := I) v z) := by
  change A (Function.update (vec2 (I := I) 0 z) 0 v) = _
  congr 1
  funext i
  fin_cases i <;> rfl

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] in
theorem twoTensorSecond_apply {x : M} (A : Tensor0SSpace 2 I x) (v z : TangentSpace I x) :
    twoTensorSecond A v z = A (vec2 (I := I) v z) := by
  change A (Function.update (vec2 (I := I) v 0) 1 z) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Expanding the output of curvature in a metric-orthonormal basis. -/
theorem riemannOp_eq_sum_orthonormal (g : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (a b c : TangentSpace I x) :
    riemannOp (LeviCivita g) x a b c = ∑ j, metricRm04StandardAt g x a b c (e j) • e j := by
  conv_lhs => rw [tangent_eq_sum_orthonormal g x e he (riemannOp (LeviCivita g) x a b c)]
  apply Finset.sum_congr rfl
  intro i _
  rw [CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp, g.symm x (e i)]

/-- Pairing curvature with a derivative of the vector gives the same double contraction
as inserting the curvature endomorphism in the second slot of the derivative of its dual. -/
theorem curvature_last_cov_vector_eq_sum (g : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (U : Vec) (a b c d : TangentSpace I x) :
    metricRm04StandardAt g x a b c ((LeviCivita g) U x d) =
      ∑ j, metricRm04StandardAt g x a b c (e j) *
        metricNabla0S g (metricDualOneForm g U) x (vec2 (I := I) d (e j)) := by
  rw [CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp,
    riemannOp_eq_sum_orthonormal g x e he, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, metricNabla_metricDualOneForm]

end BryantBlueprint
