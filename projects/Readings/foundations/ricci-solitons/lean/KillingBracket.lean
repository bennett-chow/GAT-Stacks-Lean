/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.RicciSoliton.TipRotations
import DifferentialGeometry.Geometry.Connection.Realization.Embedding
import DifferentialGeometry.Bundle.Section
import DifferentialGeometry.Geometry.Metric.Evaluation

/-! # The bracket at the tip

Test the Killing equation against smooth fields. Jacobi gives closure under the Lie
bracket. At a common zero the same identity computes the derivative of that bracket.
In a three-dimensional orthonormal basis it induces the reversed cross product.
For each prescribed skew map A, the conclusion Realized includes the differential
exp(t A) of a global isometry at every real time. Apply TipRotations.time_one
to obtain an isometry fixing the tip with differential exp(A).
-/

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry Module
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Geometry.Connection.Realization
open scoped Manifold ContDiff Topology
open RicciFlow.Geometry.BryantHomothety RicciFlow.Geometry.TipRotations

namespace RicciFlow.Geometry.KillingBracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M} {o : M}

local notation "VF" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "br" => mlieBracketSection I M

/-- The scalar function obtained by pairing two smooth fields. -/
def pairing (g : SmoothRiemannianMetric I M) (U V : VF) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => g.inner x (U x) (V x), Metric.contMDiff_metric_inner g U V⟩

omit [I.Boundaryless] in
private theorem bracket_value (g : SmoothRiemannianMetric I M) (X Y : VF) (x : M) :
    br X Y x = LeviCivita g Y x (X x) - LeviCivita g X x (Y x) :=
  ((CovariantDerivative.torsion_eq_zero_iff _).mp (LeviCivita_torsion_eq_zero g)
    (X.mdifferentiable x) (Y.mdifferentiable x)).symm

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
private theorem jacobi (X Y U : VF) (x : M) :
    br X (br Y U) x = br (br X Y) U x + br Y (br X U) x := by
  have h (A : VF) : CMDiffAt (minSmoothness ℝ 2) (T% (A : ∀ y : M, TangentSpace I y)) x := by
    apply (A.contMDiff x).of_le
    rw [minSmoothness_of_isRCLikeNormedField]
    simp
  have : IsManifold I (minSmoothness ℝ 3) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  exact VectorField.leibniz_identity_mlieBracket_apply (h X) (h Y) (h U)

-- BEGIN READER pairing_rule
theorem pairing_rule (g : SmoothRiemannianMetric I M) (X : VF) :
    variation g X = 0 ↔ ∀ U V : VF,
      embedDeriv I M X (pairing g U V) = pairing g (br X U) V + pairing g U (br X V) := by
  have identity (U V : VF) (x : M) :
      embedDeriv I M X (pairing g U V) x =
        (pairing g (br X U) V + pairing g U (br X V)) x + variation g X x (U x) (V x) := by
    change (mfderiv I 𝓘(ℝ) (fun y => g.inner y (U y) (V y)) x) (X x) =
      g.inner x (br X U x) (V x) + g.inner x (U x) (br X V x) +
        lieDerivMetric g X x (U x) (V x)
    rw [LeviCivita_isMetricCompatible g (U.mdifferentiable x) (V.mdifferentiable x)
      (Set.mem_univ x) (X x), bracket_value g, bracket_value g, cartan_formula_for_lie_deriv_metric]
    simp only [map_sub, sub_apply]
    abel
  constructor
  · intro van U V
    ext x
    rw [identity, van]
    exact (add_zero _)
  · intro h
    funext x
    ext u v
    obtain ⟨U, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x u
    obtain ⟨V, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
    have eq := identity U V x
    rw [h] at eq
    exact (add_left_cancel (eq.symm.trans (add_zero _).symm))
-- END READER pairing_rule

-- BEGIN READER killing_bracket
theorem killing_bracket {X Y : VF} (hx : variation g X = 0) (hy : variation g Y = 0) :
    variation g (br X Y) = 0 := by
  have ax := (pairing_rule g X).mp hx
  have ay := (pairing_rule g Y).mp hy
  apply (pairing_rule g _).mpr
  intro U V
  rw [embedDeriv_mlieBracket, ay, ax, map_add, map_add, ax, ax, ay, ay]
  have left : pairing g (br X (br Y U)) V =
      pairing g (br (br X Y) U) V + pairing g (br Y (br X U)) V := by
    ext x
    exact (congrArg (fun z => g.inner x z (V x)) (jacobi X Y U x)).trans
      (by rw [map_add, add_apply]; rfl)
  have right : pairing g U (br X (br Y V)) =
      pairing g U (br (br X Y) V) + pairing g U (br Y (br X V)) := by
    ext x
    exact (congrArg (g.inner x (U x)) (jacobi X Y V x)).trans (map_add _ _ _)
  rw [left, right]
  abel
-- END READER killing_bracket

/-- The ordinary bracket, with the two defining properties at the tip. -/
def bracket (U V : stationary g o) : stationary g o :=
  ⟨br U.val V.val, killing_bracket U.property.1 V.property.1, by
    rw [bracket_value g, U.property.2, V.property.2, map_zero, map_zero, sub_zero]⟩

private theorem evaluate (U : stationary g o) (Y : VF) :
    br U.val Y o = -jet g o U (Y o) := by
  rw [bracket_value g, U.property.2, map_zero, zero_sub]
  rfl

-- BEGIN READER jet_bracket
theorem jet_bracket (U V : stationary g o) (v : TangentSpace I o) :
    jet g o (bracket U V) v =
      jet g o V (jet g o U v) - jet g o U (jet g o V v) := by
  obtain ⟨Y, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) o v
  have eq := jacobi U.val V.val Y o
  rw [evaluate U, evaluate V Y, evaluate V, evaluate U Y,
    show br (br U.val V.val) Y o = _ from evaluate (bracket U V) Y,
    map_neg, map_neg, neg_neg, neg_neg] at eq
  rw [eq]
  abel
-- END READER jet_bracket

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
private theorem orthogonal_sum (b : Basis (Fin 3) ℝ (TangentSpace I o))
    (orth : ∀ i j, g.inner o (b i) (b j) = if i = j then 1 else 0)
    (x y : TangentSpace I o) :
    g.inner o x y = ∑ i, g.inner o x (b i) * g.inner o y (b i) := by
  have coeff (i : Fin 3) : b.repr y i = g.inner o y (b i) := by
    rw [g.symm o y (b i)]
    conv => rhs; rw [← b.sum_repr y, map_sum]
    simp [orth]
  conv => lhs; rw [← b.sum_repr y]
  simp [map_sum, map_smul, coeff, mul_comm]

private theorem component (b : Basis (Fin 3) ℝ (TangentSpace I o))
    (orth : ∀ i j, g.inner o (b i) (b j) = if i = j then 1 else 0)
    (U V : stationary g o) (i j k : Fin 3)
    (all : ∀ l, l = i ∨ l = j ∨ l = k) :
    g.inner o (jet g o (bracket U V) (b j)) (b k) =
      g.inner o (jet g o V (b k)) (b i) * g.inner o (jet g o U (b i)) (b j) -
      g.inner o (jet g o V (b i)) (b j) * g.inner o (jet g o U (b k)) (b i) := by
  have dot (A B : stationary g o) :
      g.inner o (jet g o B (jet g o A (b j))) (b k) =
        g.inner o (jet g o B (b k)) (b i) * g.inner o (jet g o A (b i)) (b j) := by
    have diag (K : stationary g o) (n : Fin 3) :
        g.inner o (jet g o K (b n)) (b n) = 0 := by linarith [jet_skew K (b n) (b n)]
    rw [eq_neg_of_add_eq_zero_left (jet_skew B _ _), orthogonal_sum b orth,
      Finset.sum_eq_single i]
    · rw [eq_neg_of_add_eq_zero_left (jet_skew A (b j) (b i)), mul_neg, neg_neg]
    · intro l _ h
      rcases all l with e | rfl | rfl
      · exact (h e).elim
      · rw [diag, mul_zero]
      · rw [diag, zero_mul]
    · simp
  rw [jet_bracket, map_sub, sub_apply, dot U V, dot V U,
    mul_comm (g.inner o (jet g o U (b k)) (b i))]

open Matrix

-- BEGIN READER axis_bracket
theorem axis_bracket (b : Basis (Fin 3) ℝ (TangentSpace I o))
    (orth : ∀ i j, g.inner o (b i) (b j) = if i = j then 1 else 0)
    (U V : stationary g o) :
    entries g b (jet g o (bracket U V)) =
      entries g b (jet g o V) ⨯₃ entries g b (jet g o U) := by
  rw [cross_apply]
  funext i
  fin_cases i
  · exact component b orth U V 0 1 2 (by decide)
  · exact component b orth U V 1 2 0 (by decide)
  · exact component b orth U V 2 0 1 (by decide)
-- END READER axis_bracket

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.BryantRotations

variable [ConnectedSpace M] [SigmaCompactSpace M] {f : C^∞⟮I, M; ℝ⟯}

variable {S U B G : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {T : ℕ → S →L[ℝ] S} {C D : ℝ} {P : ℕ → S →L[ℝ] U} {J : ℕ → U →ₗ[ℝ] S}
  {Q : ℕ → B →ₗ[ℝ] G} {Y : Submodule ℝ (pointwiseBilin (M := M) I)}
  {R : Y →ₗ[ℝ] (ℕ → B)}
  {F : RicciFlow.Geometry.CountingFields.traces T →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}

-- BEGIN READER rotations_from_two
theorem rotations_from_two (sol : gradientRicciSoliton g f 0)
    (crit : gradFun g f o = 0) (only : ∀ x, gradFun g f x = 0 → x = o)
    (b : Basis (Fin 3) ℝ (TangentSpace I o))
    (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D Q Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y)
    (complete : RiemannianMetricComplete g)
    (orth : ∀ i j, g.inner o (b i) (b j) = if i = j then 1 else 0)
    (A : Module.End ℝ (TangentSpace I o))
    (skew : ∀ x y, g.inner o (A x) y + g.inner o (A y) x = 0) : Realized g o A := by
  apply rotations_of_bracket sol crit only b v t inj into complete _ A skew
  exact fun U V => ⟨bracket U V, axis_bracket b orth U V⟩
-- END READER rotations_from_two

end RicciFlow.Geometry.KillingBracket
