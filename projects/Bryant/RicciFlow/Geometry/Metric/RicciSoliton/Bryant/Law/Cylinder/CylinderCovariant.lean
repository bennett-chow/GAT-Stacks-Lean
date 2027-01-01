/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorBlocks
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RoundHeat
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Connection.Cylinder
import DifferentialGeometry.Geometry.Connection.NormalSection
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Product

/-! # Covariant differentiation of translation-invariant cylinder components

A tensor component is obtained by inserting the axial unit vector in its
specified slots and horizontal vectors in the remaining slots. The
Levi-Civita connection of a Riemannian product preserves both factors.
This implements the product-connection calculation in the cylinder estimate
of Brendle, Lemma 4.1, used by Law, Proposition 3.4.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
local notation "I₃" => 𝓡 3
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ
local notation "LField" => Tensor0SField (I := I₃) (M := RoundLink) (n := ∞)
local notation "PField" => Tensor0SField (I := P) (M := RoundLink × ℝ) (n := ∞)
local notation "LVec" =>
  ContMDiffSection I₃ (EuclideanSpace ℝ (Fin 3)) ∞ (TangentSpace I₃ : RoundLink → Type _)
local notation "PVec" =>
  ContMDiffSection P (EuclideanSpace ℝ (Fin 3) × ℝ) ∞ (TangentSpace P : RoundLink × ℝ → Type _)

/-- `none` selects the unit axial vector and `some j` selects the horizontal
lift of the `j`th input vector. -/
def cylinderSlots {k n : ℕ} (x : Cyl) (p : Fin n → Option (Fin k))
    (v : Fin k → TangentSpace I₃ x.1) (j : Fin n) : TangentSpace P x :=
  match p j with
  | none => (0, 1)
  | some i => (v i, 0)

/-- Algebraic component identity at every point, constant under axial translations. -/
def IsCylinderComponent {k n : ℕ} (T : PField n) (A : LField k)
    (p : Fin n → Option (Fin k)) : Prop :=
  ∀ (x : Cyl) (v : Fin k → TangentSpace I₃ x.1), T x (cylinderSlots x p v) = A x.1 v

private def horizontalSection (Y : LVec) : PVec :=
  productVectorField Y (0 : ContMDiffSection 𝓘(ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ) : ℝ → Type _))

private def axisSection : PVec :=
  ⟨cylinderAxis, contMDiff_cylinderAxis⟩

private theorem horizontal_cov (g : SmoothRiemannianMetric I₃ RoundLink) (Y : LVec)
    (x : Cyl) (v : TangentSpace P x) :
    leviCivitaConnectionOfMetric (cylinderMetric g) (horizontalSection Y) x v =
      (leviCivitaConnectionOfMetric g Y x.1 v.1, (0 : ℝ)) := by
  unfold cylinderMetric horizontalSection
  rw [leviCivita_productVectorField_apply]
  congr 1
  change LeviCivita _ (0 : ∀ y : ℝ, TangentSpace 𝓘(ℝ) y) x.2 v.2 = 0
  rw [CovariantDerivative.zero]
  rfl

/-- Differentiating an algebraic component identity on the cylinder inserts
the horizontal projection of the differentiating vector in the link derivative. -/
theorem IsCylinderComponent.cov_derivative {k n : ℕ} {A : LField k} {T : PField n}
    {p : Fin n → Option (Fin k)} (h : IsCylinderComponent T A p)
    (g : SmoothRiemannianMetric I₃ RoundLink) (x : Cyl) (X : TangentSpace P x)
    (v : Fin k → TangentSpace I₃ x.1) :
    covStep (cylinderMetric g) n T x (Fin.cons X (cylinderSlots x p v)) =
      covStep g k A x.1 (Fin.cons X.1 v) := by
  classical
  choose W hW hDW using fun i => exists_section_with_value_and_covariantDerivative_zero
    (LeviCivita g) x.1 (v i)
  let V (i : Fin n) : PVec := match p i with
    | none => axisSection
    | some j => horizontalSection (W j)
  have hV (y : Cyl) : (fun i => V i y) = cylinderSlots y p (fun j => W j y.1) := by
    funext i
    cases hpi : p i <;> simp [V, hpi, cylinderSlots, horizontalSection, axisSection,
      cylinderAxis, productVectorField_apply] <;> rfl
  have hv : (fun i => V i x) = cylinderSlots x p v := by
    rw [hV]
    congr
    funext i
    exact hW i
  have hnormal (i : Fin n) : leviCivitaConnectionOfMetric (cylinderMetric g) (V i) x X = 0 := by
    unfold V
    cases hpi : p i with
    | none => exact leviCivita_cylinderAxis g x X
    | some j =>
      rw [horizontal_cov]
      change (LeviCivita g (W j) x.1 X.1, (0 : ℝ)) = 0
      rw [hDW j]
      rfl
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at (I := P) (F := EuclideanSpace ℝ (Fin 3) × ℝ)
    (V := (TangentSpace P : Cyl → Type _)) (n := (⊤ : ℕ∞)) x X
  obtain ⟨U, hU⟩ := ContMDiffSection.exists_eq_at (I := I₃) (F := EuclideanSpace ℝ (Fin 3))
    (V := (TangentSpace I₃ : RoundLink → Type _)) (n := (⊤ : ℕ∞)) x.1 X.1
  have hw : (fun j => W j x.1) = v := funext hW
  have hleft := covStep_eval_smooth_slots (cylinderMetric g) n T Z V x
  have hright := covStep_eval_smooth_slots g k A U W x.1
  rw [hZ, hv] at hleft
  rw [hU, hw] at hright
  rw [hleft, hright]
  have hp (y : Cyl) : T y (fun i => V i y) = A y.1 (fun j => W j y.1) := by rw [hV]; exact h ..
  rw [show (fun y => T y (fun i => V i y)) = (fun y : Cyl => A y.1 (fun j => W j y.1)) from
    funext hp]
  have hdiff := TensorMultilinear.contMDiff_tensor0SField_apply (I := I₃) (T := A) W
  rw [mvfderiv_comp_fst (I := I₃) (J := 𝓘(ℝ)) _ x X (hdiff.mdifferentiableAt (by simp))]
  congr 1
  trans 0
  · apply Finset.sum_eq_zero
    intro i _
    apply (T x).map_coord_zero i
    rw [Function.update_self]
    exact hnormal i
  · symm
    apply Finset.sum_eq_zero
    intro i _
    apply (A x.1).map_coord_zero i
    rw [Function.update_self]
    change LeviCivita g (W i) x.1 X.1 = 0
    rw [hDW i]
    rfl

private def prependHorizontal {n k : ℕ} (p : Fin n → Option (Fin k)) :
    Fin (n + 1) → Option (Fin (k + 1)) :=
  Fin.cons (some 0) (fun j => (p j).map Fin.succ)

private theorem slots_prependHorizontal {k n : ℕ} (x : Cyl) (p : Fin n → Option (Fin k))
    (v : Fin (k + 1) → TangentSpace I₃ x.1) :
    cylinderSlots x (prependHorizontal p) v =
      Fin.cons (show TangentSpace P x from (v 0, 0)) (cylinderSlots x p (fun j => v j.succ)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · change cylinderSlots x (prependHorizontal p) v j.succ =
      cylinderSlots x p (fun i => v i.succ) j
    cases hp : p j <;> simp [cylinderSlots, prependHorizontal, hp] <;> rfl

private theorem slots_prependAxial {k n : ℕ} (x : Cyl) (p : Fin n → Option (Fin k))
    (v : Fin k → TangentSpace I₃ x.1) :
    cylinderSlots x (Fin.cons none p) v = Fin.cons (cylinderAxis x) (cylinderSlots x p v) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

private theorem IsCylinderComponent.cov_horizontal {k n : ℕ} {A : LField k} {T : PField n}
    {p : Fin n → Option (Fin k)} (h : IsCylinderComponent T A p)
    (g : SmoothRiemannianMetric I₃ RoundLink) :
    IsCylinderComponent (covStep (cylinderMetric g) n T) (covStep g k A) (prependHorizontal p) := by
  intro x v
  rw [slots_prependHorizontal, h.cov_derivative]
  congr 1
  exact Fin.cons_self_tail v

private theorem IsCylinderComponent.cov_axial {k n : ℕ} {A : LField k} {T : PField n}
    {p : Fin n → Option (Fin k)} (h : IsCylinderComponent T A p)
    (g : SmoothRiemannianMetric I₃ RoundLink) :
    IsCylinderComponent (covStep (cylinderMetric g) n T) (0 : LField k) (Fin.cons none p) := by
  intro x v
  rw [slots_prependAxial, h.cov_derivative]
  exact (covStep g k A x.1).map_coord_zero (0 : Fin (k + 1)) rfl

/-- Ordinary rough contraction in an orthonormal frame at the point of evaluation. -/
theorem rough_tensor_trace_in_basis {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric J M) {x : M} (b : Module.Basis ι ℝ (TangentSpace J x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) {n : ℕ}
    (D : Tensor0SSpace (n + 2) J x) (v : Fin n → TangentSpace J x) :
    roughLap0STensor g D v = ∑ i, D (Fin.cons (b i) (Fin.cons (b i) v)) := by
  rw [roughLap0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hb)]
  simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- The ordinary rough Laplacian on the product acts componentwise on every
translation-invariant block, including the mixed and purely axial ones. -/
theorem IsCylinderComponent.rough_laplacian {k n : ℕ} {A : LField k} {T : PField n}
    {p : Fin n → Option (Fin k)} (h : IsCylinderComponent T A p)
    (g : SmoothRiemannianMetric I₃ RoundLink) (x : Cyl) (v : Fin k → TangentSpace I₃ x.1) :
    weightedRoughLaplacian0S (cylinderMetric g) 0 T x (cylinderSlots x p v) =
      weightedRoughLaplacian0S g 0 A x.1 v := by
  classical
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis g x.1
  let B := cylinderFrame b x.2
  let DT := covStep (cylinderMetric g) n T
  let DA := covStep g k A
  let DD := covStep (cylinderMetric g) (n + 1) DT x
  have hH (i) : DD (Fin.cons (B (.inl i)) (Fin.cons (B (.inl i)) (cylinderSlots x p v))) =
      covStep g (k + 1) DA x.1 (Fin.cons (b i) (Fin.cons (b i) v)) := by
    have hh := (h.cov_horizontal g).cov_derivative g x (B (.inl i)) (Fin.cons (b i) v)
    rw [slots_prependHorizontal] at hh
    simp only [B, cylinderFrame_inl, Fin.cons_zero, Fin.cons_succ] at hh
    rw [show B (.inl i) = (b i, 0) from cylinderFrame_inl ..]
    convert hh using 1
    rfl
  have hZ : DD (Fin.cons (B (.inr ())) (Fin.cons (B (.inr ())) (cylinderSlots x p v))) = 0 := by
    have hh := (h.cov_axial g).cov_derivative g x (B (.inr ())) v
    rw [slots_prependAxial] at hh
    have hz := hh.trans ((covStep g k (0 : LField k) x.1).map_coord_zero (0 : Fin (k + 1))
      (by change (B (.inr ())).1 = 0; rw [show B (.inr ()) = (0, 1) from cylinderFrame_inr ..]))
    simpa only [DD, DT, B, cylinderFrame_inr, cylinderAxis] using hz
  rw [zero_drift_roughLaplacian, zero_drift_roughLaplacian,
    rough_tensor_trace_in_basis _ B (orthonormal_cylinderFrame g b hb x.2),
    rough_tensor_trace_in_basis _ b hb, Fintype.sum_sum_type]
  change (∑ i, DD _) + (∑ j : Unit, DD _) = _
  simp only [Fintype.sum_unique, hH, hZ, add_zero]
  rfl

/-- Constant scaling of the link divides its rough Laplacian by the scale,
since two covariant derivatives are metric-independent under constant scaling. -/
theorem rough_laplacian_scaled_link {k : ℕ} (g : SmoothRiemannianMetric I₃ RoundLink)
    {a : ℝ} (ha : 0 < a) (A : LField k) (x : RoundLink) (v : Fin k → TangentSpace I₃ x) :
    weightedRoughLaplacian0S (scaleMetric a ha g) 0 A x v =
      a⁻¹ * weightedRoughLaplacian0S g 0 A x v := by
  rw [zero_drift_roughLaplacian, zero_drift_roughLaplacian]
  change roughLap0STensor (scaleMetric a ha g) (iterCov (scaleMetric a ha g) k A 2 x) v =
    a⁻¹ * roughLap0STensor g (iterCov g k A 2 x) v
  rw [DifferentialGeometry.Geometry.Tensor.iterCov_scaleMetric, roughLap0STensor_apply,
    roughLap0STensor_apply, metricTraceFirstTwo0SAt, metricTraceFirstTwo0SAt,
    metricTracePair0SAt_scaleMetric]

end BryantLaw
