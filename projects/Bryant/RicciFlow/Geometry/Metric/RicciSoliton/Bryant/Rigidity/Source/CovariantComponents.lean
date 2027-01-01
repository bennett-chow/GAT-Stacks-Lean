/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.CartesianConnectionJets
import DifferentialGeometry.Geometry.Metric.Tensor.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.EuclideanComponents

/-! # Intrinsic covariant derivatives in the spherical normal chart

The functions estimated here evaluate the intrinsic tensor and its iterated covariant
derivatives on the pushed-forward constant Cartesian vectors. The local pullback
realizations identify these functions with actual smooth tensor fields on Euclidean
coordinate neighborhoods. The component recurrence is then the covariant Leibniz rule.
-/

noncomputable section
open Set Filter Topology Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Tensor DifferentialGeometry.Geometry.Riemannian

namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The order-`k` covariant derivative itself, evaluated in fixed Cartesian slots. -/
def covComponent {r : ℕ} (A : Tensor0SField (I := I₄) (M := M) ∞ r) (k : ℕ)
    (v : Fin (r + k) → Cart) (x : Cart) : ℝ :=
  iterCov g r A k (C.chart x) (fun j => mfderiv I₄ I₄ C.chart x (v j))

/-- Smooth Euclidean local tensors representing the zeroth-order geometric field. -/
def HasTensorGerms {r : ℕ} (A : Tensor0SField (I := I₄) (M := M) ∞ r) : Prop :=
  ∀ x ∈ C.chart.source, ∃ (h : SmoothRiemannianMetric I₄ Cart)
    (B : Tensor0SField (I := I₄) (M := Cart) ∞ r) (U : TopologicalSpace.Opens Cart),
      x ∈ U ∧ (U : Set Cart) ⊆ C.chart.source ∧
      (∀ y ∈ U, ∀ v w : Cart, h.inner y v w = C.gram y v w) ∧
      ∀ y ∈ U, ∀ v : Fin r → Cart, B y v = C.covComponent A 0 v y

/-- Naturality of every derivative follows from the zeroth-order realization. -/
theorem covComponent_eq_of_germ {r : ℕ} {A : Tensor0SField (I := I₄) (M := M) ∞ r}
    {h : SmoothRiemannianMetric I₄ Cart} {B : Tensor0SField (I := I₄) (M := Cart) ∞ r}
    {U : TopologicalSpace.Opens Cart} (hU : (U : Set Cart) ⊆ C.chart.source)
    (hm : ∀ y ∈ U, ∀ v w : Cart, h.inner y v w = C.gram y v w)
    (ht : ∀ y ∈ U, ∀ v : Fin r → Cart, B y v = C.covComponent A 0 v y)
    (k : ℕ) {x : Cart} (hx : x ∈ U) (v : Fin (r + k) → Cart) :
    iterCov h r B k x v = C.covComponent A k v x := by
  let V : TopologicalSpace.Opens M := ⟨C.chart '' (U : Set Cart), image_opens_isOpen C.chart hU⟩
  let D : U ≃ₘ⟮I₄, I₄⟯ V := C.chart.toOpensDiffeo hU
  have hd (y : U) (a : Cart) : mfderiv I₄ I₄ D y a = mfderiv I₄ I₄ C.chart y.val a :=
    DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo C.chart hU y a
  have hm' (y : U) (a b : TangentSpace I₄ y) :
      h.inner y.val a b = g.inner (D y : M) (mfderiv I₄ I₄ D y a) (mfderiv I₄ I₄ D y b) := by
    exact (hm y y.property a b).trans (congrArg₂
      (fun a b : TangentSpace I₄ (C.chart y.val) => g.inner (C.chart y.val) a b)
      (hd y a).symm (hd y b).symm)
  have ht' (y : U) (a : Fin r → TangentSpace I₄ y) :
      B y.val a = A (D y : M) (fun i => mfderiv I₄ I₄ D y (a i)) := by
    apply (ht y y.property a).trans
    apply congrArg (A (C.chart y.val))
    exact funext fun i => (hd y (a i)).symm
  have he := iter_cov_of_metric_isometry_on_opens h g U V D hm' B A ht' k ⟨x, hx⟩ v
  change _ = iterCov g r A k (C.chart x) _ at he
  apply he.trans
  exact congrArg (iterCov g r A k (C.chart x)) (funext fun i => hd ⟨x, hx⟩ (v i))

private theorem contDiffAt_tensor_eval {r : ℕ} (A : Tensor0SField (I := I₄) (M := Cart) ∞ r)
    (v : Fin r → Cart) (x : Cart) : ContDiffAt ℝ ∞ (fun y : Cart => A y (fun j => v j)) x :=
  (tensor0SField_eval_smooth_slots_contMDiffAt A (fun j => constantModelVectorFieldSection (v j))
    x).contDiffAt

theorem covComponent_smooth {r : ℕ} {A : Tensor0SField (I := I₄) (M := M) ∞ r}
    (hA : C.HasTensorGerms A) (k : ℕ) (v : Fin (r + k) → Cart) {x : Cart}
    (hx : x ∈ C.chart.source) : ContDiffAt ℝ ∞ (C.covComponent A k v) x := by
  obtain ⟨h, B, U, hxU, hU, hm, ht⟩ := hA x hx
  apply (contDiffAt_tensor_eval (iterCov h r B k) v x).congr_of_eventuallyEq
  filter_upwards [U.isOpen.mem_nhds hxU] with y hy
  exact (C.covComponent_eq_of_germ hU hm ht k hy v).symm

/-- Solving the covariant product rule for the ordinary coordinate derivative introduces
one connection correction for each existing tensor slot. -/
theorem fderiv_covComponent {r : ℕ} {A : Tensor0SField (I := I₄) (M := M) ∞ r}
    (hA : C.HasTensorGerms A) (k : ℕ) (v : Fin (r + k) → Cart) (w : Cart)
    {x : Cart} (hx : x ∈ C.chart.source) :
    fderiv ℝ (C.covComponent A k v) x w = C.covComponent A (k + 1) (Fin.cons w v) x +
      ∑ j, C.covComponent A k (Function.update v j (coordinateConnection C.gram w (v j) x)) x := by
  obtain ⟨h, B, U, hxU, hU, hm, ht⟩ := hA x hx
  have hh : (fun z => tangentBilinearFormToModel z (h.inner z)) =ᶠ[𝓝 x] C.gram :=
    by
      filter_upwards [U.isOpen.mem_nhds hxU] with z hz
      ext a b
      exact hm z hz a b
  have he := covStep_eval_smooth_slots h (r + k) (iterCov h r B k)
    (constantModelVectorFieldSection w) (fun j => constantModelVectorFieldSection (v j)) x
  have he' : iterCov h r B (k + 1) x (Fin.cons w v) =
      fderiv ℝ (fun z : Cart => iterCov h r B k z (fun i => v i)) x w -
      ∑ j, iterCov h r B k x (Function.update v j ((LeviCivita h) (fun _ : Cart => v j) x w)) := by
    change _ = mvfderiv I₄ (fun z : Cart => iterCov h r B k z (fun i => v i)) x w - _ at he
    have hv (u : Cart → ℝ) : mvfderiv I₄ u x = fderiv ℝ u x := by
      unfold mvfderiv
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hv] at he
    exact he
  have hd : (fun z : Cart => iterCov h r B k z (fun i => v i)) =ᶠ[𝓝 x] C.covComponent A k v :=
    by
      filter_upwards [U.isOpen.mem_nhds hxU] with y hy
      exact C.covComponent_eq_of_germ hU hm ht k hy v
  rw [hd.fderiv_eq] at he'
  have hnext := C.covComponent_eq_of_germ hU hm ht (k + 1) hxU (Fin.cons w v)
  have he'' := hnext.symm.trans he'
  apply (eq_add_of_sub_eq he''.symm).trans
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [C.leviCivita_const_eq_coordinateConnection hx h hh]
  exact C.covComponent_eq_of_germ hU hm ht k hxU _

end BryantBlueprint.NormalEndChart
