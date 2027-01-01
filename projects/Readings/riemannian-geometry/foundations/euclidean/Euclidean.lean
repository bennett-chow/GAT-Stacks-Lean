import DifferentialGeometry.Geometry.Connection.Trivial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differentiating an arrow in a fixed vector space

A companion to the lesson on the standard connection, following Hicks §2.1.
Uses Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342
and Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace FlatDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ordinary differentiation in a fixed target, with the base point shown explicitly. -/
def D (Y : E → F) (p v : E) : F := fderiv ℝ Y p v

variable {Y Z : E → F} {p v : E}

theorem trivial_connection (Y : E → F) (p : E) (u : TangentSpace 𝓘(ℝ, E) p) :
    CovariantDerivative.trivial 𝓘(ℝ, E) E F Y p u =
      D Y p (NormedSpace.fromTangentSpace (𝕜 := ℝ) p u) := by
  rw [CovariantDerivative.trivial_apply, mvfderiv_eq_fderiv]
  rfl

theorem add_vectors (Y : E → F) (p v w : E) :
    D Y p (v + w) = D Y p v + D Y p w :=
  map_add (fderiv ℝ Y p) _ _

theorem scale_vector (Y : E → F) (p v : E) (a : ℝ) :
    D Y p (a • v) = a • D Y p v :=
  map_smul (fderiv ℝ Y p) _ _

theorem add_fields (hy : DifferentiableAt ℝ Y p) (hz : DifferentiableAt ℝ Z p) (v : E) :
    D (Y + Z) p v = D Y p v + D Z p v := by
  unfold D
  rw [fderiv_add hy hz]
  rfl

theorem leibniz {f : E → ℝ} (hf : DifferentiableAt ℝ f p)
    (hy : DifferentiableAt ℝ Y p) (v : E) :
    D (f • Y) p v = D f p v • Y p + f p • D Y p v := by
  unfold D
  rw [fderiv_smul hf hy, add_comm]
  rfl

theorem bracket (X Y : E → E) (p : E) :
    D Y p (X p) - D X p (Y p) = VectorField.lieBracket ℝ X Y p := rfl

theorem metric {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {U W : E → G} (hu : DifferentiableAt ℝ U p) (hw : DifferentiableAt ℝ W p) (v : E) :
    D (fun q => ⟪U q, W q⟫) p v = ⟪D U p v, W p⟫ + ⟪U p, D W p v⟫ := by
  unfold D
  rw [fderiv_inner_apply ℝ hu hw, add_comm]

variable {γ η : ℝ → E} {t : ℝ}

theorem along (hy : DifferentiableAt ℝ Y p) (hγ : HasDerivAt γ v t) (hp : γ t = p) :
    HasDerivAt (Y ∘ γ) (D Y p v) t :=
  hy.hasFDerivAt.comp_hasDerivAt_of_eq t hγ hp.symm

theorem same_velocity (hy : DifferentiableAt ℝ Y p)
    (hγ : HasDerivAt γ v t) (hp : γ t = p) {s : ℝ}
    (hη : HasDerivAt η v s) (hq : η s = p) :
    deriv (Y ∘ γ) t = deriv (Y ∘ η) s :=
  (along hy hγ hp).deriv.trans (along hy hη hq).deriv.symm

theorem along_equal (hy : DifferentiableAt ℝ Y p) (hz : DifferentiableAt ℝ Z p)
    (hγ : HasDerivAt γ v t) (hp : γ t = p)
    (he : Y ∘ γ =ᶠ[𝓝 t] Z ∘ γ) : D Y p v = D Z p v :=
  ((along hy hγ hp).deriv.symm.trans he.deriv_eq).trans (along hz hγ hp).deriv

theorem moving_frame {A : ℝ → E →L[ℝ] F} {B : E →L[ℝ] F}
    (ha : HasDerivAt A B t) (hc : HasDerivAt γ v t) :
    HasDerivAt (fun s => A s (γ s)) (B (γ t) + A t v) t :=
  ha.clm_apply hc

theorem moving_parallel {A : ℝ → E →L[ℝ] F} {B : E →L[ℝ] F}
    (ha : HasDerivAt A B t) (hc : HasDerivAt γ v t) :
    HasDerivAt (fun s => A s (γ s)) 0 t ↔ A t v = -B (γ t) := by
  have h := moving_frame ha hc
  constructor
  · intro hz
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (h.unique hz))
  · intro he
    exact h.congr_deriv (by rw [he, add_neg_cancel])

variable {J : Set ℝ}

theorem parallel_constant (ho : IsOpen J) (hc : IsPreconnected J)
    (hy : ∀ s ∈ J, HasDerivAt γ 0 s) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    γ a = γ b :=
  ho.is_const_of_deriv_eq_zero hc
    (fun s hs => (hy s hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => (hy _ hs).deriv) ha hb

theorem constant_parallel (ho : IsOpen J) {u : E}
    (he : ∀ s ∈ J, γ s = u) (ht : t ∈ J) : HasDerivAt γ 0 t :=
  (hasDerivAt_const t u).congr_of_eventuallyEq (ho.eventually_mem ht |>.mono he)

theorem straight (p v : E) (a t : ℝ) :
    HasDerivAt (fun s => p + (s - a) • v) v t := by
  exact ((((hasDerivAt_id' t).sub_const a).smul_const v).const_add p).congr_deriv
    (one_smul ℝ v)

theorem affine_of_velocity (ho : IsOpen J) (hc : IsPreconnected J)
    (hv : ∀ s ∈ J, HasDerivAt γ v s) {a : ℝ} (ha : a ∈ J) (ht : t ∈ J) :
    γ t = γ a + (t - a) • v := by
  let f := fun s => γ a + (s - a) • v
  have h : ∀ s ∈ J, HasDerivAt (fun u => γ u - f u) 0 s := by
    intro s hs
    exact ((hv s hs).sub (straight (γ a) v a s)).congr_deriv (sub_self v)
  have he := parallel_constant ho hc h ht ha
  simpa [f, sub_eq_zero] using he

theorem geodesic_iff (ho : IsOpen J) (hc : IsPreconnected J)
    {a : ℝ} (ha : a ∈ J) :
    (∀ s ∈ J, HasDerivAt γ (η s) s ∧ HasDerivAt η 0 s) ↔
      ∀ s ∈ J, η s = η a ∧ γ s = γ a + (s - a) • η a := by
  constructor
  · intro h
    have he (s) (hs : s ∈ J) := parallel_constant ho hc (fun u hu => (h u hu).2) hs ha
    have hv (s) (hs : s ∈ J) := (h s hs).1.congr_deriv (he s hs)
    exact fun s hs => ⟨he s hs, affine_of_velocity ho hc hv ha hs⟩
  · intro h s hs
    refine ⟨?_, constant_parallel ho (fun u hu => (h u hu).1) hs⟩
    rw [(h s hs).1]
    apply (straight (γ a) (η a) a s).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hs] with u hu
    exact (h u hu).2

end FlatDerivative
