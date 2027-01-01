import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linter.Lint

/-!
# The differential of a unit normal

Use a local parametrization P and a normal N in the same parameters.
The sign is that of Hicks, Notes on Differential Geometry, §2.2.
We use Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open Filter Function
open scoped Topology RealInnerProductSpace

namespace NormalDerivative

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : E} {N P W : E → V}

theorem constant_pair (hN : DifferentiableAt ℝ N p) (hW : DifferentiableAt ℝ W p)
    {c : ℝ} (hc : ∀ᶠ q in 𝓝 p, ⟪N q, W q⟫ = c) (v : E) :
    ⟪N p, fderiv ℝ W p v⟫ + ⟪fderiv ℝ N p v, W p⟫ = 0 := by
  have hd := hN.hasFDerivAt.inner ℝ hW.hasFDerivAt
  have hz : HasFDerivAt (fun q => ⟪N q, W q⟫) (0 : E →L[ℝ] ℝ) p :=
    (hasFDerivAt_const c p).congr_of_eventuallyEq hc
  simpa using DFunLike.congr_fun (hd.unique hz) v

theorem tangent (hN : DifferentiableAt ℝ N p)
    (hu : ∀ᶠ q in 𝓝 p, ⟪N q, N q⟫ = 1) (v : E) :
    ⟪N p, fderiv ℝ N p v⟫ = 0 := by
  have h := constant_pair hN hN hu v
  rw [real_inner_comm (N p) (fderiv ℝ N p v), ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

theorem fixed_direction (hP : ContDiffAt ℝ 2 P p) (w : E) :
    HasFDerivAt (fun q => fderiv ℝ P q w) ((fderiv ℝ (fderiv ℝ P) p).flip w) p := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ P) p := hP.fderiv_right (by norm_num)
  simpa using (h.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) w p)

theorem normal_identity (hP : ContDiffAt ℝ 2 P p) (hN : DifferentiableAt ℝ N p)
    (ho : ∀ᶠ q in 𝓝 p, ∀ w, ⟪N q, fderiv ℝ P q w⟫ = 0) (v w : E) :
    ⟪fderiv ℝ N p v, fderiv ℝ P p w⟫ = -⟪N p, fderiv ℝ (fderiv ℝ P) p v w⟫ := by
  have h := fixed_direction hP w
  have e := constant_pair hN h.differentiableAt (ho.mono fun _ hq => hq w) v
  rw [h.fderiv, add_comm] at e
  exact eq_neg_of_add_eq_zero_left e

theorem symmetry (hP : ContDiffAt ℝ 2 P p) (hN : DifferentiableAt ℝ N p)
    (ho : ∀ᶠ q in 𝓝 p, ∀ w, ⟪N q, fderiv ℝ P q w⟫ = 0) (v w : E) :
    ⟪fderiv ℝ N p v, fderiv ℝ P p w⟫ = ⟪fderiv ℝ P p v, fderiv ℝ N p w⟫ := by
  rw [real_inner_comm (fderiv ℝ N p w) (fderiv ℝ P p v), normal_identity hP hN ho,
    normal_identity hP hN ho, hP.isSymmSndFDerivAt (by simp) v w]

variable {A B : E →L[ℝ] V} {L : E →ₗ[ℝ] E}

theorem factor (hi : Injective A) (hr : ∀ v, ∃ w, A w = B v) :
    ∃! L : E →ₗ[ℝ] E, ∀ v, A (L v) = B v := by
  choose l e using hr
  let L : E →ₗ[ℝ] E :=
    { toFun := l
      map_add' := fun u v => hi (by rw [e, map_add, map_add, e, e])
      map_smul' := fun a v => hi (by simp only [e, map_smul, RingHom.id_apply]) }
  refine ⟨L, e, ?_⟩
  intro K hK
  exact LinearMap.ext fun v => hi ((hK v).trans (e v).symm)

theorem exists_unique (hi : Injective (fderiv ℝ P p))
    (hr : ∀ z, ⟪N p, z⟫ = 0 → ∃ w, fderiv ℝ P p w = z)
    (hN : DifferentiableAt ℝ N p) (hu : ∀ᶠ q in 𝓝 p, ⟪N q, N q⟫ = 1) :
    ∃! L : E →ₗ[ℝ] E, ∀ v, fderiv ℝ P p (L v) = fderiv ℝ N p v :=
  factor hi fun v => hr _ (tangent hN hu v)

theorem self_adjoint (hP : ContDiffAt ℝ 2 P p) (hN : DifferentiableAt ℝ N p)
    (ho : ∀ᶠ q in 𝓝 p, ∀ w, ⟪N q, fderiv ℝ P q w⟫ = 0)
    (hL : ∀ v, fderiv ℝ P p (L v) = fderiv ℝ N p v) (v w : E) :
    ⟪fderiv ℝ P p (L v), fderiv ℝ P p w⟫ = ⟪fderiv ℝ P p v, fderiv ℝ P p (L w)⟫ := by
  rw [hL, hL, symmetry hP hN ho]

theorem third (hL : ∀ v, A (L v) = B v)
    (hs : ∀ v w, ⟪A (L v), A w⟫ = ⟪A v, A (L w)⟫) (v w : E) :
    ⟪A (L (L v)), A w⟫ = ⟪B v, B w⟫ := by
  rw [hs, hL, hL]

theorem invisible (hi : Injective A) (hL : ∀ v, A (L v) = B v) (v : E) :
    ⟪B v, B v⟫ = 0 ↔ L v = 0 := by
  rw [← hL, inner_self_eq_zero, ← A.map_zero, hi.eq_iff]

theorem reverse_normal (hL : ∀ v, fderiv ℝ P p (L v) = fderiv ℝ N p v) (v : E) :
    fderiv ℝ P p ((-L) v) = fderiv ℝ (-N) p v := by
  rw [LinearMap.neg_apply, map_neg, hL, fderiv_neg, neg_apply]

theorem sphere (r : ℝ) (hP : DifferentiableAt ℝ P p)
    (e : N = fun q => r⁻¹ • P q) (v : E) :
    fderiv ℝ P p (r⁻¹ • v) = fderiv ℝ N p v := by
  rw [e, fderiv_fun_const_smul hP, smul_apply, map_smul]

end NormalDerivative
