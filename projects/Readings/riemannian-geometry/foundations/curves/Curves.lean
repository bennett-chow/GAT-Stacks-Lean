import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import DifferentialGeometry.Geometry.Connection.ParallelTransport.AffineReparam
import DifferentialGeometry.Analysis.ODE.IntegralCurveNaturality

/-!
# Integral curves of a vector field

Foundations of Riemannian Geometry. Lean 4.35.0-rc3.
DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.

A representative is defined on the whole line. The local assertions impose
the differential equation only on the indicated time domain.
-/

noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Geometry.Riemannian.Variation

namespace IntegralCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : ∀ x : M, TangentSpace I x} {γ η : ℝ → M} {p : M}
  {t a b : ℝ} {s : Set ℝ}

theorem local_iff :
    IsMIntegralCurveAt γ X t ↔ ∃ r > 0, IsMIntegralCurveOn γ X (Metric.ball t r) :=
  isMIntegralCurveAt_iff'

theorem velocity (h : IsMIntegralCurveAt γ X t) :
    curveVelocity (I := I) γ t = X (γ t) := by
  unfold curveVelocity
  rw [h.hasMFDerivAt.mfderiv]
  change (1 : ℝ) • X (γ t) = X (γ t)
  exact one_smul ℝ _

theorem read_function (h : IsMIntegralCurveAt γ X t)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f (γ t)) :
    HasDerivAt (f ∘ γ) (mvfderiv (I := I) f (γ t) (X (γ t))) t := by
  have hγ := h.hasMFDerivAt.mdifferentiableAt
  have he := mfderiv_comp t hf hγ
  rw [mfderiv_eq_fderiv] at he
  have hs := (mdifferentiableAt_iff_differentiableAt.mp
    (hf.comp t hγ)).hasFDerivAt.hasDerivAt
  have hv := DFunLike.congr_fun he (1 : ℝ)
  change fderiv ℝ (f ∘ γ) t 1 =
    mvfderiv (I := I) f (γ t) (curveVelocity (I := I) γ t) at hv
  rw [velocity h] at hv
  rw [← hv]
  exact hs

theorem related {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {F : M → N} {Y : ∀ y : N, TangentSpace J y}
    (h : IsMIntegralCurveOn γ X s)
    (hF : ∀ t ∈ s, MDifferentiableAt I J F (γ t))
    (hXY : ∀ t ∈ s, mfderiv I J F (γ t) (X (γ t)) = Y (F (γ t))) :
    IsMIntegralCurveOn (F ∘ γ) Y s :=
  h.map hF hXY

theorem equilibrium (hx : X p = 0) :
    IsMIntegralCurve (fun _ => p) X :=
  isMIntegralCurve_const hx

theorem translate (h : IsMIntegralCurve γ X) (a : ℝ) :
    IsMIntegralCurve (fun t => γ (t + a)) X :=
  h.comp_add a

theorem rescale (h : IsMIntegralCurve γ X) (a : ℝ) :
    IsMIntegralCurve (fun t => γ (t * a)) (a • X) :=
  h.comp_mul a

section Uniqueness
variable [IsManifold I 1 M] [BoundarylessManifold I M]

theorem local_solution [CompleteSpace E] (hX : CMDiffAt 1 (T% X) p) (t : ℝ) :
    ∃ r > 0, ∃ γ : ℝ → M, γ t = p ∧ IsMIntegralCurveOn γ X (Metric.ball t r) := by
  obtain ⟨γ, he, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless t hX
  obtain ⟨r, hr, hi⟩ := local_iff.mp hγ
  exact ⟨r, hr, γ, he, hi⟩

theorem same_germ (hX : CMDiffAt 1 (T% X) (γ t))
    (hγ : IsMIntegralCurveAt γ X t) (hη : IsMIntegralCurveAt η X t)
    (h : γ t = η t) : γ =ᶠ[𝓝 t] η :=
  isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless hX hγ hη h

variable [T2Space M]

theorem same_interval (hX : CMDiff 1 (T% X)) (ht : t ∈ Ioo a b)
    (hγ : IsMIntegralCurveOn γ X (Ioo a b)) (hη : IsMIntegralCurveOn η X (Ioo a b))
    (h : γ t = η t) : EqOn γ η (Ioo a b) :=
  isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht hX hγ hη h

theorem initial_value [CompleteSpace E] (hX : CMDiff 1 (T% X)) (p : M) (t : ℝ) :
    ∃ r > 0, ∃ γ : ℝ → M, γ t = p ∧ IsMIntegralCurveOn γ X (Metric.ball t r) ∧
      ∀ η : ℝ → M, η t = p → IsMIntegralCurveOn η X (Metric.ball t r) →
        EqOn γ η (Metric.ball t r) := by
  obtain ⟨r, hr, γ, h0, hγ⟩ := local_solution (hX p) t
  refine ⟨r, hr, γ, h0, hγ, ?_⟩
  intro η he hη
  have ht := Metric.mem_ball_self (x := t) hr
  rw [Real.ball_eq_Ioo] at hγ hη ht ⊢
  exact same_interval hX ht hγ hη (h0.trans he.symm)

theorem stopped (hX : CMDiff 1 (T% X)) (ht : t ∈ Ioo a b)
    (hγ : IsMIntegralCurveOn γ X (Ioo a b)) (h : X (γ t) = 0) :
    EqOn γ (fun _ => γ t) (Ioo a b) :=
  same_interval hX ht hγ ((equilibrium h).isMIntegralCurveOn _) rfl

theorem shift_at_meeting (hX : CMDiff 1 (T% X)) (hγ : IsMIntegralCurve γ X)
    (hη : IsMIntegralCurve η X) (h : γ a = η b) (u : ℝ) :
    γ (u + a) = η (u + b) := by
  have he : (γ ∘ (· + a)) 0 = (η ∘ (· + b)) 0 := by simpa
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    hX (hγ.comp_add a) (hη.comp_add b) he) u

theorem returns (hX : CMDiff 1 (T% X)) (hγ : IsMIntegralCurve γ X) (h : γ a = γ b) :
    Periodic γ (a - b) :=
  hγ.periodic_of_eq hX h

theorem uniform_time (hX : CMDiff 1 (T% X))
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ p : M, ∃ γ : ℝ → M, γ 0 = p ∧ IsMIntegralCurveOn γ X (Ioo (-ε) ε)) (p : M) :
    ∃ γ : ℝ → M, γ 0 = p ∧ IsMIntegralCurve γ X :=
  exists_isMIntegralCurve_of_isMIntegralCurveOn hX hε h p

end Uniqueness

/-- The candidate through a at time zero. Only one component of its domain is used. -/
def solution (a t : ℝ) : ℝ := a / (1 - a * t)

theorem rational_solution (a : ℝ) :
    IsMIntegralCurveOn (I := 𝓘(ℝ)) (solution a) (fun x => x ^ 2) {t | 0 < 1 - a * t} := by
  apply isMIntegralCurveOn_iff_isIntegralCurveOn.mpr
  intro t ht
  have hn : 1 - a * t ≠ 0 := ne_of_gt ht
  have hd := ((hasDerivAt_id' t).const_mul a).const_sub (1 : ℝ)
  have h := (hd.inv hn).const_mul a
  change HasDerivWithinAt (solution a) (solution a t ^ 2) _ t
  unfold solution
  simp only [div_eq_mul_inv]
  convert h.hasDerivWithinAt using 1
  simp only [div_eq_mul_inv, mul_one, ← inv_pow]
  ring

theorem no_global_square :
    ¬ ∃ γ : ℝ → ℝ, γ 0 = 1 ∧ ∀ t, HasDerivAt γ (γ t ^ 2) t := by
  rintro ⟨γ, h0, hγ⟩
  have hd : Differentiable ℝ γ := fun t => (hγ t).differentiableAt
  have hm := monotone_of_deriv_nonneg hd (fun t => (hγ t).deriv.symm ▸ sq_nonneg (γ t))
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < γ t := lt_of_lt_of_le (by rw [h0]; norm_num) (hm ht)
  have hi : ContinuousOn γ⁻¹ (Icc 0 1) :=
    hd.continuous.continuousOn.inv₀ (fun t ht => (hp t ht.1).ne')
  have hD (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt γ⁻¹ (-1) t := by
    have h := (hγ t).inv (hp t ht.1.le).ne'
    rwa [neg_div, div_self (pow_ne_zero 2 (hp t ht.1.le).ne')] at h
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope γ⁻¹ (fun _ => -1) zero_lt_one hi hD
  have hzero : (γ 1)⁻¹ = 0 := by
    simp only [Pi.inv_apply, h0, inv_one, sub_zero, div_one] at hc
    linarith
  exact (inv_ne_zero (hp 1 zero_le_one).ne') hzero

theorem finite_escape :
    ¬ ∃ γ : ℝ → ℝ, γ 0 = 1 ∧ IsMIntegralCurve (I := 𝓘(ℝ)) γ (fun x => x ^ 2) := by
  rintro ⟨γ, h0, hγ⟩
  apply no_global_square
  refine ⟨γ, h0, ?_⟩
  have hu : IsIntegralCurveOn γ (fun _ x => x ^ 2) univ :=
    isMIntegralCurveOn_iff_isIntegralCurveOn.mp (hγ.isMIntegralCurveOn univ)
  exact fun t => (hu t (mem_univ _)).hasDerivAt univ_mem

end IntegralCurves
