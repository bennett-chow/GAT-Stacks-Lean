import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback
import DifferentialGeometry.Geometry.Exponential.LocalDiffeomorphism

/-!
# Radial and transverse directions for the Riemannian exponential map

Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342,
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
The equality case of the radial estimate keeps track of a possible kernel.
-/

noncomputable section
open Bundle Set Manifold Function DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold Topology ContDiff

namespace NormalRadii

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] (g : SmoothRiemannianMetric I M) (p : M)

/-- Write the metric in the model space at the point of evaluation. -/
def form : E →L[ℝ] E →L[ℝ] ℝ := g.inner p

/-- Use the tangent model at p as the parameter vector space. -/
def point (v : E) : M := expMap g p (show TangentSpace I p from v)

/-- The differential, expressed in the library's tangent models at 0 and at the image. -/
def push (v : E) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) I (point g p) v

theorem at_zero (w : E) : point g p 0 = p ∧ push g p 0 w = w := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h : push g p 0 = ContinuousLinearMap.id ℝ E := mfderiv_expMap_at_zero g p
  exact ⟨expMap_zero g p, by rw [h]; rfl⟩

theorem centre_pair (v w : E) :
    form g (point g p 0) (push g p 0 v) (push g p 0 w) = form g p v w := by
  obtain ⟨h,hv⟩ := at_zero g p v
  rw [hv,(at_zero g p w).2,h]

theorem local_inverse :
    IsLocalDiffeomorphAt 𝓘(ℝ,E) I 1 (point g p) (0 : E) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact expMap_isLocalDiffeomorphAt_zero g p

theorem radial_pair (v w : E) {r : ℝ}
    (hr : (show TangentSpace I p from r • v) ∈ expDomain g p) :
    form g (point g p (r • v)) (push g p (r • v) v) (push g p (r • v) w) =
      form g p v w :=
  gauss_lemma_smul g p v w hr

theorem perpendicular (v w : E) {r : ℝ}
    (hr : (show TangentSpace I p from r • v) ∈ expDomain g p) :
    form g (point g p (r • v)) (push g p (r • v) v) (push g p (r • v) w) = 0 ↔
      form g p v w = 0 := by
  rw [radial_pair g p v w hr]

theorem kernel (v w : E) {r : ℝ}
    (hr : (show TangentSpace I p from r • v) ∈ expDomain g p)
    (hw : push g p (r • v) w = 0) : form g p v w = 0 := by
  rw [← radial_pair g p v w hr, hw, map_zero]

theorem radial_ne (v : E) {r : ℝ}
    (hr : (show TangentSpace I p from r • v) ∈ expDomain g p)
    (hv : v ≠ 0) : push g p (r • v) v ≠ 0 :=
  fun h => (ne_of_gt (g.pos p v hv)) (kernel g p v v hr h)

/-- Squared length after applying the differential. -/
def cost (u w : E) : ℝ := form g (point g p u) (push g p u w) (push g p u w)

theorem split (v y : E) (a : ℝ) {r : ℝ}
    (hr : (show TangentSpace I p from r • v) ∈ expDomain g p)
    (hv : form g p v v = 1) (hy : form g p v y = 0) :
    cost g p (r • v) (a • v + y) = a^2 + cost g p (r • v) y := by
  let q := point g p (r • v)
  let A := push g p (r • v)
  have h : form g q (A v) (A y) = 0 := (radial_pair g p v y hr).trans hy
  have hs : form g q (A y) (A v) = 0 := (g.symm q (A y) (A v)).trans h
  have e : form g q (A v) (A v) = 1 := (radial_pair g p v v hr).trans hv
  change form g q (A (a • v + y)) (A (a • v + y)) = a^2 + form g q (A y) (A y)
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, h, hs, e]
  ring

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space (TangentBundle I M)] in
theorem transverse (v w : E) (hv : form g p v v = 1) :
    form g p v (w - form g p v w • v) = 0 := by
  rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]

theorem remainder (v w : E) {r : ℝ}
    (hr : (show TangentSpace I p from r • v) ∈ expDomain g p)
    (hv : form g p v v = 1) :
    cost g p (r • v) w - (form g p v w)^2 =
      cost g p (r • v) (w - form g p v w • v) := by
  have h := split g p v _ (form g p v w) hr hv (transverse g p v w hv)
  rw [add_sub_cancel] at h
  linarith

theorem lower (v w : E) {r : ℝ}
    (hr : (show TangentSpace I p from r • v) ∈ expDomain g p)
    (hv : form g p v v = 1) :
    (form g p v w)^2 ≤ cost g p (r • v) w := by
  rw [← sub_nonneg, remainder g p v w hr hv]
  unfold cost
  by_cases h : push g p (r • v) (w - form g p v w • v) = 0
  · rw [h,map_zero (form g _ 0)]
  · exact (g.pos (point g p (r • v)) _ h).le

theorem sharp (v w : E) {r : ℝ}
    (hr : (show TangentSpace I p from r • v) ∈ expDomain g p)
    (hv : form g p v v = 1) :
    cost g p (r • v) w = (form g p v w)^2 ↔
      push g p (r • v) (w - form g p v w • v) = 0 := by
  rw [← sub_eq_zero, remainder g p v w hr hv]
  unfold cost
  constructor
  · intro he
    by_contra hn
    exact (ne_of_gt (g.pos (point g p (r • v)) _ hn)) he
  · intro hz
    rw [hz,map_zero (form g _ 0)]

theorem nonsingular (v w : E) {r : ℝ}
    (hr : (show TangentSpace I p from r • v) ∈ expDomain g p)
    (hv : form g p v v = 1) (hi : Injective (push g p (r • v))) :
    cost g p (r • v) w = (form g p v w)^2 ↔ w = form g p v w • v := by
  rw [sharp g p v w hr hv, ← map_zero (push g p (r • v)), hi.eq_iff, sub_eq_zero]

end Chart

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem diagonal (Γ : E →L[ℝ] E →L[ℝ] E) (hs : ∀ x y, Γ x y = Γ y x)
    (hz : ∀ x, Γ x x = 0) (u v : E) : Γ u v = 0 := by
  have h := hz (u+v)
  simp only [map_add, add_apply, hz, zero_add, add_zero] at h
  rw [hs v u, ← two_smul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem metric_derivative (Γ : E →L[ℝ] E →L[ℝ] E)
    (g₀ : E →L[ℝ] E →L[ℝ] ℝ) (G : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ x y, Γ x y = Γ y x) (hz : ∀ x, Γ x x = 0)
    (hc : ∀ x y z, G x y z = g₀ (Γ x y) z + g₀ y (Γ x z))
    (x y z : E) : G x y z = 0 := by
  rw [hc, diagonal Γ hs hz, diagonal Γ hs hz, map_zero,
    zero_apply, map_zero, add_zero]

end Coefficients

end NormalRadii
