import DifferentialGeometry.Geometry.Submanifold.SecondFundamentalForm.Pointwise
import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Basic

/-!
# Intrinsic acceleration as the tangential part

This companion uses Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342
and Mathlib c55e6e786f49471c72fbddbec5415808896aec1e. The ambient manifold can be curved.
The second fundamental form here is normal-vector-valued, with sign fixed by
ambient acceleration minus the image of intrinsic acceleration.
-/

noncomputable section
open Function DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace AccelerationProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  {g : SmoothRiemannianMetric I M} {G : SmoothRiemannianMetric J N}
  {f : M → N} {p : M}

section Linear

variable (h : IsRiemannianIsometricImmersion g G f)
include h

theorem pair (u v : TangentSpace I p) :
    G.inner (f p) (mfderiv I J f p u) (mfderiv I J f p v) = g.inner p u v :=
  h.inner_map p u v

theorem injective (p : M) : Injective (mfderiv I J f p) := by
  intro u v e
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro w
  rw [← pair h, ← pair h v, e]

theorem normal_test (w : TangentSpace J (f p)) :
    w ∈ h.normalSpaceAt p ↔ ∀ u : TangentSpace I p,
      G.inner (f p) w (mfderiv I J f p u) = 0 :=
  h.mem_normalSpaceAt_iff p w

theorem projection_test (w : TangentSpace J (f p)) (u : TangentSpace I p) :
    w - mfderiv I J f p u ∈ h.normalSpaceAt p ↔
      ∀ v : TangentSpace I p, G.inner (f p) w (mfderiv I J f p v) = g.inner p u v := by
  rw [normal_test h]
  simp only [map_sub, sub_apply, pair h, sub_eq_zero]

theorem unique_part (w : TangentSpace J (f p)) (u v : TangentSpace I p)
    (hu : w - mfderiv I J f p u ∈ h.normalSpaceAt p)
    (hv : w - mfderiv I J f p v ∈ h.normalSpaceAt p) : u = v := by
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro z
  exact ((projection_test h w u).mp hu z).symm.trans ((projection_test h w v).mp hv z)

theorem normal_iff_zero (w : TangentSpace J (f p)) (u : TangentSpace I p)
    (hu : w - mfderiv I J f p u ∈ h.normalSpaceAt p) :
    w ∈ h.normalSpaceAt p ↔ u = 0 := by
  constructor
  · intro hw
    apply unique_part h w u 0 hu
    rwa [map_zero, sub_zero]
  · rintro rfl
    rwa [map_zero, sub_zero] at hu

theorem pythagoras (u : TangentSpace I p) (n : TangentSpace J (f p))
    (hn : n ∈ h.normalSpaceAt p) :
    G.inner (f p) (mfderiv I J f p u + n) (mfderiv I J f p u + n) =
      g.inner p u u + G.inner (f p) n n := by
  have e := (normal_test h n).mp hn u
  simp only [map_add, add_apply, pair h, e]
  rw [G.symm (f p) (mfderiv I J f p u) n, e, add_zero, zero_add]

end Linear

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [I.Boundaryless] [J.Boundaryless]
  (h : IsRiemannianIsometricImmersion g G f)
  {γ : ℝ → M} {t : ℝ}

include h

theorem normal_value (u v : TangentSpace I p) :
    secondFundamentalFormAmbientAt g G f p u v ∈ h.normalSpaceAt p :=
  h.secondFundamentalFormAmbientAt_mem_normalSpaceAt p u v

theorem bundled (u v : TangentSpace I p) :
    (h.secondFundamentalFormAt p u v : TangentSpace J (f p)) =
      secondFundamentalFormAmbientAt g G f p u v :=
  h.secondFundamentalFormAt_coe_eq_ambient p u v

omit [J.Boundaryless] in
theorem symmetric (u v : TangentSpace I p) :
    secondFundamentalFormAmbientAt g G f p u v =
      secondFundamentalFormAmbientAt g G f p v u :=
  secondFundamentalFormAmbientAt_symmetric g G
    (h.contMDiff.contMDiffAt.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)) u v

omit [J.Boundaryless] in
theorem diagonal (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    secondFundamentalFormAmbientAt g G f (γ t)
        ((mfderiv 𝓘(ℝ) I γ t : ℝ →L[ℝ] _) 1)
        ((mfderiv 𝓘(ℝ) I γ t : ℝ →L[ℝ] _) 1) =
      covariantAcceleration G (fun s => f (γ s)) t -
        mfderiv I J f (γ t) (covariantAcceleration g γ t) :=
  secondFundamentalFormAmbientAt_diagonal_along_curve_of_contMDiffAt (iota := f) g G γ t
    (h.contMDiff.contMDiffAt.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)) hγ

theorem residual_normal (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    covariantAcceleration G (fun s => f (γ s)) t -
      mfderiv I J f (γ t) (covariantAcceleration g γ t) ∈ h.normalSpaceAt (γ t) := by
  rw [← diagonal h hγ]
  exact normal_value h _ _

theorem acceleration_pair (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) (v : TangentSpace I (γ t)) :
    G.inner (f (γ t)) (covariantAcceleration G (fun s => f (γ s)) t) (mfderiv I J f (γ t) v) =
      g.inner (γ t) (covariantAcceleration g γ t) v :=
  (projection_test h _ _).mp (residual_normal h hγ) v

theorem acceleration_iff (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) (u : TangentSpace I (γ t)) :
    covariantAcceleration G (fun s => f (γ s)) t - mfderiv I J f (γ t) u ∈
      h.normalSpaceAt (γ t) ↔ u = covariantAcceleration g γ t := by
  constructor
  · intro hu
    exact unique_part h _ _ _ hu (residual_normal h hγ)
  · rintro rfl
    exact residual_normal h hγ

theorem geodesic_test (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    covariantAcceleration G (fun s => f (γ s)) t ∈ h.normalSpaceAt (γ t) ↔
      covariantAcceleration g γ t = 0 :=
  normal_iff_zero h _ _ (residual_normal h hγ)

theorem ambient_zero (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t)
    (hz : covariantAcceleration G (fun s => f (γ s)) t = 0) : covariantAcceleration g γ t = 0 := by
  apply (geodesic_test h hγ).mp
  rw [hz]
  exact Submodule.zero_mem _

theorem acceleration_squares (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    let a := covariantAcceleration G (fun s => f (γ s)) t
    let b := covariantAcceleration g γ t
    let n := a - mfderiv I J f (γ t) b
    G.inner (f (γ t)) a a = g.inner (γ t) b b + G.inner (f (γ t)) n n := by
  have e := pythagoras h (covariantAcceleration g γ t) _ (residual_normal h hγ)
  have ha : ∀ a b : TangentSpace J (f (γ t)), a + (b - a) = b := by
    intro a b
    abel
  rw [ha] at e
  exact e

end AccelerationProjection
