/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RadialReparametrization
public import Mathlib.Topology.UnitInterval

/-! # Straightening an actual radial embedding to the identity

The scalar convex interpolation (1-t) rho(s) + t s is jointly continuous,
strictly increasing on the nonnegative ray and fixes zero. Its actual radial
maps therefore form an original compact-open family from the radial embedding
to the identity. At every positive time it is onto, even if the initial
radial image was bounded; this follows from its linear lower bound, not a
surjectivity premise. In particular it preserves the originally onto locus.

This supplies the beta requirements in J. M. Kister, *Microbundles are Fibre
Bundles*, Annals of Mathematics (2) 80 (1964), p.195, using convex interpolation
on the original radial coordinates in place of the second infinite exhaustion.
It claims no compact support or finite-disk fixation during this interpolation.
-/

public section
noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Smoothability.RadialStraightening

variable {P : Type*} [TopologicalSpace P]

/-- Convex interpolation of the actual scalar family with the identity scalar. -/
@[expose] def scalarFamily (f : C(P, C(ℝ, ℝ))) : C(P × I, C(ℝ, ℝ)) :=
  (⟨fun z : (P × I) × ℝ =>
      (1 - (z.1.2 : ℝ)) * f z.1.1 z.2 + (z.1.2 : ℝ) * z.2, by
    have ht : Continuous (fun z : (P × I) × ℝ => (z.1.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hf : Continuous (fun z : (P × I) × ℝ => f z.1.1 z.2) :=
      (ContinuousMap.continuous_uncurry_of_continuous f).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact ((continuous_const.sub ht).mul hf).add (ht.mul continuous_snd)⟩ :
      C((P × I) × ℝ, ℝ)).curry

theorem scalarFamily_apply (f : C(P, C(ℝ, ℝ))) (p : P) (t : I) (s : ℝ) :
    scalarFamily f (p, t) s = (1 - (t : ℝ)) * f p s + (t : ℝ) * s := rfl

theorem scalarFamily_zero (f : C(P, C(ℝ, ℝ))) (hfzero : ∀ p, f p 0 = 0)
    (q : P × I) : scalarFamily f q 0 = 0 := by
  rw [scalarFamily_apply, hfzero, mul_zero, mul_zero, add_zero]

theorem scalarFamily_start (f : C(P, C(ℝ, ℝ))) (p : P) :
    scalarFamily f (p, 0) = f p := by
  ext s
  simp [scalarFamily_apply]

theorem scalarFamily_end (f : C(P, C(ℝ, ℝ))) (p : P) :
    scalarFamily f (p, 1) = ContinuousMap.id ℝ := by
  ext s
  simp [scalarFamily_apply]

/-- Strictness survives at both endpoint times as well as in the interior. -/
theorem scalarFamily_strictMonoOn (f : C(P, C(ℝ, ℝ)))
    (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0)) (q : P × I) :
    StrictMonoOn (scalarFamily f q) (Ici 0) := by
  intro s hs r hr hsr
  change (1 - (q.2 : ℝ)) * f q.1 s + (q.2 : ℝ) * s <
    (1 - (q.2 : ℝ)) * f q.1 r + (q.2 : ℝ) * r
  by_cases ht : (q.2 : ℝ) = 1
  · simpa only [ht, sub_self, zero_mul, one_mul, zero_add] using hsr
  · have hcoef : 0 < 1 - (q.2 : ℝ) := sub_pos.mpr (lt_of_le_of_ne q.2.property.2 ht)
    exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (hfmono q.1 hs hr hsr) hcoef)
      (mul_le_mul_of_nonneg_left hsr.le q.2.property.1)

/-- The original scalar interpolation has a linear lower bound at positive time. -/
theorem scalarFamily_lower_bound (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0))
    (p : P) (t : I) (s : ℝ) (hs : 0 ≤ s) :
    (t : ℝ) * s ≤ scalarFamily f (p, t) s := by
  rw [scalarFamily_apply]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr t.property.2)
    (RadialReparametrization.scalar_nonneg (f p) (hfzero p) (hfmono p) s hs))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual original radial straightening in compact-open topology. -/
@[expose] def family (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0)) :
    C(P × I, C(E, E)) :=
  RadialReparametrization.family (scalarFamily f)
    (scalarFamily_zero f hfzero) (scalarFamily_strictMonoOn f hfmono)

theorem family_apply (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0))
    (p : P) (t : I) (x : E) :
    family f hfzero hfmono (p, t) x =
      (((1 - (t : ℝ)) * f p ‖x‖ + (t : ℝ) * ‖x‖) / ‖x‖) • x := rfl

theorem family_start (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0)) (p : P) :
    family (E := E) f hfzero hfmono (p, 0) =
      RadialReparametrization.family f hfzero hfmono p := by
  ext x
  simp [family_apply, RadialReparametrization.family_apply]

theorem family_end (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0)) (p : P) :
    family (E := E) f hfzero hfmono (p, 1) = ContinuousMap.id E := by
  ext x
  by_cases hx : x = 0
  · simp [hx, family_apply]
  · simp [family_apply, div_self (norm_ne_zero_iff.mpr hx)]

theorem family_zero (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0))
    (q : P × I) : family (E := E) f hfzero hfmono q 0 = 0 :=
  RadialReparametrization.map_zero (scalarFamily f q)

theorem isOpenEmbedding_family (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0))
    (q : P × I) : IsOpenEmbedding (family (E := E) f hfzero hfmono q) :=
  RadialReparametrization.isOpenEmbedding_family (scalarFamily f)
    (scalarFamily_zero f hfzero) (scalarFamily_strictMonoOn f hfmono) q

/-- Every positive-time radial map is onto, proved by its actual closed-ball
images and linear scalar lower bound. This includes bounded initial images. -/
theorem surjective_family_of_pos (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0))
    (p : P) (t : I) (ht : 0 < (t : ℝ)) :
    Function.Surjective (family (E := E) f hfzero hfmono (p, t)) := by
  intro y
  let a : ℝ := ‖y‖ / (t : ℝ)
  have ha : 0 ≤ a := div_nonneg (norm_nonneg y) ht.le
  have hbound : ‖y‖ ≤ scalarFamily f (p, t) a := by
    have h := scalarFamily_lower_bound f hfzero hfmono p t a ha
    have hta : (t : ℝ) * a = ‖y‖ := mul_div_cancel₀ _ ht.ne'
    rwa [hta] at h
  have hy : y ∈ closedBall (0 : E) (scalarFamily f (p, t) a) := by
    simpa only [mem_closedBall, dist_zero_right] using hbound
  have himage := RadialReparametrization.image_closedBall (E := E)
    (scalarFamily f (p, t)) (scalarFamily_zero f hfzero (p, t))
    (scalarFamily_strictMonoOn f hfmono (p, t))
    (scalarFamily f (p, t)).continuous.continuousOn a ha
  rw [← himage] at hy
  obtain ⟨x, _, hx⟩ := hy
  exact ⟨x, hx⟩

/-- Every originally onto radial fibre stays onto for the entire straightening. -/
theorem surjective_family_of_surjective (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0))
    (p : P) (hp : Function.Surjective (RadialReparametrization.family (E := E)
      f hfzero hfmono p)) (t : I) :
    Function.Surjective (family (E := E) f hfzero hfmono (p, t)) := by
  by_cases ht : (t : ℝ) = 0
  · have htzero : t = 0 := Subtype.ext ht
    rw [htzero, family_start]
    exact hp
  · exact surjective_family_of_pos f hfzero hfmono p t (lt_of_le_of_ne t.property.1 (Ne.symm ht))

end Smoothability.RadialStraightening
