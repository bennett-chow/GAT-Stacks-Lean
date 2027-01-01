/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.KisterEmbeddingSeedAll
public import Continuation.KirbySiebenmannKisterExhaustion.Exhaustion
public import Continuation.KirbySiebenmannKisterDeformation.Radial
public import Smoothability.Topology.EmbeddingComparisonRadius
public import Mathlib.Topology.Order.ProjIcc

/-! # Deforming original embedding families to surjective embeddings

The first exhaustion has exactly the range of the original embedding at its
endpoint. Its genuine incidence-space inverse therefore gives the onto
comparison T = alpha_1^{-1} g. The deformation is alpha_(1-2t) T on the first
half and beta_(2t-1) T on the second half. Both branches agree at the actual
radial seed. Clamped affine coordinates define both continuous branches on the
whole interval, and their equality at the midpoint proves joint continuity.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), Theorem 1 on p.190 and its final formula on p.195.
Primary scan: work/ks-references/Kister1964Microbundles.pdf.
The radial beta branch uses the proved convex straightening. It preserves
the originally onto locus; it need not fix that locus pointwise or preserve
non-surjectivity at positive times. No microbundle reduction or intrinsic
Kirby--Siebenmann conclusion is asserted by this embedding-space theorem.
-/

public section
noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Smoothability.OpenEmbeddingFamily

variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]

/-- The genuine inverse-coordinate comparison is onto precisely when the
two original ranges are equal. No inverse continuity or onto premise is used
in this algebraic statement. -/
theorem surjective_comparison_iff_range_eq (g h : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p))
    (hrange : ∀ p, range (h p) ⊆ range (g p)) (p : P) :
    Function.Surjective (comparison g h hg hrange p) ↔ range (h p) = range (g p) := by
  constructor
  · intro honto
    apply Subset.antisymm (hrange p)
    rintro y ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := honto x
    exact ⟨z, (apply_comparison g h hg hrange p z).symm.trans (congrArg (g p) hz)⟩
  · intro heq y
    have hy : g p y ∈ range (h p) := by
      rw [heq]
      exact ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, (hg p).injective ((apply_comparison g h hg hrange p x).trans hx)⟩

end Smoothability.OpenEmbeddingFamily

namespace Smoothability.KisterDeformation

/-- The reversed first-half coordinate, clamped to the original unit interval. -/
@[expose] def firstTime : C(I, I) :=
  ⟨fun t => projIcc 0 1 zero_le_one (1 - 2 * (t : ℝ)),
    continuous_projIcc.comp
      (continuous_const.sub (continuous_const.mul continuous_subtype_val))⟩

/-- The second-half coordinate, clamped to the original unit interval. -/
@[expose] def secondTime : C(I, I) :=
  ⟨fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1),
    continuous_projIcc.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)⟩

theorem firstTime_zero : firstTime 0 = 1 := by
  apply Subtype.ext
  norm_num [firstTime]

theorem secondTime_one : secondTime 1 = 1 := by
  apply Subtype.ext
  norm_num [secondTime]

theorem firstTime_midpoint (t : I) (ht : (t : ℝ) = 1 / 2) : firstTime t = 0 := by
  apply Subtype.ext
  norm_num [firstTime, ht]

theorem secondTime_midpoint (t : I) (ht : (t : ℝ) = 1 / 2) : secondTime t = 0 := by
  apply Subtype.ext
  norm_num [secondTime, ht]

/-- On its actual first half the clamped coordinate is exactly 1-2t. -/
theorem firstTime_coe_of_le (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
    (firstTime t : ℝ) = 1 - 2 * (t : ℝ) := by
  have hlo : 0 ≤ 1 - 2 * (t : ℝ) := by linarith
  have hhi : 1 - 2 * (t : ℝ) ≤ 1 := by linarith [t.property.1]
  change max 0 (min 1 _) = _
  rw [min_eq_right hhi, max_eq_right hlo]

/-- On its actual second half the clamped coordinate is exactly 2t-1. -/
theorem secondTime_coe_of_le (t : I) (ht : 1 / 2 ≤ (t : ℝ)) :
    (secondTime t : ℝ) = 2 * (t : ℝ) - 1 := by
  have hlo : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
  have hhi : 2 * (t : ℝ) - 1 ≤ 1 := by linarith [t.property.2]
  change max 0 (min 1 _) = _
  rw [min_eq_right hhi, max_eq_right hlo]

variable {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]

/-- Reverse the first family and join it to the second at their common
original initial endpoint. Joint continuity holds for arbitrary parameter
and target topologies. -/
@[expose] def reverseFirstJoin (α β : C(P × I, Y))
    (hmatch : ∀ p, α (p, 0) = β (p, 0)) : C(P × I, Y) := by
  classical
  refine ⟨fun q => if (q.2 : ℝ) ≤ 1 / 2 then α (q.1, firstTime q.2)
    else β (q.1, secondTime q.2), ?_⟩
  apply (α.continuous.comp
    (continuous_fst.prodMk (firstTime.continuous.comp continuous_snd))).if_le
    (β.continuous.comp
      (continuous_fst.prodMk (secondTime.continuous.comp continuous_snd)))
    (continuous_subtype_val.comp continuous_snd) continuous_const
  intro q hq
  change α (q.1, firstTime q.2) = β (q.1, secondTime q.2)
  rw [firstTime_midpoint q.2 hq, secondTime_midpoint q.2 hq]
  exact hmatch q.1

theorem reverseFirstJoin_of_le (α β : C(P × I, Y))
    (hmatch : ∀ p, α (p, 0) = β (p, 0)) (p : P) (t : I)
    (ht : (t : ℝ) ≤ 1 / 2) :
    reverseFirstJoin α β hmatch (p, t) = α (p, firstTime t) := by
  classical
  change (if (t : ℝ) ≤ 1 / 2 then α (p, firstTime t) else β (p, secondTime t)) = _
  exact ite_eq_left ht

theorem reverseFirstJoin_of_gt (α β : C(P × I, Y))
    (hmatch : ∀ p, α (p, 0) = β (p, 0)) (p : P) (t : I)
    (ht : 1 / 2 < (t : ℝ)) :
    reverseFirstJoin α β hmatch (p, t) = β (p, secondTime t) := by
  classical
  change (if (t : ℝ) ≤ 1 / 2 then α (p, firstTime t) else β (p, secondTime t)) = _
  exact ite_eq_right (not_le_of_gt ht)

theorem reverseFirstJoin_start (α β : C(P × I, Y))
    (hmatch : ∀ p, α (p, 0) = β (p, 0)) (p : P) :
    reverseFirstJoin α β hmatch (p, 0) = α (p, 1) := by
  rw [reverseFirstJoin_of_le α β hmatch p 0 (by norm_num), firstTime_zero]

theorem reverseFirstJoin_end (α β : C(P × I, Y))
    (hmatch : ∀ p, α (p, 0) = β (p, 0)) (p : P) :
    reverseFirstJoin α β hmatch (p, 1) = β (p, 1) := by
  rw [reverseFirstJoin_of_gt α β hmatch p 1 (by norm_num), secondTime_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every original continuous family of origin-fixing open embeddings of a
finite-dimensional real normed model deforms continuously to onto embeddings.
Every fibre stays an origin-fixing open embedding; an originally onto fibre
stays onto at every time. No restrictions on the original parameter space,
positive-dimension assumption, compact support, or final-family grant occur. -/
theorem exists_surjectiveDeformation (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) :
    ∃ F : C(P × I, C(E, E)),
      (∀ p, F (p, 0) = g p) ∧
      (∀ p t, IsOpenEmbedding (F (p, t)) ∧ F (p, t) 0 = 0) ∧
      (∀ p, Function.Surjective (F (p, 1))) ∧
      (∀ p, Function.Surjective (g p) → ∀ t, Function.Surjective (F (p, t))) := by
  let h : C(P, C(E, E)) := KisterEmbeddingSeedAll.seed g hg hgzero
  have hh (p : P) : IsOpenEmbedding (h p) :=
    KisterEmbeddingSeedAll.isOpenEmbedding_seed g hg hgzero p
  have hhzero (p : P) : h p 0 = 0 := KisterEmbeddingSeedAll.seed_zero g hg hgzero p
  have hhrange (p : P) : range (h p) ⊆ range (g p) :=
    KisterEmbeddingSeedAll.range_seed_subset g hg hgzero p
  obtain ⟨_f, α, _hfzero, _hcut, _htail, hα, hαstart, hαrange, _hαonto, hαsurj⟩ :=
    KisterEngulfing.exists_firstExhaustion g h hg hh hgzero hhzero hhrange
      (fun n p => KisterEmbeddingSeedAll.seed_image_closedBall_subset g hg hgzero p n)
  let r : C(P, C(ℝ, ℝ)) := KisterEmbeddingSeedAll.scalarFamily g
  have hrzero (p : P) : r p 0 = 0 :=
    KisterEmbeddingSeedAll.scalarFamily_zero g hgzero p
  have hrmono (p : P) : StrictMonoOn (r p) (Ici 0) :=
    KisterEmbeddingSeedAll.scalarFamily_strictMonoOn g hg hgzero p
  let β : C(P × I, C(E, E)) := RadialStraightening.family r hrzero hrmono
  have hβstart (p : P) : β (p, 0) = h p :=
    RadialStraightening.family_start r hrzero hrmono p
  have hβend (p : P) : β (p, 1) = ContinuousMap.id E :=
    RadialStraightening.family_end r hrzero hrmono p
  have hmatch (p : P) : α (p, 0) = β (p, 0) := (hαstart p).trans (hβstart p).symm
  let aOne : C(P, C(E, E)) := α.comp
    (⟨fun p => (p, (1 : I)), continuous_id.prodMk continuous_const⟩ : C(P, P × I))
  have haOne (p : P) : IsOpenEmbedding (aOne p) := (hα p 1).1
  have haOnezero (p : P) : aOne p 0 = 0 := (hα p 1).2.1
  have hcomparisonRange (p : P) : range (g p) ⊆ range (aOne p) :=
    (hαrange p).symm.subset
  let T : C(P, C(E, E)) :=
    OpenEmbeddingFamily.comparisonFamily aOne g haOne hcomparisonRange haOnezero
  have hTopen (p : P) : IsOpenEmbedding (T p) :=
    OpenEmbeddingFamily.isOpenEmbedding_comparison aOne g haOne hcomparisonRange hg p
  have hTzero (p : P) : T p 0 = 0 :=
    OpenEmbeddingFamily.comparison_zero aOne g haOne hcomparisonRange haOnezero hgzero p
  have hTonto (p : P) : Function.Surjective (T p) :=
    (OpenEmbeddingFamily.surjective_comparison_iff_range_eq
      aOne g haOne hcomparisonRange p).mpr (hαrange p).symm
  have hTapply (p : P) (x : E) : α (p, 1) (T p x) = g p x :=
    OpenEmbeddingFamily.apply_comparison aOne g haOne hcomparisonRange p x
  let H : C(P × I, C(E, E)) := reverseFirstJoin α β hmatch
  let F : C(P × I, C(E, E)) :=
    ⟨fun q => (H q).comp (T q.1), H.continuous.compCM (T.continuous.comp continuous_fst)⟩
  have hFapply (p : P) (t : I) (x : E) : F (p, t) x = H (p, t) (T p x) := rfl
  have hHleft (p : P) (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
      H (p, t) = α (p, firstTime t) := reverseFirstJoin_of_le α β hmatch p t ht
  have hHright (p : P) (t : I) (ht : 1 / 2 < (t : ℝ)) :
      H (p, t) = β (p, secondTime t) := reverseFirstJoin_of_gt α β hmatch p t ht
  have hHopen (p : P) (t : I) : IsOpenEmbedding (H (p, t)) := by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [hHleft p t ht]
      exact (hα p (firstTime t)).1
    · rw [hHright p t (lt_of_not_ge ht)]
      exact RadialStraightening.isOpenEmbedding_family r hrzero hrmono (p, secondTime t)
  have hHzero (p : P) (t : I) : H (p, t) 0 = 0 := by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [hHleft p t ht]
      exact (hα p (firstTime t)).2.1
    · rw [hHright p t (lt_of_not_ge ht)]
      exact RadialStraightening.family_zero r hrzero hrmono (p, secondTime t)
  have hHend (p : P) : H (p, 1) = ContinuousMap.id E :=
    (reverseFirstJoin_end α β hmatch p).trans (hβend p)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro p
    apply ContinuousMap.ext
    intro x
    rw [hFapply, show H (p, 0) = α (p, 1) from reverseFirstJoin_start α β hmatch p]
    exact hTapply p x
  · intro p t
    refine ⟨(hHopen p t).comp (hTopen p), ?_⟩
    rw [hFapply, hTzero]
    exact hHzero p t
  · intro p y
    obtain ⟨x, hx⟩ := hTonto p y
    refine ⟨x, ?_⟩
    simpa only [hFapply, hHend, ContinuousMap.id_apply] using hx
  · intro p honto t
    have hseedonto : Function.Surjective (h p) :=
      (KisterEmbeddingSeedAll.surjective_seed_iff g hg hgzero p).mpr honto
    have hHonto : Function.Surjective (H (p, t)) := by
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [hHleft p t ht]
        exact hαsurj p hseedonto (firstTime t)
      · rw [hHright p t (lt_of_not_ge ht)]
        exact RadialStraightening.surjective_family_of_surjective
          r hrzero hrmono p hseedonto (secondTime t)
    exact hHonto.comp (hTonto p)

end Smoothability.KisterDeformation
