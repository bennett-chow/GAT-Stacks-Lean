/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.KisterEmbeddingSeed

/-! # The actual Kister radial seed in every finite dimension

The positive-dimensional branch is exactly the accepted interpolation of
original disk inradii. The singleton branch uses the literal identity scalar,
not a minimum over an empty unit sphere. Both branches retain the original
radial formula and its actual compact-open continuity for later straightening.

Ball-image formulas below use the actual scalar family. They do not identify
singleton-model open balls with balls of the empty-sphere minimum.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of Mathematics
(2) 80 (1964), Proposition 4, printed pp.193--194, with the elementary
zero-dimensional identity case treated separately.
-/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.KisterEmbeddingSeedAll

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual scalar family: inradius interpolation on a nontrivial model,
and the original identity scalar on a singleton model. -/
@[expose] def scalarFamily (g : C(P, C(E, E))) : C(P, C(ℝ, ℝ)) := by
  classical
  exact if Nontrivial E then KisterEmbeddingSeed.scalarFamily g
    else ContinuousMap.const P (ContinuousMap.id ℝ)

theorem scalarFamily_eq_of_nontrivial [Nontrivial E] (g : C(P, C(E, E))) :
    scalarFamily g = KisterEmbeddingSeed.scalarFamily g := by
  simp only [scalarFamily, ite_eq_left (inferInstance : Nontrivial E)]

theorem scalarFamily_eq_of_subsingleton [Subsingleton E] (g : C(P, C(E, E))) :
    scalarFamily g = ContinuousMap.const P (ContinuousMap.id ℝ) := by
  simp only [scalarFamily, ite_eq_right
    (not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton E))]

/-- Exact original scalar coordinates in the positive-dimensional branch. -/
theorem scalarFamily_apply_of_nontrivial [Nontrivial E]
    (g : C(P, C(E, E))) (p : P) (s : ℝ) :
    scalarFamily g p s = RadialInterpolation.scalar
      (fun n => EmbeddingRadius.sphereMinimum (g p) (n : ℝ)) s := by
  rw [scalarFamily_eq_of_nontrivial]
  rfl

/-- The zero-dimensional branch is the identity even at positive scalar radii. -/
theorem scalarFamily_apply_of_subsingleton [Subsingleton E]
    (g : C(P, C(E, E))) (p : P) (s : ℝ) : scalarFamily g p s = s := by
  rw [scalarFamily_eq_of_subsingleton]
  rfl

theorem scalarFamily_zero (g : C(P, C(E, E))) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    scalarFamily g p 0 = 0 := by
  by_cases h : Nontrivial E
  · let : Nontrivial E := h
    rw [scalarFamily_eq_of_nontrivial]
    exact KisterEmbeddingSeed.scalarFamily_zero g hgzero p
  · let : Subsingleton E := not_nontrivial_iff_subsingleton.mp h
    exact scalarFamily_apply_of_subsingleton g p 0

theorem scalarFamily_strictMonoOn (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    StrictMonoOn (scalarFamily g p) (Ici 0) := by
  by_cases h : Nontrivial E
  · let : Nontrivial E := h
    rw [scalarFamily_eq_of_nontrivial]
    exact KisterEmbeddingSeed.scalarFamily_strictMonoOn g hg hgzero p
  · let : Subsingleton E := not_nontrivial_iff_subsingleton.mp h
    intro a _ b _ hab
    simpa only [scalarFamily_apply_of_subsingleton] using hab

/-- The original radial seed, constructed on every original finite-dimensional
real normed model, with its scalar coordinates retained. -/
@[expose] def seed (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) : C(P, C(E, E)) :=
  RadialReparametrization.family (scalarFamily g)
    (scalarFamily_zero g hgzero) (scalarFamily_strictMonoOn g hg hgzero)

theorem seed_apply (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) (x : E) :
    seed g hg hgzero p x = (scalarFamily g p ‖x‖ / ‖x‖) • x := rfl

@[simp] theorem seed_zero (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    seed g hg hgzero p 0 = 0 :=
  RadialReparametrization.map_zero (scalarFamily g p)

theorem norm_seed (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) (x : E) :
    ‖seed g hg hgzero p x‖ = scalarFamily g p ‖x‖ :=
  RadialReparametrization.norm_map (scalarFamily g p)
    (scalarFamily_zero g hgzero p) (scalarFamily_strictMonoOn g hg hgzero p) x

theorem isOpenEmbedding_seed (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    IsOpenEmbedding (seed g hg hgzero p) :=
  RadialReparametrization.isOpenEmbedding_family (scalarFamily g)
    (scalarFamily_zero g hgzero) (scalarFamily_strictMonoOn g hg hgzero) p

theorem continuous_seed (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) :
    Continuous fun z : P × E => seed g hg hgzero z.1 z.2 :=
  ContinuousMap.continuous_uncurry_of_continuous (seed g hg hgzero)

/-- Exact equality of the original maps in the nontrivial branch. The two
continuity and monotonicity witnesses do not change these maps. -/
theorem seed_eq_of_nontrivial [Nontrivial E] (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) :
    seed g hg hgzero = KisterEmbeddingSeed.seed g hg hgzero := by
  apply ContinuousMap.ext
  intro p
  apply ContinuousMap.ext
  intro x
  rw [seed_apply, scalarFamily_eq_of_nontrivial, KisterEmbeddingSeed.seed_apply]

/-- The actual singleton-model seed is the identity family. -/
theorem seed_eq_identity_of_subsingleton [Subsingleton E] (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) :
    seed g hg hgzero = ContinuousMap.const P (ContinuousMap.id E) := by
  apply ContinuousMap.ext
  intro p
  exact ContinuousMap.ext (fun x => Subsingleton.elim (seed g hg hgzero p x) x)

/-- Every original map on a singleton model equals that actual identity seed. -/
theorem seed_eq_original_of_subsingleton [Subsingleton E] (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) :
    seed g hg hgzero = g := by
  apply ContinuousMap.ext
  intro p
  exact ContinuousMap.ext (fun x => Subsingleton.elim (seed g hg hgzero p x) (g p x))

/-- Exact disk images retain the actual scalar rather than an empty-sphere
minimum. This statement includes every nonnegative source radius. -/
theorem seed_image_closedBall (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0)
    (p : P) (a : ℝ) (ha : 0 ≤ a) :
    seed g hg hgzero p '' closedBall (0 : E) a =
      closedBall (0 : E) (scalarFamily g p a) :=
  RadialReparametrization.image_closedBall (scalarFamily g p)
    (scalarFamily_zero g hgzero p) (scalarFamily_strictMonoOn g hg hgzero p)
    (scalarFamily g p).continuous.continuousOn a ha

theorem seed_image_ball (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0)
    (p : P) (a : ℝ) (ha : 0 ≤ a) :
    seed g hg hgzero p '' ball (0 : E) a = ball (0 : E) (scalarFamily g p a) :=
  RadialReparametrization.image_ball (scalarFamily g p)
    (scalarFamily_zero g hgzero p) (scalarFamily_strictMonoOn g hg hgzero p)
    (scalarFamily g p).continuous.continuousOn a ha

/-- Each original integer seed disk lies in its original embedding disk image,
in every dimension. -/
theorem seed_image_closedBall_subset (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) (n : ℕ) :
    seed g hg hgzero p '' closedBall (0 : E) (n : ℝ) ⊆
      g p '' closedBall (0 : E) (n : ℝ) := by
  by_cases h : Nontrivial E
  · let : Nontrivial E := h
    rw [seed_eq_of_nontrivial]
    exact KisterEmbeddingSeed.seed_image_closedBall_subset g hg hgzero p n
  · let : Subsingleton E := not_nontrivial_iff_subsingleton.mp h
    simpa only [seed_eq_original_of_subsingleton g hg hgzero] using
      (Subset.rfl : g p '' closedBall (0 : E) (n : ℝ) ⊆
        g p '' closedBall (0 : E) (n : ℝ))

theorem range_seed_subset (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    range (seed g hg hgzero p) ⊆ range (g p) := by
  by_cases h : Nontrivial E
  · let : Nontrivial E := h
    rw [seed_eq_of_nontrivial]
    exact KisterEmbeddingSeed.range_seed_subset g hg hgzero p
  · let : Subsingleton E := not_nontrivial_iff_subsingleton.mp h
    simpa only [seed_eq_original_of_subsingleton g hg hgzero] using
      (Subset.rfl : range (g p) ⊆ range (g p))

/-- The all-dimensional seed preserves exactly the original onto locus.
Positive-dimensional cofinality remains a proved consequence of onto-ness. -/
theorem surjective_seed_iff (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    Function.Surjective (seed g hg hgzero p) ↔ Function.Surjective (g p) := by
  by_cases h : Nontrivial E
  · let : Nontrivial E := h
    rw [seed_eq_of_nontrivial]
    exact KisterEmbeddingSeed.surjective_seed_iff g hg hgzero p
  · let : Subsingleton E := not_nontrivial_iff_subsingleton.mp h
    simp only [seed_eq_original_of_subsingleton g hg hgzero]

end Smoothability.KisterEmbeddingSeedAll
