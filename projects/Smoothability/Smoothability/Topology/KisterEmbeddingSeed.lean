/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.EmbeddingComparisonRadius
public import Smoothability.Topology.RadialInterpolation
public import Smoothability.Topology.RadialReparametrization
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Kister's actual radial seed for an original embedding family

The prescribed integer radii are the actual inradii of the original disk
images. Linear interpolation and original radial evaluation give a continuous
compact-open family of origin-fixing open embeddings, with exact integer
disk images contained in the corresponding original disk images.

The radii need not diverge. When a particular original embedding is onto,
compactness of the inverse image of each target disk proves cofinality and
hence proves that this particular seed is onto as well.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of Mathematics
(2) 80 (1964), Proposition 4, printed pp.193--194. Primary source:
`work/ks-references/Kister1964Microbundles.pdf`,
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
This is the actual seed, not the subsequent stabilized deformation.
-/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.KisterEmbeddingSeed

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual contained-ball radius of the original integer disk image. -/
@[expose] def radius (g : C(P, C(E, E))) (n : ℕ) : C(P, ℝ) :=
  ⟨fun p => EmbeddingRadius.sphereMinimum (g p) (n : ℝ),
    EmbeddingRadius.continuous_sphereMinimum g (ContinuousMap.const P (n : ℝ))⟩

theorem radius_apply (g : C(P, C(E, E))) (n : ℕ) (p : P) :
    radius g n p = EmbeddingRadius.sphereMinimum (g p) (n : ℝ) := rfl

/-- The original linear interpolation, continuous in the compact-open topology
as all of its actual integer inradii vary continuously. -/
@[expose] def scalarFamily (g : C(P, C(E, E))) : C(P, C(ℝ, ℝ)) :=
  ⟨fun p => ⟨RadialInterpolation.scalar (fun n => radius g n p),
      RadialInterpolation.continuous_scalar _⟩,
    ContinuousMap.continuous_of_continuous_uncurry _
      (RadialInterpolation.continuous_scalar_family (radius g))⟩

theorem scalarFamily_apply (g : C(P, C(E, E))) (p : P) (s : ℝ) :
    scalarFamily g p s = RadialInterpolation.scalar (fun n => radius g n p) s := rfl

/-- Every original integer interpolation value is its original inradius. -/
theorem scalarFamily_nat (g : C(P, C(E, E))) (p : P) (n : ℕ) :
    scalarFamily g p (n : ℝ) = radius g n p :=
  RadialInterpolation.scalar_nat (fun n => radius g n p) n

variable [Nontrivial E]

theorem radius_zero (g : C(P, C(E, E))) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    radius g 0 p = 0 := by
  rw [radius_apply, Nat.cast_zero]
  exact EmbeddingRadius.sphereMinimum_zero (g p) (hgzero p)

theorem radius_strictMono (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    StrictMono fun n : ℕ => radius g n p := by
  intro m n hmn
  exact EmbeddingRadius.sphereMinimum_lt_sphereMinimum (g p) (hg p) (hgzero p)
    (Nat.cast_nonneg m) (by exact_mod_cast hmn)

theorem scalarFamily_zero (g : C(P, C(E, E))) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    scalarFamily g p 0 = 0 := by
  change RadialInterpolation.scalar (fun n => radius g n p) 0 = 0
  rw [RadialInterpolation.scalar_zero, radius_zero g hgzero]

theorem scalarFamily_strictMonoOn (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    StrictMonoOn (scalarFamily g p) (Ici 0) :=
  RadialInterpolation.strictMonoOn_scalar (fun n => radius g n p)
    (radius_strictMono g hg hgzero p)

/-- Kister's original seed on the original model, bundled with its actual
joint compact-open continuity. It may have a proper bounded image. -/
@[expose] def seed (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) : C(P, C(E, E)) :=
  RadialReparametrization.family (scalarFamily g)
    (scalarFamily_zero g hgzero) (scalarFamily_strictMonoOn g hg hgzero)

/-- Exact original coordinates, including the totalized formula at zero. -/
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

/-- Openness and the inverse topology are derived from actual radial maps;
there is no invariance-of-domain or inverse-continuity hypothesis. -/
theorem isOpenEmbedding_seed (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    IsOpenEmbedding (seed g hg hgzero p) :=
  RadialReparametrization.isOpenEmbedding_family (scalarFamily g)
    (scalarFamily_zero g hgzero) (scalarFamily_strictMonoOn g hg hgzero) p

theorem continuous_seed (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) :
    Continuous fun z : P × E => seed g hg hgzero z.1 z.2 :=
  ContinuousMap.continuous_uncurry_of_continuous (seed g hg hgzero)

/-- Exact image of each original closed integer disk, including the zero disk. -/
theorem seed_image_closedBall (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) (n : ℕ) :
    seed g hg hgzero p '' closedBall (0 : E) (n : ℝ) =
      closedBall (0 : E) (radius g n p) := by
  change RadialReparametrization.map (scalarFamily g p) '' closedBall (0 : E) (n : ℝ) = _
  rw [RadialReparametrization.image_closedBall (scalarFamily g p)
    (scalarFamily_zero g hgzero p) (scalarFamily_strictMonoOn g hg hgzero p)
    (scalarFamily g p).continuous.continuousOn n (Nat.cast_nonneg n), scalarFamily_nat]

/-- Exact image of each original open integer disk, including the empty zero disk. -/
theorem seed_image_ball (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) (n : ℕ) :
    seed g hg hgzero p '' ball (0 : E) (n : ℝ) =
      ball (0 : E) (radius g n p) := by
  change RadialReparametrization.map (scalarFamily g p) '' ball (0 : E) (n : ℝ) = _
  rw [RadialReparametrization.image_ball (scalarFamily g p)
    (scalarFamily_zero g hgzero p) (scalarFamily_strictMonoOn g hg hgzero p)
    (scalarFamily g p).continuous.continuousOn n (Nat.cast_nonneg n), scalarFamily_nat]

/-- Every seed disk lies in the corresponding actual original disk image. -/
theorem seed_image_closedBall_subset (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) (n : ℕ) :
    seed g hg hgzero p '' closedBall (0 : E) (n : ℝ) ⊆
      g p '' closedBall (0 : E) (n : ℝ) := by
  rw [seed_image_closedBall]
  exact EmbeddingRadius.closedBall_sphereMinimum_subset_image_closedBall
    (g p) (hg p) (hgzero p) n (Nat.cast_nonneg n)

/-- The possibly proper range is the literal union of the original inradius balls. -/
theorem range_seed (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    range (seed g hg hgzero p) = ⋃ n : ℕ, ball (0 : E) (radius g n p) := by
  change range (RadialReparametrization.map (E := E) (scalarFamily g p)) = _
  rw [RadialReparametrization.range_map (scalarFamily g p)
    (scalarFamily_zero g hgzero p) (scalarFamily_strictMonoOn g hg hgzero p)
    (scalarFamily g p).continuous.continuousOn]
  simp only [scalarFamily_nat]

/-- Forward range inclusion follows from original finite-disk inclusions. -/
theorem range_seed_subset (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    range (seed g hg hgzero p) ⊆ range (g p) := by
  rintro y ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ closedBall (0 : E) (n : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right] using hn.le
  exact image_subset_range _ _
    (seed_image_closedBall_subset g hg hgzero p n ⟨x, hx, rfl⟩)

/-- Cofinal inradii are proved only on the actual surjective locus. Compactness
of the original inverse image bounds all preimages of the target disk. -/
theorem exists_radius_gt_of_surjective (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (p : P) (hp : Function.Surjective (g p)) (R : ℝ) :
    ∃ n : ℕ, R < radius g n p := by
  have hK : IsCompact ((g p) ⁻¹' closedBall (0 : E) (R + 1)) :=
    (hg p).isEmbedding.isInducing.isCompact_preimage'
      (isCompact_closedBall (0 : E) (R + 1)) (fun y _ => hp y)
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hsub : closedBall (0 : E) (R + 1) ⊆ g p '' closedBall (0 : E) (n : ℝ) := by
    intro y hy
    obtain ⟨x, hxy⟩ := hp y
    have hxK : x ∈ (g p) ⁻¹' closedBall (0 : E) (R + 1) := by
      change g p x ∈ closedBall (0 : E) (R + 1)
      rw [hxy]
      exact hy
    have hxB : ‖x‖ ≤ B := by
      simpa only [mem_closedBall, dist_zero_right] using hB hxK
    exact ⟨x, by simpa only [mem_closedBall, dist_zero_right] using hxB.trans hn.le, hxy⟩
  have hle : R + 1 ≤ radius g n p :=
    EmbeddingRadius.le_sphereMinimum_of_closedBall_subset
      (g p) (hg p) n (Nat.cast_nonneg n) (R + 1) hsub
  exact ⟨n, (lt_add_one R).trans_le hle⟩

/-- If the original embedding is onto, its actual radial seed is onto. -/
theorem surjective_seed_of_surjective (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0)
    (p : P) (hp : Function.Surjective (g p)) :
    Function.Surjective (seed g hg hgzero p) := by
  intro y
  obtain ⟨n, hn⟩ := exists_radius_gt_of_surjective g hg p hp ‖y‖
  have hy : y ∈ closedBall (0 : E) (radius g n p) := by
    simpa only [mem_closedBall, dist_zero_right] using hn.le
  rw [← seed_image_closedBall g hg hgzero p n] at hy
  obtain ⟨x, _, hxy⟩ := hy
  exact ⟨x, hxy⟩

/-- The seed preserves exactly the original surjective locus; bounded-image
original embeddings are not silently replaced by homeomorphisms. -/
theorem surjective_seed_iff (g : C(P, C(E, E)))
    (hg : ∀ p, IsOpenEmbedding (g p)) (hgzero : ∀ p, g p 0 = 0) (p : P) :
    Function.Surjective (seed g hg hgzero p) ↔ Function.Surjective (g p) := by
  constructor
  · intro hs y
    exact range_seed_subset g hg hgzero p (hs y)
  · exact surjective_seed_of_surjective g hg hgzero p

end Smoothability.KisterEmbeddingSeed
