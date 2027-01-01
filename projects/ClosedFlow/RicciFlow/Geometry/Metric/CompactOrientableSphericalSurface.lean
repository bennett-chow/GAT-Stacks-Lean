/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Synge.Even
import DifferentialGeometry.Geometry.Curvature.PositiveSectional
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SimplyConnectedSpaceForm
import DifferentialGeometry.Geometry.Metric.Sphere.Round.TotalArea
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Topology.Manifold.Components

/-!
# Compact orientable surfaces of unit sectional curvature

Let `N` be a compact boundaryless smooth oriented surface, given as a `ClosedOrientedManifold 2`,
and let `h` be a smooth Riemannian metric on `N` whose standard curvature numerator satisfies
`Rm_h(X, Y, Y, X) = h(X, X) h(Y, Y) - h(X, Y) ^ 2` for all tangent vectors
(`UnitSurfaceCurvature`). This file states and proves:

* every connected component of `N`, with its restricted metric, is isometric to the round unit
  sphere `S² ⊂ ℝ³` (`exists_roundTwoSphere_isometry_on_each_component`);
* `N` has finitely many components, and its Riemannian volume is `4π` times their number
  (`riemannianVolume_eq_card_components_mul_four_pi`);
* if `N` is nonempty, its Riemannian volume is at least `4π`
  (`four_pi_le_riemannianVolume_of_nonempty_orientable_unit_surface`).

The proof restricts the metric, the curvature and the orientation to each component, gets
positive sectional curvature from the Gram determinant, applies Synge's theorem in even
dimension to make each component simply connected, and applies the Killing–Hopf theorem with
curvature `1`. The volume follows by transferring the Riemannian measure along each isometry,
using the area `4π` of the unit sphere, and summing over the finitely many disjoint open
components.

Motivation: Bamler III, arXiv:2009.03243v2 (`RF-30-arxiv-2.tex`), in the proof that
`Prop_eps_reg_codim_4_weaker` implies `Prop_reg_codim_4` (l.6011–6043), uses this fact at
l.6038–6042: the link `N` of the flat three-dimensional cone has `sec ≡ 1`, is orientable, and
has volume less than `vol(S²)`, which is impossible.

Not covered here: the Bamler spherical-link application itself (producing the oriented link, its
curvature and its volume identity), the orientation double-cover reduction (O-E6-COVER),
nonorientable surfaces (the unit `ℝP²` has area `2π`), and other dimensions.
-/

open Bundle Metric MeasureTheory
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ClosedOrientedManifold

namespace RicciFlow.Geometry

universe u

-- Explicit fixed Euclidean sphere-model dictionary; not a geometric assumption.
variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1)]

variable (N : ClosedOrientedManifold.{u} 2)
  (h : SmoothRiemannianMetric (𝓡 2) N.Carrier)

-- All planes, including degenerate pairs, have an unambiguous numerator.
def UnitSurfaceCurvature : Prop :=
  ∀ x : N.Carrier, ∀ X Y : TangentSpace (𝓡 2) x,
    metricRm04StandardAt h x X Y Y X =
      h.inner x X X * h.inner x Y Y - h.inner x X Y * h.inner x X Y

def CompactOrientableUnitSurfaceComponentContract : Prop :=
  UnitSurfaceCurvature N h →
    ∀ C : ConnectedComponents N.Carrier,
      ∃ Φ : (componentOpen N C) ≃ₘ⟮𝓡 2, 𝓡 2⟯
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ (x : componentOpen N C) (v w : TangentSpace (𝓡 2) x),
          (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
            (Φ x) (mfderiv (𝓡 2) (𝓡 2) Φ x v)
              (mfderiv (𝓡 2) (𝓡 2) Φ x w) =
            (h.restrictOpen (componentOpen N C)).inner x v w

def CompactOrientableUnitSurfaceVolumeContract : Prop :=
  UnitSurfaceCurvature N h →
    Finite (ConnectedComponents N.Carrier) ∧
    riemannianVolumeMeasure (𝓡 2) N.Carrier h Set.univ =
      (Nat.card (ConnectedComponents N.Carrier) : ℝ≥0∞) *
        ENNReal.ofReal (4 * Real.pi) ∧
    (Nonempty N.Carrier →
      ENNReal.ofReal (4 * Real.pi) ≤
        riemannianVolumeMeasure (𝓡 2) N.Carrier h Set.univ)

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1)] in
/-- The unit curvature numerator restricts to each component, with the restricted metric:
the inclusion of an open subset has the identity differential. -/
private theorem unitCurvature_componentOpen (hK : UnitSurfaceCurvature N h)
    (C : ConnectedComponents N.Carrier) (x : componentOpen N C)
    (X Y : TangentSpace (𝓡 2) x) :
    metricRm04StandardAt (h.restrictOpen (componentOpen N C)) x X Y Y X =
      (h.restrictOpen (componentOpen N C)).inner x X X *
          (h.restrictOpen (componentOpen N C)).inner x Y Y -
        (h.restrictOpen (componentOpen N C)).inner x X Y *
          (h.restrictOpen (componentOpen N C)).inner x X Y := by
  refine (metricRm04StandardAt_restrictOpen h (componentOpen N C) x X Y Y X).trans ?_
  simp only [mfderiv_subtype_val_apply]
  exact hK x X Y

/-- **Each component of a compact orientable unit-curvature surface is a round unit sphere.**

Let `N` be a compact boundaryless oriented smooth surface and `h` a smooth Riemannian metric on
`N` with `Rm_h(X, Y, Y, X) = h(X, X) h(Y, Y) - h(X, Y) ^ 2` for all tangent vectors. Then every
connected component of `N` admits a diffeomorphism onto the unit sphere `S² ⊂ ℝ³` that pulls
the round metric back to the restriction of `h`. `N` need not be connected or nonempty.

Each component is compact and connected, carries the restricted orientation of `N`, and has
positive sectional curvature, so Synge's theorem in even dimension makes it simply connected;
the Killing–Hopf theorem with curvature `1` then gives the isometry.

Motivation: Bamler III (arXiv:2009.03243v2, `RF-30-arxiv-2.tex`) uses this classification at
l.6038–6042 (DAG E6), in the proof that `Prop_eps_reg_codim_4_weaker` implies
`Prop_reg_codim_4` (l.6011–6043). Not covered here: the full Bamler spherical-link application,
the orientation double-cover reduction O-E6-COVER, nonorientable surfaces, and other
dimensions. -/
theorem exists_roundTwoSphere_isometry_on_each_component :
    CompactOrientableUnitSurfaceComponentContract N h := by
  intro hK C
  have : CompactSpace (componentOpen N C) :=
    isCompact_iff_compactSpace.mp (isCompact_componentSet N C)
  have : ConnectedSpace (componentOpen N C) :=
    isConnected_iff_connectedSpace.mp (isConnected_componentSet N C)
  have hunit := unitCurvature_componentOpen N h hK C
  have hpos : HasPositiveSectionalCurvature (h.restrictOpen (componentOpen N C)) := by
    intro x W T hWT
    have hgram := gram_determinant_pos (h.restrictOpen (componentOpen N C)) x W T hWT
    rw [sq] at hgram
    exact hgram.trans_eq (hunit x W T).symm
  have : SimplyConnectedSpace (componentOpen N C) :=
    synge_simplyConnected_of_even_dim (E := EuclideanSpace ℝ (Fin 2)) (n := 2)
      finrank_euclideanSpace_fin le_rfl even_two (h.restrictOpen (componentOpen N C)) hpos
      ⟨(componentOrientation N C).orientation,
        DifferentialGeometry.Topology.Manifold.isCompatibleOrientation_of_manifoldOrientation _⟩
  obtain ⟨Φ, hΦ⟩ :=
    exists_isometry_round_sphere_of_constant_positive_sectional_curvature (I := 𝓡 2)
      (n := 2) one_lt_two finrank_euclideanSpace_fin (h.restrictOpen (componentOpen N C)) 1
      one_pos fun x X Y => (hunit x X Y).trans (one_mul _).symm
  exact ⟨Φ, fun x v w => (hΦ x v w).trans (one_mul _)⟩

/-- Each component of a compact orientable unit-curvature surface has Riemannian volume `4π`:
the isometry onto the unit sphere carries the component's volume to the area of `S²`. -/
private theorem riemannianVolume_componentSet_eq_four_pi (hK : UnitSurfaceCurvature N h)
    (C : ConnectedComponents N.Carrier) :
    riemannianVolumeMeasure (𝓡 2) N.Carrier h (componentSet N C) =
      ENNReal.ofReal (4 * Real.pi) := by
  obtain ⟨Φ, hΦ⟩ := exists_roundTwoSphere_isometry_on_each_component N h hK C
  have : CompactSpace (componentOpen N C) :=
    isCompact_iff_compactSpace.mp (isCompact_componentSet N C)
  let : MeasurableSpace N.Carrier := borel N.Carrier
  have : BorelSpace N.Carrier := ⟨rfl⟩
  have hpre : riemannianVolumeMeasure (𝓡 2) (componentOpen N C)
      (h.restrictOpen (componentOpen N C)) (Subtype.val ⁻¹' componentSet N C) =
      riemannianVolumeMeasure (𝓡 2) N.Carrier h (componentSet N C) :=
    Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
      h (componentOpen N C) (isOpen_componentSet N C).measurableSet subset_rfl
  have hfull : (Subtype.val ⁻¹' componentSet N C : Set (componentOpen N C)) = Set.univ :=
    Set.eq_univ_of_forall fun x => x.2
  have himage :=
    Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
      (h.restrictOpen (componentOpen N C)) (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
      Φ Φ.isLocalDiffeomorph (EquivLike.injective Φ) (fun x v w => (hΦ x v w).symm)
      MeasurableSet.univ
  rw [Set.image_univ_of_surjective (EquivLike.surjective Φ)] at himage
  rw [← hpre, hfull, himage]
  exact riemannianVolumeMeasure_roundMetric_sphere_univ_eq

/-- **Volume quantization for compact orientable unit-curvature surfaces.**

Let `N` be a compact boundaryless oriented smooth surface and `h` a smooth Riemannian metric on
`N` with `Rm_h(X, Y, Y, X) = h(X, X) h(Y, Y) - h(X, Y) ^ 2` for all tangent vectors. Then `N`
has finitely many connected components, its Riemannian volume is `4π` times their number, and
it is at least `4π` when `N` is nonempty. The empty surface has volume `0`.

Each component is isometric to the unit sphere
(`exists_roundTwoSphere_isometry_on_each_component`), so it has volume `4π`; the components are
finitely many disjoint open sets covering `N`.

Motivation: Bamler III (arXiv:2009.03243v2, `RF-30-arxiv-2.tex`) uses `vol(N) ≥ vol(S²)` at
l.6038–6042 (DAG E6), in the proof that `Prop_eps_reg_codim_4_weaker` implies
`Prop_reg_codim_4` (l.6011–6043). Not covered here: the full Bamler spherical-link application,
the orientation double-cover reduction O-E6-COVER, nonorientable surfaces, and other
dimensions. -/
theorem riemannianVolume_eq_card_components_mul_four_pi :
    CompactOrientableUnitSurfaceVolumeContract N h := by
  intro hK
  have hfin : Finite (ConnectedComponents N.Carrier) := N.finite_components
  have hvol : riemannianVolumeMeasure (𝓡 2) N.Carrier h Set.univ =
      (Nat.card (ConnectedComponents N.Carrier) : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi) := by
    let : MeasurableSpace N.Carrier := borel N.Carrier
    have : BorelSpace N.Carrier := ⟨rfl⟩
    let : Fintype (ConnectedComponents N.Carrier) := Fintype.ofFinite _
    have hunion : (⋃ C, componentSet N C) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨ConnectedComponents.mk x, rfl⟩
    have hdisj : Pairwise (Function.onFun Disjoint (componentSet N)) := by
      intro C D hCD
      refine Set.disjoint_left.mpr fun x hxC hxD => hCD ?_
      rw [mem_componentSet] at hxC hxD
      rw [← hxC, ← hxD]
    rw [← hunion, measure_iUnion hdisj fun C => (isOpen_componentSet N C).measurableSet,
      tsum_fintype]
    simp only [riemannianVolume_componentSet_eq_four_pi N h hK, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  refine ⟨hfin, hvol, fun _ => ?_⟩
  rw [hvol]
  exact le_mul_of_one_le_left zero_le (Nat.one_le_cast.mpr Nat.card_pos)

/-- **A nonempty compact orientable unit-curvature surface has volume at least `4π`.**

This is the third clause of `riemannianVolume_eq_card_components_mul_four_pi`: a nonempty `N`
has at least one component, and each component has volume `4π`.

Motivation: Bamler III (arXiv:2009.03243v2, `RF-30-arxiv-2.tex`) contradicts
`vol(N, g^N) = e^{W_∞} vol(S²) < vol(S²)` with this bound at l.6038–6042 (DAG E6), in the proof
that `Prop_eps_reg_codim_4_weaker` implies `Prop_reg_codim_4` (l.6011–6043). Not covered here:
the full Bamler spherical-link application (which must produce the oriented link, its unit
curvature and its nonemptiness), the orientation double-cover reduction O-E6-COVER,
nonorientable surfaces, and other dimensions. -/
theorem four_pi_le_riemannianVolume_of_nonempty_orientable_unit_surface :
    UnitSurfaceCurvature N h → Nonempty N.Carrier →
      ENNReal.ofReal (4 * Real.pi) ≤ riemannianVolumeMeasure (𝓡 2) N.Carrier h Set.univ :=
  fun hK hne => (riemannianVolume_eq_card_components_mul_four_pi N h hK).2.2 hne

end RicciFlow.Geometry
