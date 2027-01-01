/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.DiagonalTube
public import Smoothability.Topology.BundleBallHomeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-! # The tangent bundle as an open neighborhood of the diagonal

The genuine exponential tube and radial disk-bundle homeomorphism give a homeomorphism from
the original tangent bundle to an open neighborhood of the diagonal. A smooth Riemannian metric
is chosen internally, so the public statements assume only a compact Hausdorff boundaryless
smooth manifold with finite-dimensional real model. The empty manifold is included.

The homeomorphism lies over the first projection and identifies the zero section exactly with
the diagonal. In particular it preserves the complements needed for relative Thom cohomology.
-/

public section
open Bundle Manifold Set TopologicalSpace
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

section Riemannian
variable [Nonempty M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

private theorem exists_tangentBundle_homeomorph_diagonalNeighborhood_of_riemannian :
    ∃ U : Opens (M × M), ∃ e : TangentBundle I M ≃ₜ U,
      (∀ p, (e p).val.1 = p.proj) ∧
      ∀ x, (e (zeroSection E (TangentSpace I) x)).val = (x, x) := by
  have : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨r, hr, Φ, hsource, hforward, _, _⟩ :=
    exists_partialDiffeomorph_diagonalExponential (I := I) (M := M)
  let U : Opens (M × M) := ⟨Φ.target, Φ.open_target⟩
  let β := bundleBallHomeomorph E (TangentSpace I : M → Type _) hr
  let e : TangentBundle I M ≃ₜ U := β.trans ((Homeomorph.setCongr hsource.symm).trans
    Φ.toOpenPartialHomeomorph.toHomeomorphSourceTarget)
  have heval (p : TangentBundle I M) : (e p).val = Φ (β p).val := rfl
  refine ⟨U, e, ?_, ?_⟩
  · intro p
    rw [heval, hforward]
    exact bundleBallHomeomorph_proj E (TangentSpace I) hr p
  · intro x
    rw [heval, bundleBallHomeomorph_zeroSection, hforward]
    exact Prod.ext rfl (TauCeti.Manifold.riemannianExp_zero x)

end Riemannian

/-- The original tangent bundle of a compact smooth manifold is homeomorphic, over the first
projection, to an open neighborhood of its diagonal. The zero section maps to the diagonal.
A smooth metric is constructed internally; it is absent from the statement. -/
theorem exists_tangentBundle_homeomorph_diagonalNeighborhood :
    ∃ U : Opens (M × M), ∃ e : TangentBundle I M ≃ₜ U,
      (∀ p, (e p).val.1 = p.proj) ∧
      ∀ x, (e (zeroSection E (TangentSpace I) x)).val = (x, x) := by
  cases isEmpty_or_nonempty M with
  | inl h =>
    let : IsEmpty (TangentBundle I M) := ⟨fun p => isEmptyElim p.proj⟩
    exact ⟨⊤, Homeomorph.empty, fun p => isEmptyElim p, fun x => isEmptyElim x⟩
  | inr h =>
      let g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) :=
        Classical.choice TauCeti.nonempty_contMDiffRiemannianMetric
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      have : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) := inferInstance
      exact exists_tangentBundle_homeomorph_diagonalNeighborhood_of_riemannian

variable (I M)

/-- A chosen open neighborhood of the diagonal, obtained from the original tangent bundle. -/
def diagonalNeighborhood : Opens (M × M) :=
  Classical.choose (exists_tangentBundle_homeomorph_diagonalNeighborhood (I := I) (M := M))

/-- The homeomorphism to the chosen diagonal neighborhood, with the original tangent topology. -/
def diagonalNeighborhoodHomeomorph : TangentBundle I M ≃ₜ diagonalNeighborhood I M :=
  Classical.choose (Classical.choose_spec
    (exists_tangentBundle_homeomorph_diagonalNeighborhood (I := I) (M := M)))

/-- The chosen neighborhood identification retains the original base as its first coordinate. -/
theorem diagonalNeighborhoodHomeomorph_fst (p : TangentBundle I M) :
    (diagonalNeighborhoodHomeomorph I M p).val.1 = p.proj :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_tangentBundle_homeomorph_diagonalNeighborhood (I := I) (M := M)))).1 p

/-- The actual zero section maps to the original diagonal. -/
theorem diagonalNeighborhoodHomeomorph_zeroSection (x : M) :
    (diagonalNeighborhoodHomeomorph I M (zeroSection E (TangentSpace I) x)).val =
      (x, x) :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_tangentBundle_homeomorph_diagonalNeighborhood (I := I) (M := M)))).2 x

/-- The chosen open set contains every point of the original diagonal. -/
theorem diagonal_subset_diagonalNeighborhood :
    diagonal M ⊆ (diagonalNeighborhood I M : Set (M × M)) := by
  rintro ⟨x, y⟩ h
  have hxy : x = y := h
  subst y
  exact (diagonalNeighborhoodHomeomorph_zeroSection I M x) ▸
    (diagonalNeighborhoodHomeomorph I M (zeroSection E (TangentSpace I) x)).property

/-- Membership in the diagonal detects exactly the zero vector of the original fibre. -/
theorem diagonalNeighborhoodHomeomorph_mem_diagonal_iff (p : TangentBundle I M) :
    (diagonalNeighborhoodHomeomorph I M p).val ∈ diagonal M ↔ p.2 = 0 := by
  constructor
  · intro h
    have hfirst := diagonalNeighborhoodHomeomorph_fst I M p
    have heq : (diagonalNeighborhoodHomeomorph I M p).val = (p.proj, p.proj) :=
      Prod.ext hfirst ((show (diagonalNeighborhoodHomeomorph I M p).val.1 =
        (diagonalNeighborhoodHomeomorph I M p).val.2 from h).symm.trans hfirst)
    have hpzero := (diagonalNeighborhoodHomeomorph I M).injective
      (Subtype.ext (heq.trans (diagonalNeighborhoodHomeomorph_zeroSection I M p.proj).symm))
    exact TotalSpace.mk_injective p.proj ((TotalSpace.eta p).trans hpzero)
  · intro h
    have hpzero : p = zeroSection E (TangentSpace I) p.proj :=
      (TotalSpace.eta p).symm.trans (congrArg (TotalSpace.mk p.proj) h)
    rw [hpzero, diagonalNeighborhoodHomeomorph_zeroSection]
    rfl

end Smoothability
