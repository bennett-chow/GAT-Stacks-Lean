/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffineDistance
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphInverseBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic
import HarmonicMaps.Geometry.ConjugatedAffineProjection
import HarmonicMaps.Analysis.InnerProductSpace.WeightedGraphImage

/-!
# A graph image under actual conjugated affine projections

The maps in the finite weighted update are the actual inverse conjugates of
the supplied affine orthogonal projections. Four-radius source buffers and
first-derivative chart bounds give their regularity and their comparison with
the same affine maps. The only plane comparison premises concern those affine
maps, not the conjugated projections or their weighted image.

The ambient first-order weighted graph theorem is then applied once. It retains
the actual weighted map, its horizontal image, and one graph witness with all
height, slope and coverage conclusions. The ordinary product norm accounts for
the two factors in `c = 2 * δ₁ + 2 * M * δ₀`. No second derivative or family mass
claim is made, and construction of coherent assigned planes remains separate.

Source: Chow--Jiang--Naber, Chapter6, conjugated_first_order_budget, V182.
-/

noncomputable section
open Set Metric Manifold EuclideanGeometry ContinuousLinearMap
open scoped Manifold ContDiff Topology NNReal

namespace Submodule

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] (P : Submodule ℝ E) [CompleteSpace P]

local instance conjugatedWeightedGraphNormedSpace : NormedSpace ℝ P := P.normedSpace
local instance conjugatedWeightedGraphOrthogonalNormedSpace : NormedSpace ℝ Pᗮ :=
  Pᗮ.normedSpace

/-- A finite weighted update by actual inverse-conjugated affine projections
maps a C¹ graph to a C¹ graph. The assigned affine planes are compared with the
original horizontal plane only on closed active supports. Actual inverse
coverage, regularity and projection errors follow from the supplied chart
bounds; they are not assumed. The same graph witness has every conclusion. -/
theorem exists_contDiffOn_graph_weighted_conjugated_affineProjection
    (a : E) (I : Finset ι) (φ : ι → E → ℝ)
    (T : ι → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1)
    (Amap : ι → E ≃ₗᵢ[ℝ] E) (L : ι → AffineSubspace ℝ E)
    [∀ i, Nonempty (L i)] [∀ i, (L i).direction.HasOrthogonalProjection]
    (center : ι → E) {u : P → Pᗮ} {U A : Set P}
    {ε₀ ε₁ M : ℝ≥0} {r η : ℝ}
    (hr : 0 < r) (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hc : 2 * ((ε₁ : ℝ) + 2 * η / (1 - η)) +
      2 * (M : ℝ) * ((ε₀ : ℝ) + 3 * η / (1 - η)) < 1)
    (hsource : ∀ i ∈ I, closedBall (center i) (4 * r) ⊆ (T i).source)
    (hanchor : ∀ i ∈ I, T i (center i) = 0)
    (hD : ∀ i ∈ I, ∀ z ∈ closedBall (center i) (4 * r),
      ‖fderiv ℝ (T i) z - (Amap i).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η)
    (hoffset : ∀ i ∈ I, ‖(EuclideanGeometry.orthogonalProjection (L i) (0 : E) : E)‖ ≤ r)
    (hactive : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        a + (x : E) + (u x : E) ∈ closedBall (center i) r)
    (hplaneValue : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        ‖center i + (Amap i).symm
          (EuclideanGeometry.orthogonalProjection (L i)
            (Amap i (a + (x : E) + (u x : E) - center i)) : E) -
            (a + (x : E))‖ ≤ (ε₀ : ℝ) * r)
    (hplaneDeriv : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        ‖(Amap i).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((L i).direction.starProjection.comp
            (Amap i).toContinuousLinearEquiv.toContinuousLinearMap) -
              P.starProjection‖ ≤ (ε₁ : ℝ))
    (hφ : ∀ x ∈ U, ∀ i ∈ I,
      ContDiffAt ℝ 1 (φ i) (a + (x : E) + (u x : E)))
    (hweight : ∀ x ∈ U, ∀ i ∈ I, 0 ≤ φ i (a + (x : E) + (u x : E)))
    (hsum : ∀ x ∈ U, ∑ i ∈ I, φ i (a + (x : E) + (u x : E)) ≤ 1)
    (hcut : ∀ x ∈ U,
      ∑ i ∈ I, ‖fderiv ℝ (φ i) (a + (x : E) + (u x : E))‖ ≤ (M : ℝ) / r)
    (hcover : ∀ x ∈ A, ∀ᶠ z in nhds (a + (x : E) + (u x : E)),
      ∑ i ∈ I, φ i z = 1) :
    let πL : ι → E → E := fun i z => (EuclideanGeometry.orthogonalProjection (L i) z : E)
    let p : ι → E → E := fun i z => (T i).symm (πL i (T i z))
    let δ₀ : ℝ≥0 := ε₀ + Real.toNNReal (3 * η / (1 - η))
    let δ₁ : ℝ≥0 := ε₁ + Real.toNNReal (2 * η / (1 - η))
    let C : P × Pᗮ →L[ℝ] E := P.subtypeL.coprod Pᗮ.subtypeL
    let B : E →L[ℝ] P × Pᗮ :=
      P.orthogonalProjectionOnto.prod Pᗮ.orthogonalProjectionOnto
    let τ : P × Pᗮ → E := fun w => a + C w
    let R : P → E := fun x => a + (x : E) + (u x : E)
    let σ : E → E := fun z => z + ∑ i ∈ I, φ i z • (p i z - z)
    let σ' : P × Pᗮ → P × Pᗮ := fun w =>
      w + ∑ i ∈ I, φ i (τ w) • (B (p i (τ w) - a) - w)
    let H : P → P := fun x => P.orthogonalProjectionOnto (σ (R x) - a)
    let c : ℝ≥0 := 2 * δ₁ + 2 * M * δ₀
    (∀ x ∈ U, ∀ i ∈ I, R x ∈ tsupport (φ i) →
      πL i (T i (R x)) ∈ (T i).target ∧ p i (R x) ∈ ball (center i) (4 * r) ∧
        T i (p i (R x)) = πL i (T i (R x)) ∧ ContDiffAt ℝ 1 (p i) (R x)) ∧
    ∃ g : P → Pᗮ, ContDiffOn ℝ 1 g (H '' U) ∧
      (σ ∘ R) '' U = (fun y : P => a + (y : E) + (g y : E)) '' (H '' U) ∧
      (∀ x ∈ U, g (H x) = Pᗮ.orthogonalProjectionOnto (σ (R x) - a)) ∧
      (∀ x ∈ A, ‖g (H x)‖ ≤ (δ₀ : ℝ) * r) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
      InjOn (σ ∘ R) U ∧ IsOpen (H '' U) ∧
      LipschitzOnWith c (fun x => H x - x) U ∧
      (∀ (q : P) (t : ℝ), 0 ≤ t → closedBall q t ⊆ U →
        closedBall q ((1 - (c : ℝ)) * t - (δ₀ : ℝ) * r) ⊆ H '' U) ∧
      ∀ w : P × Pᗮ, σ' w = B (σ (τ w) - a) := by
  classical
  let πL : ι → E → E := fun i z => (EuclideanGeometry.orthogonalProjection (L i) z : E)
  let p : ι → E → E := fun i z => (T i).symm (πL i (T i z))
  let ell : ι → E → E := fun i z => center i + (Amap i).symm (πL i (Amap i (z - center i)))
  let D : ι → E →L[ℝ] E := fun i =>
    (Amap i).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((L i).direction.starProjection.comp
        (Amap i).toContinuousLinearEquiv.toContinuousLinearMap)
  let R : P → E := fun x => a + (x : E) + (u x : E)
  let δ₀ : ℝ≥0 := ε₀ + Real.toNNReal (3 * η / (1 - η))
  let δ₁ : ℝ≥0 := ε₁ + Real.toNNReal (2 * η / (1 - η))
  have hden : 0 < 1 - η := by linarith
  have hratio₀ : 0 ≤ 3 * η / (1 - η) := div_nonneg (by positivity) hden.le
  have hratio₁ : 0 ≤ 2 * η / (1 - η) := div_nonneg (by positivity) hden.le
  have hδ₀ : (δ₀ : ℝ) = (ε₀ : ℝ) + 3 * η / (1 - η) := by
    simp only [δ₀, NNReal.coe_add, Real.coe_toNNReal _ hratio₀]
  have hδ₁ : (δ₁ : ℝ) = (ε₁ : ℝ) + 2 * η / (1 - η) := by
    simp only [δ₁, NNReal.coe_add, Real.coe_toNNReal _ hratio₁]
  have hc' : 2 * δ₁ + 2 * M * δ₀ < 1 := by
    have hcReal : ((2 * δ₁ + 2 * M * δ₀ : ℝ≥0) : ℝ) < 1 := by
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, hδ₀, hδ₁] using hc
    exact_mod_cast hcReal
  have hlocal (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I)
      (ha : R x ∈ tsupport (φ i)) :
      πL i (T i (R x)) ∈ (T i).target ∧ p i (R x) ∈ ball (center i) (4 * r) ∧
        T i (p i (R x)) = πL i (T i (R x)) ∧ ContDiffAt ℝ 1 (p i) (R x) ∧
        fderiv ℝ (p i) (R x) =
          (fderiv ℝ (T i).symm (πL i (T i (R x)))).comp
            ((L i).direction.starProjection.comp (fderiv ℝ (T i) (R x))) ∧
        ‖p i (R x) - ell i (R x)‖ ≤ (3 * η / (1 - η)) * r ∧
        ‖fderiv ℝ (p i) (R x) - D i‖ ≤ 2 * η / (1 - η) := by
    exact (T i).conjugated_affineProjection_bounds_of_fderiv_sub_isometry_le
      (Amap i) (L i) hr hη₀ hη (hsource i hi) (hanchor i hi) (hD i hi)
      (hoffset i hi) (R x) (hactive x hx i hi ha)
  have hp (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I)
      (ha : R x ∈ tsupport (φ i)) : ContDiffAt ℝ 1 (p i) (R x) :=
    (hlocal x hx i hi ha).2.2.2.1
  have hvalue (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I)
      (ha : R x ∈ tsupport (φ i)) :
      ‖p i (R x) - (a + (x : E))‖ ≤ (δ₀ : ℝ) * r := by
    have he : ‖ell i (R x) - (a + (x : E))‖ ≤ (ε₀ : ℝ) * r :=
      hplaneValue x hx i hi ha
    calc
      _ ≤ ‖p i (R x) - ell i (R x)‖ + ‖ell i (R x) - (a + (x : E))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (3 * η / (1 - η)) * r + (ε₀ : ℝ) * r :=
        add_le_add (hlocal x hx i hi ha).2.2.2.2.2.1 he
      _ = (δ₀ : ℝ) * r := by rw [hδ₀]; ring
  have hderiv (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I)
      (ha : R x ∈ tsupport (φ i)) :
      ‖fderiv ℝ (p i) (R x) - P.starProjection‖ ≤ (δ₁ : ℝ) := by
    have he : ‖D i - P.starProjection‖ ≤ (ε₁ : ℝ) := hplaneDeriv x hx i hi ha
    calc
      _ ≤ ‖fderiv ℝ (p i) (R x) - D i‖ + ‖D i - P.starProjection‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * η / (1 - η) + (ε₁ : ℝ) :=
        add_le_add (hlocal x hx i hi ha).2.2.2.2.2.2 he
      _ = (δ₁ : ℝ) := by rw [hδ₁]; ring
  refine ⟨?_, ?_⟩
  · intro x hx i hi ha
    obtain ⟨ht, hb, he, hreg, _hchain, _hvalue, _hderiv⟩ := hlocal x hx i hi ha
    exact ⟨ht, hb, he, hreg⟩
  · exact P.exists_contDiffOn_graph_weighted_image_of_projection_bounds
      a I φ p hr hU hUc hAU hu hu1 hc' hφ hp hweight hsum hcut hvalue hderiv hcover

end Submodule
