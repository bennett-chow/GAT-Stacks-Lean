/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphInverseBounds
import HarmonicMaps.Geometry.AffineDistance
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.FieldSimp
import HarmonicMaps.Analysis.WeightedMapPerturbation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An actual affine projection in two retained coordinate systems

A supplied C¹ partial diffeomorphism is close to one fixed linear isometry
on a closed four-radius ball. Its actual inverse conjugates the orthogonal
projection onto the supplied affine plane. Coverage of the projected points
is derived before invoking the inverse. The affine offset is retained, and
the comparison has an error of order `η` in both value divided by radius
and first derivative. No second derivative or finite-image mass is asserted.

Completeness below concerns the
coordinate Hilbert space used by the existing inverse-coverage theorem.
-/

noncomputable section
open Set Metric Manifold EuclideanGeometry ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem conjugated_projection_linear_error
    (A : E ≃ₗᵢ[ℝ] E) (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    (D B : E →L[ℝ] E) {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1)
    (hD : ‖D - A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η)
    (hB : ‖B - A.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
      η / (1 - η)) :
    ‖B.comp (P.starProjection.comp D) -
      A.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (P.starProjection.comp A.toContinuousLinearEquiv.toContinuousLinearMap)‖ ≤
      2 * η / (1 - η) := by
  have hpos : 0 < 1 - η := sub_pos.mpr hη
  have hratio : 0 ≤ η / (1 - η) := div_nonneg hη₀ hpos.le
  have herror (w : E) : ‖D w - A w‖ ≤ η * ‖w‖ :=
    ((D - A.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg w))
  have hupper (w : E) : ‖D w‖ ≤ (1 + η) * ‖w‖ := by
    calc
      ‖D w‖ ≤ ‖D w - A w‖ + ‖A w‖ := norm_le_norm_sub_add _ _
      _ ≤ η * ‖w‖ + ‖w‖ := by rw [A.norm_map]; exact add_le_add (herror w) le_rfl
      _ = (1 + η) * ‖w‖ := by ring
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by positivity) hpos.le)
  intro w
  change ‖B (P.starProjection (D w)) - A.symm (P.starProjection (A w))‖ ≤ _
  have hsplit : B (P.starProjection (D w)) - A.symm (P.starProjection (A w)) =
      (B (P.starProjection (D w)) - A.symm (P.starProjection (D w))) +
        A.symm (P.starProjection (D w - A w)) := by
    rw [map_sub, map_sub]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖B (P.starProjection (D w)) - A.symm (P.starProjection (D w))‖ +
        ‖A.symm (P.starProjection (D w - A w))‖ := norm_add_le _ _
    _ ≤ η / (1 - η) * ‖P.starProjection (D w)‖ + ‖D w - A w‖ := by
      apply add_le_add
      · exact ((B - A.symm.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm
          (P.starProjection (D w))).trans
          (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      · rw [A.symm.norm_map]
        exact P.norm_starProjection_apply_le _
    _ ≤ η / (1 - η) * ((1 + η) * ‖w‖) + η * ‖w‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          ((P.norm_starProjection_apply_le _).trans (hupper w)) hratio) (herror w)
    _ = (2 * η / (1 - η)) * ‖w‖ := by
      field_simp [hpos.ne']
      ring

variable [CompleteSpace E]

/-- Conjugation of the actual affine orthogonal projection has controlled value
and first derivative error on the inner ball. The same supplied affine plane,
partial diffeomorphism, anchor and isometry occur in every conclusion.

The normal offset is `orthogonalProjection L 0`. For `L = b + P` with `b ⟂ P`,
the offset premise is exactly `‖b‖ ≤ s`; no linear-plane replacement is made. -/
theorem conjugated_affineProjection_bounds_of_fderiv_sub_isometry_le
    (T : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1)
    (A : E ≃ₗᵢ[ℝ] E) (L : AffineSubspace ℝ E)
    [Nonempty L] [L.direction.HasOrthogonalProjection]
    {a : E} {s η : ℝ} (hs : 0 < s) (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hsource : closedBall a (4 * s) ⊆ T.source) (hanchor : T a = 0)
    (hD : ∀ z ∈ closedBall a (4 * s),
      ‖fderiv ℝ T z - A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η)
    (hoffset : ‖(orthogonalProjection L (0 : E) : E)‖ ≤ s) :
    let π : E → E := fun z => (orthogonalProjection L z : E)
    let p : E → E := fun z => T.symm (π (T z))
    let ell : E → E := fun z => a + A.symm (π (A (z - a)))
    ∀ z ∈ closedBall a s,
      π (T z) ∈ T.target ∧ p z ∈ ball a (4 * s) ∧ T (p z) = π (T z) ∧
      ContDiffAt ℝ 1 p z ∧
      fderiv ℝ p z = (fderiv ℝ T.symm (π (T z))).comp
        (L.direction.starProjection.comp (fderiv ℝ T z)) ∧
      ‖p z - ell z‖ ≤ (3 * η / (1 - η)) * s ∧
      ‖fderiv ℝ p z - A.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (L.direction.starProjection.comp A.toContinuousLinearEquiv.toContinuousLinearMap)‖ ≤
        2 * η / (1 - η) := by
  let π : E → E := fun z => (orthogonalProjection L z : E)
  let p : E → E := fun z => T.symm (π (T z))
  let ell : E → E := fun z => a + A.symm (π (A (z - a)))
  let b : E := orthogonalProjection L (0 : E)
  have hη1 : η < 1 := by linarith
  have hpos : 0 < 1 - η := sub_pos.mpr hη1
  have hratio : 0 ≤ η / (1 - η) := div_nonneg hη₀ hpos.le
  have hs4 : 0 ≤ 4 * s := by positivity
  have hπ (w : E) : π w = L.direction.starProjection w + b :=
    L.orthogonalProjection_eq_starProjection_add w
  have hπeq : π = fun w => L.direction.starProjection w + b := funext hπ
  have hπc : ContDiff ℝ 1 π := by
    rw [hπeq]
    exact L.direction.starProjection.contDiff.add contDiff_const
  have hπD (w : E) : fderiv ℝ π w = L.direction.starProjection := by
    rw [hπeq, fderiv_add_const, L.direction.starProjection.fderiv]
  have hπnorm (w : E) : ‖π w‖ ≤ ‖w‖ + ‖b‖ := by
    rw [hπ]
    exact (norm_add_le _ _).trans
      (add_le_add (L.direction.norm_starProjection_apply_le w) le_rfl)
  have hπsub (v w : E) : ‖π v - π w‖ ≤ ‖v - w‖ := by
    rw [hπ, hπ, add_sub_add_right_eq_sub, ← map_sub]
    exact L.direction.norm_starProjection_apply_le _
  have hTc (z : E) (hz : z ∈ T.source) : ContDiffAt ℝ 1 T z :=
    T.contMDiffOn_toFun.contDiffOn.contDiffAt (T.open_source.mem_nhds hz)
  have hTdiff (z : E) (hz : z ∈ closedBall a (4 * s)) :
      DifferentiableAt ℝ T z :=
    (T.mdifferentiableAt (by simp) (hsource hz)).differentiableAt
  have ha : a ∈ closedBall a (4 * s) := mem_closedBall_self hs4
  have haffine (z : E) (hz : z ∈ closedBall a (4 * s)) :
      ‖T z - (0 : E) - A (z - a)‖ ≤ η * ‖z - a‖ := by
    have hmean := (convex_closedBall a (4 * s)).norm_image_sub_le_of_norm_fderiv_le'
      hTdiff hD ha hz
    change ‖T z - T a - A (z - a)‖ ≤ η * ‖z - a‖ at hmean
    simpa only [hanchor] using hmean
  have hcover := T.ball_subset_image_ball_of_fderiv_sub_isometry_le A hs4
    hη₀ hη1 hsource hanchor hD
  have hinverse := T.inverse_bounds_on_image A hsource ha hanchor hη₀ hη1 hD haffine
  dsimp only
  intro z hz
  change π (T z) ∈ T.target ∧ p z ∈ ball a (4 * s) ∧ T (p z) = π (T z) ∧
    ContDiffAt ℝ 1 p z ∧
    fderiv ℝ p z = (fderiv ℝ T.symm (π (T z))).comp
      (L.direction.starProjection.comp (fderiv ℝ T z)) ∧
    ‖p z - ell z‖ ≤ (3 * η / (1 - η)) * s ∧
    ‖fderiv ℝ p z - A.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (L.direction.starProjection.comp A.toContinuousLinearEquiv.toContinuousLinearMap)‖ ≤
      2 * η / (1 - η)
  have hzs : ‖z - a‖ ≤ s := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hz4 : z ∈ closedBall a (4 * s) :=
    closedBall_subset_closedBall (by linarith) hz
  have hzsource : z ∈ T.source := hsource hz4
  have herror : ‖T z - A (z - a)‖ ≤ η * ‖z - a‖ := by
    simpa only [sub_zero] using haffine z hz4
  have hTnorm : ‖T z‖ ≤ (1 + η) * ‖z - a‖ := by
    calc
      ‖T z‖ ≤ ‖T z - A (z - a)‖ + ‖A (z - a)‖ := norm_le_norm_sub_add _ _
      _ ≤ η * ‖z - a‖ + ‖z - a‖ := by
        rw [A.norm_map]
        exact add_le_add herror le_rfl
      _ = (1 + η) * ‖z - a‖ := by ring
  have hprojected : ‖π (T z)‖ ≤ (2 + η) * s := by
    calc
      _ ≤ ‖T z‖ + ‖b‖ := hπnorm _
      _ ≤ (1 + η) * s + s := by
        apply add_le_add _ hoffset
        exact hTnorm.trans (mul_le_mul_of_nonneg_left hzs (by positivity))
      _ = (2 + η) * s := by ring
  have hprojectedball : π (T z) ∈ ball (0 : E) ((1 - η) * (4 * s)) := by
    rw [mem_ball, dist_zero_right]
    apply hprojected.trans_lt
    nlinarith
  obtain ⟨z', hz', hz'eq⟩ := hcover hprojectedball
  have hzinverse : T.symm (π (T z)) = z' := by
    rw [← hz'eq]
    exact T.symm_apply_apply (hsource (ball_subset_closedBall hz'))
  have hpball : p z ∈ ball a (4 * s) := by
    change T.symm (π (T z)) ∈ ball a (4 * s)
    rwa [hzinverse]
  have hprojectedimage : π (T z) ∈ T '' closedBall a (4 * s) :=
    ⟨z', ball_subset_closedBall hz', hz'eq⟩
  obtain ⟨htarget, _hpclosed, hBD, hBaffine⟩ := hinverse.2.2 _ hprojectedimage
  have hSc : ContDiffAt ℝ 1 T.symm (π (T z)) :=
    T.symm.contMDiffOn_toFun.contDiffOn.contDiffAt (T.open_target.mem_nhds htarget)
  have hpc : ContDiffAt ℝ 1 p z :=
    hSc.comp z (hπc.contDiffAt.comp z (hTc z hzsource))
  have hchain : fderiv ℝ p z = (fderiv ℝ T.symm (π (T z))).comp
      (L.direction.starProjection.comp (fderiv ℝ T z)) := by
    change fderiv ℝ (T.symm ∘ (π ∘ T)) z = _
    rw [fderiv_comp z (hSc.differentiableAt (by norm_num))
      ((hπc.differentiable (by norm_num) _).comp z (hTdiff z hz4)),
      fderiv_comp z (hπc.differentiable (by norm_num) _) (hTdiff z hz4), hπD]
    rfl
  refine ⟨htarget, hpball, T.apply_symm_apply htarget, hpc, hchain, ?_, ?_⟩
  · have hBaff : ‖p z - a - A.symm (π (T z))‖ ≤
        η / (1 - η) * ‖π (T z)‖ := by
      simpa only [sub_zero] using hBaffine
    have hsplit : p z - ell z = (p z - a - A.symm (π (T z))) +
        A.symm (π (T z) - π (A (z - a))) := by
      dsimp only [ell]
      rw [map_sub A.symm (π (T z)) (π (A (z - a)))]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖p z - a - A.symm (π (T z))‖ +
          ‖A.symm (π (T z) - π (A (z - a)))‖ := norm_add_le _ _
      _ ≤ η / (1 - η) * ‖π (T z)‖ + η * ‖z - a‖ := by
        apply add_le_add hBaff
        rw [A.symm.norm_map]
        exact (hπsub _ _).trans herror
      _ ≤ η / (1 - η) * ((2 + η) * s) + η * s :=
        add_le_add (mul_le_mul_of_nonneg_left hprojected hratio)
          (mul_le_mul_of_nonneg_left hzs hη₀)
      _ = (3 * η / (1 - η)) * s := by
        field_simp [hpos.ne']
        ring
  · rw [hchain]
    exact conjugated_projection_linear_error A L.direction
      (fderiv ℝ T z) (fderiv ℝ T.symm (π (T z))) hη₀ hη1 (hD z hz4) hBD

end PartialDiffeomorph
end

noncomputable section
open Set Metric Manifold EuclideanGeometry ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Finite weighted stability of actual inverse-conjugated affine projections.
Each chart has its own anchor, isometry and affine plane. The four-radius source
buffer derives inverse coverage of the projected points on every active closed
support. The same weights define both updates, and their first-derivative budget
is the only cutoff constant in the comparison. -/
theorem weighted_conjugated_affineProjection_bounds {ι : Type*} (I : Finset ι)
    (T : ι → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1)
    (A : ι → E ≃ₗᵢ[ℝ] E) (L : ι → AffineSubspace ℝ E)
    [∀ i, Nonempty (L i)] [∀ i, (L i).direction.HasOrthogonalProjection]
    (c : ι → E) (φ : ι → E → ℝ) (x : E) {s η M : ℝ}
    (hs : 0 < s) (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hsource : ∀ i ∈ I, closedBall (c i) (4 * s) ⊆ (T i).source)
    (hanchor : ∀ i ∈ I, T i (c i) = 0)
    (hD : ∀ i ∈ I, ∀ z ∈ closedBall (c i) (4 * s),
      ‖fderiv ℝ (T i) z - (A i).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η)
    (hoffset : ∀ i ∈ I, ‖(orthogonalProjection (L i) (0 : E) : E)‖ ≤ s)
    (hactive : ∀ i ∈ I, x ∈ tsupport (φ i) → x ∈ closedBall (c i) s)
    (hφ : ∀ i ∈ I, ContDiffAt ℝ 1 (φ i) x)
    (hweight : ∀ i ∈ I, 0 ≤ φ i x) (hsum : ∑ i ∈ I, φ i x ≤ 1)
    (hcut : ∑ i ∈ I, ‖fderiv ℝ (φ i) x‖ ≤ M / s) :
    let π : ι → E → E := fun i z => (orthogonalProjection (L i) z : E)
    let p : ι → E → E := fun i z => (T i).symm (π i (T i z))
    let ell : ι → E → E := fun i z => c i + (A i).symm (π i (A i (z - c i)))
    let σ : E → E := fun z => z + ∑ i ∈ I, φ i z • (p i z - z)
    let σ₀ : E → E := fun z => z + ∑ i ∈ I, φ i z • (ell i z - z)
    (∀ i ∈ I, x ∈ tsupport (φ i) →
      π i (T i x) ∈ (T i).target ∧ p i x ∈ ball (c i) (4 * s) ∧
        T i (p i x) = π i (T i x)) ∧
    ContDiffAt ℝ 1 σ x ∧ ContDiffAt ℝ 1 σ₀ x ∧
      ‖σ x - σ₀ x‖ ≤ (3 * η / (1 - η)) * s ∧
      ‖fderiv ℝ σ x - fderiv ℝ σ₀ x‖ ≤ (2 + 3 * M) * η / (1 - η) := by
  let π : ι → E → E := fun i z => (orthogonalProjection (L i) z : E)
  let p : ι → E → E := fun i z => (T i).symm (π i (T i z))
  let ell : ι → E → E := fun i z => c i + (A i).symm (π i (A i (z - c i)))
  let B : ι → E →L[ℝ] E := fun i =>
    (A i).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((L i).direction.starProjection.comp (A i).toContinuousLinearEquiv.toContinuousLinearMap)
  let o : ι → E := fun i => (orthogonalProjection (L i) (0 : E) : E)
  have hell_eq (i : ι) :
      ell i = fun z => B i z + (c i + (A i).symm (o i) - B i (c i)) := by
    funext z
    change c i + (A i).symm (π i (A i (z - c i))) = _
    rw [show π i (A i (z - c i)) =
      (L i).direction.starProjection (A i (z - c i)) + o i from
        (L i).orthogonalProjection_eq_starProjection_add _]
    change c i + (A i).symm ((L i).direction.starProjection (A i (z - c i)) + o i) =
      (A i).symm ((L i).direction.starProjection (A i z)) +
        (c i + (A i).symm (o i) - (A i).symm ((L i).direction.starProjection (A i (c i))))
    simp only [map_add, map_sub]
    abel
  have hellc (i : ι) : ContDiffAt ℝ 1 (ell i) x := by
    rw [hell_eq]
    exact ((B i).contDiff.add contDiff_const).contDiffAt
  have hellD (i : ι) : fderiv ℝ (ell i) x = B i := by
    rw [hell_eq, fderiv_add_const, (B i).fderiv]
  have hlocal (i : ι) (hi : i ∈ I) (hx : x ∈ tsupport (φ i)) :
      π i (T i x) ∈ (T i).target ∧ p i x ∈ ball (c i) (4 * s) ∧
      T i (p i x) = π i (T i x) ∧ ContDiffAt ℝ 1 (p i) x ∧
      ‖p i x - ell i x‖ ≤ (3 * η / (1 - η)) * s ∧
      ‖fderiv ℝ (p i) x - B i‖ ≤ 2 * η / (1 - η) := by
    obtain ⟨ht, hp, he, hc, _hchain, hv, hd⟩ :=
      (T i).conjugated_affineProjection_bounds_of_fderiv_sub_isometry_le
        (A i) (L i) hs hη₀ hη (hsource i hi) (hanchor i hi) (hD i hi)
        (hoffset i hi) x (hactive i hi hx)
    exact ⟨ht, hp, he, hc, hv, hd⟩
  have hpos : 0 < 1 - η := by linarith
  obtain ⟨hσ, hσ₀, hv, hd⟩ := weighted_map_perturbation_bounds I φ p ell x hs
    (a := 3 * η / (1 - η)) (b := 2 * η / (1 - η))
    (div_nonneg (by positivity) hpos.le) (div_nonneg (by positivity) hpos.le)
    hφ hweight hsum hcut
    (fun i hi hx => (hlocal i hi hx).2.2.2.1)
    (fun i _hi _hx => hellc i)
    (fun i hi hx => (hlocal i hi hx).2.2.2.2.1)
    (fun i hi hx => by rw [hellD]; exact (hlocal i hi hx).2.2.2.2.2)
  dsimp only
  refine ⟨?_, hσ, hσ₀, hv, hd.trans_eq ?_⟩
  · intro i hi hx
    exact ⟨(hlocal i hi hx).1, (hlocal i hi hx).2.1, (hlocal i hi hx).2.2.1⟩
  · ring

end PartialDiffeomorph
end
