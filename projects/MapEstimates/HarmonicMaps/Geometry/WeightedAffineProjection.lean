/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffinePlaneComparison
import HarmonicMaps.Analysis.WeightedAffineMaps
import HarmonicMaps.Geometry.AffineDistance
import HarmonicMaps.Analysis.InnerProductSpace.WeightedProjectionImage
import HarmonicMaps.Analysis.InnerProductSpace.WeightedProjectionImageNormal
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.Algebra.Support
import Mathlib.LinearAlgebra.AffineSpace.Restrict

/-! # Weighted affine projections and quadratic bounds on a graph tangent

The C2 comparison uses clipped affine-plane Hausdorff bounds. The retained
first-order graph comparison keeps the actual anchors and transported planes.
Their perpendicular residuals give the quadratic horizontal error, while the
actual old graph supplies its tangent range and normal slope. Closed-active
supports suffice; a full-coverage identity is not required.

Source: Chow--Jiang--Naber, Chapter6, e:reifenberg:weighted_derivative_split
and p:reifenberg:intrinsic_graph_tangent_volume, working revision V194.
This does not construct a coherent recursive family or integrated mass.
-/

open Set Metric EuclideanGeometry ContinuousLinearMap
noncomputable section
namespace AffineSubspace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth finite partition interpolating actual affine projections inherits
scale-invariant C² bounds from clipped-plane comparisons. -/
theorem sum_smul_orthogonalProjection_bounds
    (P : AffineSubspace ℝ E) (Q : ι → AffineSubspace ℝ E)
    [Nonempty P] [P.direction.HasOrthogonalProjection]
    [∀ i, Nonempty (Q i)] [∀ i, (Q i).direction.HasOrthogonalProjection]
    (s : Finset ι) (φ : ι → E → ℝ)
    (hφ : ∀ i ∈ s, ContDiff ℝ 2 (φ i))
    {x a z : E} {r R ε M₁ M₂ : ℝ}
    (hr : 0 < r) (hR : 4 * r ≤ R) (hε : 0 ≤ ε)
    (ha : a ∈ (P : Set E) ∩ ball x (2 * r))
    (hQ : ∀ i ∈ s, ((Q i : Set E) ∩ ball x (R / 2)).Nonempty)
    (hH : ∀ i ∈ s, hausdorffEDist ((P : Set E) ∩ ball x R)
      ((Q i : Set E) ∩ ball x R) ≤ ENNReal.ofReal (ε * r))
    (hz : z ∈ ball x r) (hsum : ∀ᶠ y in nhds z, ∑ i ∈ s, φ i y = 1)
    (hweight : ∑ i ∈ s, |φ i z| ≤ 1)
    (hcut₁ : r * ∑ i ∈ s, ‖fderiv ℝ (φ i) z‖ ≤ M₁)
    (hcut₂ : r ^ 2 * ∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (φ i)) z‖ ≤ M₂) :
    let π : E → E := fun y => ∑ i ∈ s, φ i y • (orthogonalProjection (Q i) y : E)
    ContDiff ℝ 2 π ∧
      ‖π z - (orthogonalProjection P z : E)‖ ≤ 4 * ε * r ∧
      ‖fderiv ℝ π z - P.direction.starProjection‖ ≤ (1 + M₁) * (4 * ε) ∧
      r * ‖fderiv ℝ (fderiv ℝ π) z‖ ≤ (2 * M₁ + M₂) * (4 * ε) := by
  have hR0 : 0 < R := by linarith
  have haR : a ∈ (P : Set E) ∩ ball x (R / 2) :=
    ⟨ha.1, ball_subset_ball (by linarith) ha.2⟩
  have hratio : 4 * (ε * r) / R ≤ ε := by
    apply (div_le_iff₀ hR0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hR hε]
  have hza : dist z a ≤ 3 * r := by
    have hz' : dist z x < r := hz
    have ha' : dist a x < 2 * r := ha.2
    have h := dist_triangle z x a
    rw [dist_comm x a] at h
    linarith
  let A (i : ι) := (Q i).direction.starProjection
  let b (i : ι) : E := orthogonalProjection (Q i) 0
  let p : E := orthogonalProjection P 0
  have heq (i : ι) (y : E) : (orthogonalProjection (Q i) y : E) = A i y + b i :=
    (Q i).orthogonalProjection_eq_starProjection_add y
  have hpeq (y : E) : (orthogonalProjection P y : E) = P.direction.starProjection y + p :=
    P.orthogonalProjection_eq_starProjection_add y
  have hg (i : ι) (hi : i ∈ s) : ‖A i - P.direction.starProjection‖ ≤ 4 * ε := by
    obtain ⟨v, hv⟩ := hQ i hi
    have h := P.norm_starProjection_sub_le_of_hausdorffEDist_le (Q i) hR0
      (mul_nonneg hε hr.le) haR hv (hH i hi)
    rw [norm_sub_rev] at h
    exact h.trans (hratio.trans (by linarith))
  have hoff (i : ι) (hi : i ∈ s) :
      ‖(A i - P.direction.starProjection) z + (b i - p)‖ ≤ (4 * ε) * r := by
    obtain ⟨v, hv⟩ := hQ i hi
    have h := P.dist_orthogonalProjection_le_of_hausdorffEDist_le (Q i) hR0
      (mul_nonneg hε hr.le) haR hv (hH i hi) z
    have hid : (A i - P.direction.starProjection) z + (b i - p) =
        (orthogonalProjection (Q i) z : E) - (orthogonalProjection P z : E) := by
      rw [heq, hpeq, sub_apply]
      abel
    rw [hid, ← dist_eq_norm, dist_comm]
    apply h.trans
    have hmul := mul_le_mul hratio hza (dist_nonneg (x := z) (y := a)) hε
    linarith
  have h := sum_smul_affine_approximation_bounds_at_scale s φ A b
    P.direction.starProjection p hφ z hsum (mul_nonneg (by norm_num) hε)
    hr.le hweight hcut₁ hcut₂ hg hoff
  dsimp only
  refine ⟨?_, ?_⟩
  · simp_rw [heq]
    exact ContDiff.sum fun i hi => (hφ i hi).smul ((A i).contDiff.add contDiff_const)
  · simpa only [heq, hpeq] using h

end AffineSubspace
end

open Set EuclideanGeometry ContinuousLinearMap
open scoped BigOperators Topology

noncomputable section

namespace WeightedAffineProjection

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem retained_projection_eq
    (a : E) (A : E ≃ₗᵢ[ℝ] E) (L : AffineSubspace ℝ E) [Nonempty L] (w : E) :
    let F := A.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ E a)
    a + A.symm (orthogonalProjection L (A (w - a)) : E) =
      (orthogonalProjection (L.map F.toAffineIsometry.toAffineMap) w : E) := by
  let F := A.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ E a)
  have hF : F (A (w - a)) = w := by
    change a + A.symm (A (w - a)) = w
    rw [A.symm_apply_apply]
    abel
  have hp := orthogonalProjection_map L F.toAffineIsometry (A (w - a))
  rw [show F.toAffineIsometry (A (w - a)) = w from hF] at hp
  exact hp.symm

private theorem affine_fderiv_projection_bounds [Fintype ι]
    (Q : ι → AffineSubspace ℝ E) [∀ i, Nonempty (Q i)]
    (φ : ι → E → ℝ) (H : Submodule ℝ E) (q z : E)
    {γ ε r B : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hgap : ∀ i, z ∈ tsupport (φ i) →
      ‖H.starProjection - (Q i).direction.starProjection‖ ≤ γ)
    (hoff : ∀ i, z ∈ tsupport (φ i) →
      ‖(orthogonalProjection (Q i) q : E) - q‖ ≤ γ * r)
    (hφ : ∀ i, z ∈ tsupport (φ i) → DifferentiableAt ℝ (φ i) z)
    (hnonneg : ∀ i, 0 ≤ φ i z) (hsum : ∑ i, φ i z ≤ 1)
    (hcut : r * ∑ i, ‖fderiv ℝ (φ i) z‖ ≤ B)
    (hzh : ‖H.starProjection (z - q)‖ ≤ r)
    (hzn : ‖(z - q) - H.starProjection (z - q)‖ ≤ ε * r)
    {v n : E} (hv : v ∈ H) (hn : n ∈ Hᗮ) (hnn : ‖n‖ ≤ ε * ‖v‖) :
    let σ : E → E := fun y => y + ∑ i,
      φ i y • ((orthogonalProjection (Q i) y : E) - y)
    ‖H.starProjection (fderiv ℝ σ z (v + n)) - v‖ ≤
        (γ ^ 2 + γ * ε + B * (1 + ε) * (2 * γ ^ 2 + γ * ε)) * ‖v‖ ∧
      ‖Hᗮ.starProjection (fderiv ℝ σ z (v + n))‖ ≤
        (ε + γ + γ ^ 2 * ε +
          B * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)) * ‖v‖ := by
  classical
  let σ : E → E := fun y => y + ∑ i,
    φ i y • ((orthogonalProjection (Q i) y : E) - y)
  let J := {i : ι // z ∈ tsupport (φ i)}
  let w := z - q
  let ψ (i : ι) (y : E) := φ i (q + y)
  let β (i : ι) := (orthogonalProjection (Q i) q : E) - q
  have hqw : q + w = z := by dsimp only [w]; abel
  have hβ (i : J) : β i ∈ (Q i).directionᗮ :=
    orthogonalProjection_vsub_mem_direction_orthogonal (Q i) q
  have hψD (i : ι) : fderiv ℝ (ψ i) w = fderiv ℝ (φ i) z := by
    dsimp only [ψ]
    rw [fderiv_comp_add_left, hqw]
  have hψvalue (i : ι) : ψ i w = φ i z := by simp only [ψ, hqw]
  have hψdiff (i : J) : DifferentiableAt ℝ (ψ i) w := by
    apply (differentiableAt_comp_add_left q).mpr
    simpa only [hqw] using hφ i i.property
  have hsumJ : (∑ i : J, ψ i w) = ∑ i, φ i z := by
    simp_rw [hψvalue]
    symm
    exact Finset.sum_congr_set {i | z ∈ tsupport (φ i)}
      (fun i => φ i z) (fun i : J => φ i z) (fun _ _ => rfl)
      (fun i hi => image_eq_zero_of_notMem_tsupport hi)
  have hsumAbs : (∑ i : J, |ψ i w|) ≤ 1 := by
    have hnn (i : J) : 0 ≤ ψ i w := by rw [hψvalue]; exact hnonneg i
    simp_rw [abs_of_nonneg (hnn _)]
    rw [hsumJ]
    exact hsum
  have hcutJ : r * ∑ i : J, ‖fderiv ℝ (ψ i) w‖ ≤ B := by
    simp_rw [hψD]
    have he : (∑ i : J, ‖fderiv ℝ (φ i) z‖) = ∑ i, ‖fderiv ℝ (φ i) z‖ := by
      symm
      exact Finset.sum_congr_set {i | z ∈ tsupport (φ i)}
        (fun i => ‖fderiv ℝ (φ i) z‖) (fun i : J => ‖fderiv ℝ (φ i) z‖)
        (fun _ _ => rfl)
        (fun i hi => by rw [fderiv_of_notMem_tsupport ℝ hi, norm_zero])
    rw [he]
    exact hcut
  let τ : E → E := fun y => σ (q + y) - q
  let τJ : E → E := fun y => y + ∑ i : J,
    ψ i y • ((Q i).direction.starProjection y + β i - y)
  have hres (i : ι) (y : E) :
      (orthogonalProjection (Q i) (q + y) : E) - (q + y) =
        (Q i).direction.starProjection y + β i - y := by
    rw [(Q i).orthogonalProjection_eq_starProjection_add (q + y)]
    dsimp only [β]
    rw [(Q i).orthogonalProjection_eq_starProjection_add q, map_add]
    abel
  have hτformula (y : E) : τ y = y + ∑ i,
      ψ i y • ((Q i).direction.starProjection y + β i - y) := by
    change (q + y + ∑ i,
      φ i (q + y) • ((orthogonalProjection (Q i) (q + y) : E) - (q + y))) - q = _
    simp_rw [hres]
    dsimp only [ψ]
    abel
  have hzeroA : ∀ᶠ y in nhds z, ∀ i, z ∉ tsupport (φ i) → φ i y = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : z ∈ tsupport (φ i)
    · exact Filter.Eventually.of_forall fun _ hnot => False.elim (hnot hi)
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hi] with y hy
      exact fun _ => hy
  have htr : Filter.Tendsto (fun y : E => q + y) (nhds w) (nhds z) := by
    have hc : Continuous (fun y : E => q + y) := continuous_const.add continuous_id
    have ht : Filter.Tendsto (fun y : E => q + y) (nhds w) (nhds (q + w)) :=
      hc.continuousAt.tendsto
    rwa [hqw] at ht
  have hzero : ∀ᶠ y in nhds w, ∀ i, z ∉ tsupport (φ i) → ψ i y = 0 :=
    htr.eventually hzeroA
  have hτ : τ =ᶠ[nhds w] τJ := by
    filter_upwards [hzero] with y hy
    rw [hτformula]
    congr 1
    exact Finset.sum_congr_set {i | z ∈ tsupport (φ i)}
      (fun i => ψ i y • ((Q i).direction.starProjection y + β i - y))
      (fun i : J => ψ i y • ((Q i).direction.starProjection y + β i - y))
      (fun _ _ => rfl) (fun i hi => by rw [hy i hi, zero_smul])
  have hτD : fderiv ℝ τ w = fderiv ℝ σ z := by
    dsimp only [τ]
    rw [fderiv_sub_const, fderiv_comp_add_left, hqw]
  have hD : fderiv ℝ σ z = fderiv ℝ τJ w := hτD.symm.trans hτ.fderiv_eq
  change _ ∧ _
  rw [hD]
  constructor
  · exact H.norm_starProjection_fderiv_weighted_image_sub_le_uniform
      (fun i : J => (Q i).direction) Finset.univ (fun i : J => ψ i) (fun i : J => β i)
      hγ hε (fun i _ => hβ i) (fun i _ => hgap i i.property)
      (fun i _ => hoff i i.property) (fun i _ => hψdiff i) hsumAbs hcutJ
      hzh hzn hv hn hnn
  · exact H.norm_starProjection_orthogonal_fderiv_weighted_image_le_uniform
      (fun i : J => (Q i).direction) Finset.univ (fun i : J => ψ i) (fun i : J => β i)
      hγ hε (fun i _ => hgap i i.property) (fun i _ => hoff i i.property)
      (fun i _ => hψdiff i) (fun i _ => by rw [hψvalue]; exact hnonneg i)
      (by rw [hsumJ]; exact hsum) hcutJ hzh hzn hv hn hnn

/-- The literal retained affine update has quadratic horizontal and linear
normal derivative bounds on the actual tangent plane of the old graph.
The graph height and slope use the same `ε`, and the cutoff derivative budget
uses the same radius as the affine-offset bound. No full-coverage identity is
assumed; inactive terms remain in the finite map and disappear only as germs. -/
theorem retained_affine_graph_fderiv_projection_bounds
    (J : Finset ι) (a : ι → E) (A : ι → E ≃ₗᵢ[ℝ] E)
    (L : ι → AffineSubspace ℝ E) [∀ i, Nonempty (L i)] (ψ : ι → E → ℝ)
    (H : Submodule ℝ E) (q : E) (u : H → Hᗮ) (h : H)
    (hu : DifferentiableAt ℝ u h) {z : E} (hz : z = q + (h : E) + (u h : E))
    {γ ε r B : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hgap : ∀ i ∈ J, z ∈ tsupport (ψ i) →
      let F := (A i).symm.toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.constVAdd ℝ E (a i))
      ‖H.starProjection - ((L i).map F.toAffineIsometry.toAffineMap).direction.starProjection‖ ≤ γ)
    (hoff : ∀ i ∈ J, z ∈ tsupport (ψ i) →
      ‖a i + (A i).symm (orthogonalProjection (L i) (A i (q - a i)) : E) - q‖
        ≤ γ * r)
    (hψ : ∀ i ∈ J, z ∈ tsupport (ψ i) → DifferentiableAt ℝ (ψ i) z)
    (hnonneg : ∀ i ∈ J, 0 ≤ ψ i z) (hsum : ∑ i ∈ J, ψ i z ≤ 1)
    (hcut : r * ∑ i ∈ J, ‖fderiv ℝ (ψ i) z‖ ≤ B)
    (hh : ‖h‖ ≤ r) (hu₀ : ‖u h‖ ≤ ε * r) (hu₁ : ‖fderiv ℝ u h‖ ≤ ε) :
    let ell (i : ι) (w : E) :=
      a i + (A i).symm (orthogonalProjection (L i) (A i (w - a i)) : E)
    let σ₀ : E → E := fun w => w + ∑ i ∈ J, ψ i w • (ell i w - w)
    let T := LinearMap.range
      (fderiv ℝ (fun p : H => q + (p : E) + (u p : E)) h).toLinearMap
    let c := γ ^ 2 + γ * ε + B * (1 + ε) * (2 * γ ^ 2 + γ * ε)
    let η := ε + γ + γ ^ 2 * ε + B * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
    0 ≤ c ∧ ∀ v : T,
      ‖H.starProjection (fderiv ℝ σ₀ z v - (v : E))‖ ≤ c * ‖H.starProjection v‖ ∧
      ‖Hᗮ.starProjection (v : E)‖ ≤ ε * ‖H.starProjection v‖ ∧
      ‖Hᗮ.starProjection (fderiv ℝ σ₀ z v)‖ ≤ η * ‖H.starProjection v‖ := by
  classical
  let F (i : ι) := (A i).symm.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ E (a i))
  let Q (i : ι) := (L i).map (F i).toAffineIsometry.toAffineMap
  let ell (i : ι) (w : E) :=
    a i + (A i).symm (orthogonalProjection (L i) (A i (w - a i)) : E)
  let σ₀ : E → E := fun w => w + ∑ i ∈ J, ψ i w • (ell i w - w)
  let R : H → E := fun p => q + (p : E) + (u p : E)
  let T := LinearMap.range (fderiv ℝ R h).toLinearMap
  let c := γ ^ 2 + γ * ε + B * (1 + ε) * (2 * γ ^ 2 + γ * ε)
  let η := ε + γ + γ ^ 2 * ε + B * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
  change 0 ≤ c ∧ ∀ v : T, _
  have hell (i : ι) (w : E) : ell i w = (orthogonalProjection (Q i) w : E) :=
    retained_projection_eq (a i) (A i) (L i) w
  have hr : 0 ≤ r := (norm_nonneg h).trans hh
  have hB : 0 ≤ B := (mul_nonneg hr
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans hcut
  refine ⟨by dsimp only [c]; positivity, ?_⟩
  have hzh : H.starProjection (z - q) = (h : E) := by
    rw [hz, show q + (h : E) + (u h : E) - q = (h : E) + (u h : E) by abel]
    rw [map_add, H.starProjection_mem_subspace_eq_self,
      H.starProjection_apply_eq_zero_iff.mpr (u h).property, add_zero]
  have hzn : (z - q) - H.starProjection (z - q) = (u h : E) := by
    rw [hzh, hz]
    abel
  have hRD : HasFDerivAt R (H.subtypeL + Hᗮ.subtypeL.comp (fderiv ℝ u h)) h :=
    (H.subtypeL.hasFDerivAt.const_add q).add
      (Hᗮ.subtypeL.hasFDerivAt.comp h hu.hasFDerivAt)
  have hσ : σ₀ = fun w => w + ∑ i : ↥J,
      ψ i w • ((orthogonalProjection (Q i) w : E) - w) := by
    funext w
    dsimp only [σ₀]
    simp_rw [hell]
    rw [Finset.sum_coe_sort J
      (fun i => ψ i w • ((orthogonalProjection (Q i) w : E) - w))]
  intro v
  change ‖H.starProjection (fderiv ℝ σ₀ z v - (v : E))‖ ≤
      c * ‖H.starProjection v‖ ∧
    ‖Hᗮ.starProjection (v : E)‖ ≤ ε * ‖H.starProjection v‖ ∧
    ‖Hᗮ.starProjection (fderiv ℝ σ₀ z v)‖ ≤ η * ‖H.starProjection v‖
  obtain ⟨t, ht⟩ := LinearMap.mem_range.mp v.property
  have ht' : (t : E) + (fderiv ℝ u h t : E) = (v : E) := by
    change fderiv ℝ R h t = (v : E) at ht
    rw [hRD.fderiv] at ht
    exact ht
  have hHv : H.starProjection (v : E) = (t : E) := by
    rw [← ht', map_add, H.starProjection_mem_subspace_eq_self,
      H.starProjection_apply_eq_zero_iff.mpr (fderiv ℝ u h t).property, add_zero]
  have hNv : Hᗮ.starProjection (v : E) = (fderiv ℝ u h t : E) := by
    rw [H.starProjection_orthogonal_val, hHv, ← ht']
    abel
  have hnt : ‖(fderiv ℝ u h t : E)‖ ≤ ε * ‖(t : E)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hu₁ (norm_nonneg _))
  have hb := affine_fderiv_projection_bounds (r := r) (B := B) (fun i : ↥J => Q i)
    (fun i : ↥J => ψ i) H q z hγ hε
    (fun i hi => hgap i i.property hi)
    (fun i hi => by rw [← hell]; exact hoff i i.property hi)
    (fun i hi => hψ i i.property hi)
    (fun i => hnonneg i i.property)
    (by rw [Finset.sum_coe_sort J (fun i => ψ i z)]; exact hsum)
    (by rw [Finset.sum_coe_sort J (fun i => ‖fderiv ℝ (ψ i) z‖)]; exact hcut)
    (by rw [hzh]; exact hh) (by rw [hzn]; exact hu₀)
    t.property (fderiv ℝ u h t).property hnt
  have hb' :
      ‖H.starProjection (fderiv ℝ σ₀ z v) - (t : E)‖ ≤ c * ‖(t : E)‖ ∧
      ‖Hᗮ.starProjection (fderiv ℝ σ₀ z v)‖ ≤ η * ‖(t : E)‖ := by
    simpa only [hσ, ← ht'] using hb
  refine ⟨?_, ?_, ?_⟩
  · rw [map_sub, hHv]
    exact hb'.1
  · simpa only [hNv, hHv] using hnt
  · simpa only [hHv] using hb'.2

end WeightedAffineProjection
end
