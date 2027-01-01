/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# A weak gradient assembled from genuine local identities

Smooth partitions of unity assemble the actual local weak identity for the
same functions and gradient. A single available ball at each point suffices;
there is no assumption about every ball or the desired global identity.
This is a dependency for pasting the face-pyramid pieces off their exceptional
intersections, not a completed cube-filling theorem.

## Attribution and license of the adapted proof

The two private support lemmas and the partition-of-unity proof are adapted
from DifferentialGeometry, `External/DeGiorgi/SobolevChainRule.lean`, private
`HasWeakPartialDeriv'_of_local` and its support helpers, pinned revision
`10ddf1ae376ca4679fbeca5631e37de9f1a32342`. They retain the Apache-2.0 license;
the project-header notice does not replace or restrict that license. Copies
are preserved in `LICENSES/DifferentialGeometry-Apache-2.0.txt`,
`LICENSES/DifferentialGeometry-NOTICE.txt` (Copyright 2026 The
DifferentialGeometry contributors), and the vendored DeGiorgi license in
`LICENSES/DeGiorgi-Apache-2.0.txt` (Copyright 2026 Scott Armstrong and Julia
Kempe). The original DeGiorgi source is `github.com/scottnarmstrong/DeGiorgi`,
revision `4c1b307`, as recorded by the pinned vendoring modifications file.
The upstream file also records modifications
on 2026-04-28 (namespace imports) and 2026-05-16 (style cleanup).
Modified here on 2026-10-28: actual local-ball existence replaces the premise
for every interior ball; the unused smoothness parameter is removed; the
result is public and yields a same-gradient H1 witness as a corollary.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal Manifold

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem setIntegral_eq_of_tsupport_subset
    {Ω Ω' : Set E} (hΩ'_sub : Ω' ⊆ Ω)
    {φ : E → ℝ} (hφ_supp : tsupport φ ⊆ Ω')
    {f : E → ℝ} :
    ∫ x in Ω, f x * φ x = ∫ x in Ω', f x * φ x := by
  have h1 : ∀ x, x ∉ Ω' → f x * φ x = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ_supp h))]
  have h2 : ∀ x, x ∉ Ω → f x * φ x = 0 :=
    fun x hx => h1 x (fun h => hx (hΩ'_sub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
      setIntegral_eq_integral_of_forall_compl_eq_zero h2]

private theorem setIntegral_fderiv_eq_of_tsupport_subset
    {Ω Ω' : Set E} (hΩ'_sub : Ω' ⊆ Ω)
    {φ : E → ℝ} (hφ_supp : tsupport φ ⊆ Ω')
    {f : E → ℝ} (i : Fin d) :
    ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    ∫ x in Ω', f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
  have h1 : ∀ x, x ∉ Ω' → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    have hx_notin : x ∉ tsupport φ := fun h => hx (hφ_supp h)
    have hφ_eq : φ =ᶠ[𝓝 x] 0 :=
      (isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem hx_notin |>.mono
        (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    rw [Filter.EventuallyEq.fderiv_eq hφ_eq]; simp
  have h2 : ∀ x, x ∉ Ω → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 :=
    fun x hx => h1 x (fun h => hx (hΩ'_sub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
      setIntegral_eq_integral_of_forall_compl_eq_zero h2]

/-- Local weak identities on one neighborhood of each point imply the
same weak identity on the whole domain, by an actual finite test decomposition. -/
theorem HasWeakPartialDeriv.of_local_balls
    {Ω : Set E}
    {i : Fin d} {g f : E → ℝ}
    (hf_loc : LocallyIntegrable f (volume.restrict Ω))
    (hg_loc : LocallyIntegrable g (volume.restrict Ω))
    (hloc : ∀ x₀ ∈ Ω, ∃ r > 0, Metric.ball x₀ r ⊆ Ω ∧
      HasWeakPartialDeriv (d := d) i g f (Metric.ball x₀ r)) :
    HasWeakPartialDeriv (d := d) i g f Ω := by
  intro φ hφ hφ_cs hφ_supp
  set K := tsupport φ
  have hK_compact : IsCompact K := hφ_cs
  have hK_closed : IsClosed K := isClosed_tsupport φ
  -- For each x ∈ K ⊆ Ω, pick a ball in Ω
  have hR : ∀ (x : K), ∃ r, 0 < r ∧ Metric.ball (x : E) r ⊆ Ω ∧
      HasWeakPartialDeriv (d := d) i g f (Metric.ball (x : E) r) := by
    intro ⟨x, hx⟩
    exact hloc x (hφ_supp hx)
  set U : K → Set E := fun x => Metric.ball (x : E) (hR x).choose
  have hU_pos : ∀ x : K, 0 < (hR x).choose := fun x => (hR x).choose_spec.1
  have hU_sub : ∀ x : K, U x ⊆ Ω := fun x => (hR x).choose_spec.2.1
  have hcover : K ⊆ ⋃ (x : K), U x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hU_pos ⟨x, hx⟩)⟩
  -- Smooth partition of unity subordinate to {U x}
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK_closed
    U (fun _ => isOpen_ball) hcover
  have hρ_fin_supp : ∀ x, (support (fun k => (ρ k : E → ℝ) x)).Finite :=
    fun x => ρ.locallyFinite.point_finite x
  have hρ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ρ k : E → ℝ) :=
    fun k => contMDiff_iff_contDiff.mp (ρ k).contMDiff
  -- ψ_k := ρ_k * φ is smooth, compactly supported, with tsupport ⊆ ball_k
  have hψ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fun x => (ρ k : E → ℝ) x * φ x) :=
    fun k => (hρ_smooth k).mul hφ
  have hψ_tsupp_ρ : ∀ k, tsupport (fun x => (ρ k : E → ℝ) x * φ x) ⊆ tsupport (ρ k : E → ℝ) := by
    intro k; apply closure_minimal _ (isClosed_tsupport _)
    intro x hx; simp only [mem_support] at hx
    exact subset_tsupport _ (left_ne_zero_of_mul hx)
  have hψ_supp_ball : ∀ k, tsupport (fun x => (ρ k : E → ℝ) x * φ x) ⊆ U k :=
    fun k => (hψ_tsupp_ρ k).trans (hρ_sub k)
  have hψ_cs : ∀ k, HasCompactSupport (fun x => (ρ k : E → ℝ) x * φ x) := by
    intro k
    apply IsCompact.of_isClosed_subset hK_compact (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx; simp only [mem_support] at hx
    exact subset_tsupport φ (right_ne_zero_of_mul hx)
  -- φ = Σᶠ ρ_k · φ pointwise
  have hφ_sum : ∀ x, φ x = ∑ᶠ k, (ρ k : E → ℝ) x * φ x := by
    intro x
    by_cases hx : x ∈ K
    · conv_lhs => rw [show φ x = 1 * φ x from (one_mul _).symm, ← ρ.sum_eq_one hx]
      exact finsum_mul' (fun k => (ρ k : E → ℝ) x) (φ x) (hρ_fin_supp x)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  -- For each k: IBP on ball_k, converted to Ω
  have hIBP_Ω : ∀ k : K,
      ∫ x in Ω, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x) (EuclideanSpace.single i 1) =
        -∫ x in Ω, g x * ((ρ k : E → ℝ) x * φ x) := by
    intro k
    have hIBP_ball := (hR k).choose_spec.2.2
      (fun x => (ρ k : E → ℝ) x * φ x) (hψ_smooth k) (hψ_cs k) (hψ_supp_ball k)
    rw [setIntegral_fderiv_eq_of_tsupport_subset (hU_sub k) (hψ_supp_ball k),
        setIntegral_eq_of_tsupport_subset (hU_sub k) (hψ_supp_ball k)]
    exact hIBP_ball
  -- Finite set S of active POU indices (those with support meeting K)
  have hS_fin : {k : K | (support (ρ k : E → ℝ) ∩ K).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hK_compact
  set S := hS_fin.toFinset
  -- φ = Σ_{k ∈ S} ρ_k * φ (finite sum)
  have hfinsum_eq_finset : ∀ x,
      ∑ᶠ k, (ρ k : E → ℝ) x * φ x = ∑ k ∈ S, (ρ k : E → ℝ) x * φ x := by
    intro x
    refine finsum_eq_sum_of_support_subset _ (fun k hk => ?_)
    rw [mem_support] at hk
    change k ∈ S; rw [Finite.mem_toFinset]; change (support (ρ k : E → ℝ) ∩ K).Nonempty
    by_cases hx : x ∈ K
    · exact ⟨x, mem_support.mpr (left_ne_zero_of_mul hk), hx⟩
    · exact absurd (image_eq_zero_of_notMem_tsupport hx) (right_ne_zero_of_mul hk)
  have hφ_finsum : ∀ x, φ x = ∑ k ∈ S, (ρ k : E → ℝ) x * φ x :=
    fun x => (hφ_sum x).trans (hfinsum_eq_finset x)
  -- Decompose g·φ and f·∂ᵢφ as finite sums
  have hgφ_sum : ∀ x, g x * φ x = ∑ k ∈ S, g x * ((ρ k : E → ℝ) x * φ x) := by
    intro x; conv_lhs => rw [hφ_finsum x]; rw [Finset.mul_sum]
  have hfun_eq : (fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x) =
      ∑ k ∈ S, (fun x => (ρ k : E → ℝ) x * φ x) := by
    ext x; simp [Finset.sum_apply]
  have hfderiv_sum : ∀ x,
      (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      ∑ k ∈ S, (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x) (EuclideanSpace.single i 1) := by
    intro x
    have heq : φ = fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x := funext hφ_finsum
    have hfd_sum : fderiv ℝ (fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x) x =
        ∑ k ∈ S, fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x := by
      rw [hfun_eq]; exact fderiv_sum (fun k _ => (hψ_smooth k).differentiable (by simp) x)
    conv_lhs => rw [show φ = fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x from heq]
    rw [hfd_sum, sum_apply]
  have hf_dφ_sum : ∀ x,
      f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      ∑ k ∈ S, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x) (EuclideanSpace.single i 1) := by
    intro x; rw [hfderiv_sum x, Finset.mul_sum]
  -- Assembly: ∫_Ω f·∂ᵢφ = Σ_k ∫_Ω f·∂ᵢ(ρ_k·φ) = -Σ_k ∫_Ω g·(ρ_k·φ) = -∫_Ω g·φ
  calc ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x in Ω, ∑ k ∈ S, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x)
        (EuclideanSpace.single i 1) := by
        congr 1; ext x; exact hf_dφ_sum x
    _ = ∑ k ∈ S, ∫ x in Ω, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x)
      (EuclideanSpace.single i 1) := by
        rw [integral_finsetSum S (fun k _ => by
          let ψk : E → ℝ := fun x => (ρ k : E → ℝ) x * φ x
          have hψk_cont : Continuous (fun x =>
              (fderiv ℝ ψk x) (EuclideanSpace.single i 1)) :=
            ((hψ_smooth k).continuous_fderiv (by simp)).clm_apply continuous_const
          have hψk_cs : HasCompactSupport (fun x =>
              (fderiv ℝ ψk x) (EuclideanSpace.single i 1)) :=
            (hψ_cs k).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
          simpa [ψk, smul_eq_mul] using
            hf_loc.integrable_smul_right_of_hasCompactSupport hψk_cont hψk_cs)]
    _ = ∑ k ∈ S, -(∫ x in Ω, g x * ((ρ k : E → ℝ) x * φ x)) := by
        congr 1; ext k; exact hIBP_Ω k
    _ = -(∑ k ∈ S, ∫ x in Ω, g x * ((ρ k : E → ℝ) x * φ x)) :=
        by rw [Finset.sum_neg_distrib]
    _ = -(∫ x in Ω, ∑ k ∈ S, g x * ((ρ k : E → ℝ) x * φ x)) := by
        congr 1
        rw [integral_finsetSum S (fun k _ => by
          let ψk : E → ℝ := fun x => (ρ k : E → ℝ) x * φ x
          simpa [ψk, smul_eq_mul] using
            hg_loc.integrable_smul_right_of_hasCompactSupport
              (hψ_smooth k).continuous (hψ_cs k))]
    _ = -(∫ x in Ω, g x * φ x) := by
        congr 1; congr 1; ext x; exact (hgφ_sum x).symm

/-- Construct a Sobolev witness from global L² bounds and actual local weak
gradient identities. The returned witness retains exactly the prescribed field. -/
def MemW1pWitness.of_local_weakGrad
    {Ω : Set E} {f : E → ℝ} {g : E → E}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (hloc : ∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧ HasWeakGrad g f (ball x r)) :
    MemW1pWitness 2 f Ω where
  memLp := hf
  weakGrad := g
  weakGrad_component_memLp := fun i => hg.eval_piLp i
  isWeakGrad := fun i => HasWeakPartialDeriv.of_local_balls
    (hf.locallyIntegrable (by norm_num))
    ((hg.eval_piLp i).locallyIntegrable (by norm_num)) (by
      intro x hx
      obtain ⟨r, hr, hsub, hweak⟩ := hloc x hx
      exact ⟨r, hr, hsub, hweak i⟩)

end DeGiorgi
end
