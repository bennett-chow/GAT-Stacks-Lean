/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialUniformBlowup
import RicciFlow.Analysis.Heat.Evolving.NormalRescaledInverse

/-! # A uniform near-diagonal lower bound for the actual potential kernel -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- The actual corrected density for a general potential has the quantitative
lower bound c h^(-dim/2) whenever the actual later-time distance is at most
sqrt(h). Both constants are uniform over the entire compact coefficient slab. -/
theorem NormalParametrixAtlas.potential_correctedKernel_local_positive
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) :
    ∃ h₀ > 0, ∃ c₀ > 0, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → t - s ≤ h₀ →
      ∀ x y : M, riemannianEDistOf (g t) x y ≤ ENNReal.ofReal (Real.sqrt (t - s)) →
        c₀ * (t - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤
          d.correctedKernel b q₀ g Q N a z s (t, y, x) := by
  let α : ℝ := (Module.finrank ℝ E : ℝ) / 2
  let c := Real.exp (-(1 : ℝ) / 4) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hl := d.potential_correctedKernel_normalized_gaussian_uniform b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀ (R := 1) (by norm_num) c hc
  obtain ⟨δ, hδ, hlim⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  have hδ0 : 0 < δ := hδ
  have hr0 := d.radius_pos
  refine ⟨min (δ / 2) (d.radius ^ 2 / 4), lt_min (by positivity) (by positivity),
    c / (4 * Real.pi) ^ α, div_pos hc (by positivity), ?_⟩
  intro s t has hst htz hgap x y hdist
  have hh : 0 < t - s := sub_pos.mpr hst
  have hδ' : t - s < δ := (hgap.trans (min_le_left _ _)).trans_lt (by linarith)
  have hsqrt : Real.sqrt (t - s) < d.radius := by
    have hsmall := hgap.trans (min_le_right _ _)
    nlinarith [Real.sq_sqrt hh.le, Real.sqrt_nonneg (t - s), d.radius_pos]
  have ht : t ∈ Icc a z := ⟨has.trans hst.le, htz⟩
  obtain ⟨v, hv, hev⟩ := d.exists_rescaled_normal_vector b g hJ₀ hg (hKJ ht) hh hsqrt x y hdist
  have hdiff : t - (t - s) = s := by ring
  have h := hlim ⟨hh, hδ'⟩ t ht (by simpa only [hdiff] using has) x v
    (by simpa only [one_pow] using hv)
  rw [hdiff, hev] at h
  have he : Real.exp (-(1 : ℝ) / 4) ≤ Real.exp (-(g t).inner x v v / 4) :=
    Real.exp_le_exp.mpr (by linarith)
  have hlow : c ≤ (4 * Real.pi * (t - s)) ^ α *
      d.correctedKernel b q₀ g Q N a z s (t, y, x) := by
    have hd := (abs_lt.mp h).2
    dsimp only [c] at hd ⊢
    linarith
  have hscale : 0 < (4 * Real.pi * (t - s)) ^ α := by positivity
  have hdivide : c / (4 * Real.pi * (t - s)) ^ α ≤
      d.correctedKernel b q₀ g Q N a z s (t, y, x) :=
    (div_le_iff₀ hscale).mpr (by rw [mul_comm]; exact hlow)
  calc
    c / (4 * Real.pi) ^ α * (t - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
        c / (4 * Real.pi * (t - s)) ^ α := by
      have hneg : -(Module.finrank ℝ E : ℝ) / 2 = -α := by dsimp [α]; ring
      rw [hneg, Real.rpow_neg hh.le, Real.mul_rpow (by positivity) hh.le]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := hdivide

end HeatParametrix
