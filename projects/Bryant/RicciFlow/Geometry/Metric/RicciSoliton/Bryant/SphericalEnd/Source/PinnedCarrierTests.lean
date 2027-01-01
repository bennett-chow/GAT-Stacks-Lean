/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedParameterLaplacian
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedCappedModel

/-! # Uniform cutoff-test bounds for moving cylindrical placements -/
noncomputable section
open Set Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Metric.Family
open scoped Topology Manifold ContDiff RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd
private abbrev Params := (Euc 4 →L[ℝ] ℝ) × ℝ × ℝ × ℝ × ℝ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private def placedTest {B : ℝ} (P : RoundNormingProfiles B)
    (χ : M → ℝ) (X : M → Euc 4) (z : M → ℝ) (a : Params) (p : M) : ℝ :=
  χ p * (a.2.1 * P.angular (a.1 (X p)) + a.2.2.1 * P.height (a.2.2.2.1 * z p + a.2.2.2.2))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private theorem placedTest_smooth {B : ℝ} (P : RoundNormingProfiles B) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (X : M → Euc 4) (hX : ContMDiff I 𝓘(ℝ, Euc 4) ∞ X)
    (z : M → ℝ) (hz : ContMDiff I 𝓘(ℝ) ∞ z) :
    ContMDiff (𝓘(ℝ, Params).prod I) 𝓘(ℝ) ∞ (Function.uncurry (placedTest P χ X z)) := by
  let J := (𝓘(ℝ, Params).prod I)
  have hc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (b : Params → F)
      (hb : ContDiff ℝ ∞ b) : ContMDiff J 𝓘(ℝ, F) ∞ (fun q : Params × M => b q.1) :=
    hb.contMDiff.comp contMDiff_fst
  have h₁ := hc (F := Euc 4 →L[ℝ] ℝ) Prod.fst contDiff_fst
  have h₂ := hc (fun a => a.2.1) (by fun_prop)
  have h₃ := hc (fun a => a.2.2.1) (by fun_prop)
  have h₄ := hc (fun a => a.2.2.2.1) (by fun_prop)
  have h₅ := hc (fun a => a.2.2.2.2) (by fun_prop)
  exact (hχ.comp contMDiff_snd).mul
    ((h₂.mul (P.smooth_angular.contMDiff.comp (h₁.clm_apply (hX.comp contMDiff_snd)))).add
      (h₃.mul (P.smooth_height.contMDiff.comp ((h₄.mul (hz.comp contMDiff_snd)).add h₅))))

/-- On a compact time slab and a fixed compactly supported smooth cutoff,
one Laplacian bound works for all moving model tests. Only the relative
cylinder motion on the cutoff's support is used. Its axial translation
and the height center of the test are completely unrestricted. -/
theorem exists_uniform_roundPlacementTest_bound {B : ℝ} (P : RoundNormingProfiles B)
    (hB : 0 ≤ B) (g : ℝ → SmoothRiemannianMetric I M) {J T : Set ℝ}
    (hJ : IsOpen J) (hg : LocallySmoothOn g J) (hT : IsCompact T) (hTJ : T ⊆ J)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (X : M → Euc 4) (hX : ContMDiff I 𝓘(ℝ, Euc 4) ∞ X)
    (z : M → ℝ) (hz : ContMDiff I 𝓘(ℝ) ∞ z) (Rmax : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r c₁ c₂ m : ℝ) (ξ : RoundLink) (f : M → RoundCylinder),
      |c₁*r| ≤ Rmax → |c₂| ≤ 1 →
      (∃ (A : Euc 4 →ₗᵢ[ℝ] Euc 4) (ε d : ℝ), |ε| ≤ 1 ∧
        ∀ y ∈ tsupport χ, A (X y) = ((f y).1 : Euc 4) ∧ (f y).2 = ε*z y+d) →
      let F := fun y => χ y * roundPlacementTest P.angular P.height r c₁ c₂ m ξ (f y)
      ContMDiff I 𝓘(ℝ) ∞ F ∧ ∀ t ∈ T, ∀ y, |laplacian (LeviCivita (g t)) (g t) F y| ≤ L := by
  obtain ⟨Z,hZ⟩ := hχc.exists_bound_of_continuousOn hz.continuous.continuousOn
  let W := max Z 0
  let C := 2*B+W
  let K : Set Params := Metric.closedBall 0 1 ×ˢ (Icc (-Rmax) Rmax ×ˢ
    (Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-C) C)))
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hs := placedTest_smooth P χ hχ X hX z hz
  obtain ⟨L,hL,hbound⟩ := exists_uniform_abs_laplacian_bound_parametric_test g hJ hg hT hTJ
    (placedTest P χ X z) hs hK hχc (fun _ _ => tsupport_mul_subset_left)
  refine ⟨L,hL,fun r c₁ c₂ m ξ f hr hc ⟨A,ε,d,hε,hpose⟩ => ?_⟩
  let v := (innerSL ℝ (ξ : Euc 4)).comp A.toContinuousLinearMap
  have hv : ‖v‖ ≤ 1 := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    simp [innerSL_apply_norm,norm_eq_of_mem_sphere]
  obtain ⟨c,hc₀,hco⟩ := P.clip_offset hB (le_max_right Z 0) (d-m)
  let a : Params := (v,c₁*r,c₂,ε,c)
  have ha : a ∈ K := ⟨by simpa [Metric.mem_closedBall,dist_eq_norm] using hv,
    abs_le.mp hr,abs_le.mp hc,abs_le.mp hε,abs_le.mp hc₀⟩
  have heq : (fun y => χ y * roundPlacementTest P.angular P.height r c₁ c₂ m ξ (f y)) =
      placedTest P χ X z a := by
    funext y
    by_cases hy : y ∈ tsupport χ
    · obtain ⟨hx,hz₀⟩ := hpose y hy
      have hzy : |ε*z y| ≤ W := by
        rw [abs_mul]
        have hb := mul_le_mul hε ((hZ y hy).trans (le_max_left Z 0)) (abs_nonneg (z y)) zero_le_one
        exact hb.trans_eq (one_mul _)
      change χ y * (c₁*r*P.angular _ + c₂*P.height ((f y).2-m)) =
        χ y * (c₁*r*P.angular (v (X y)) + c₂*P.height (ε*z y+c))
      rw [hz₀,show ε*z y+d-m = ε*z y+(d-m) by ring,← hco _ hzy]
      change _ = χ y * (c₁*r*P.angular ⟪(ξ : Euc 4),A (X y)⟫ + _)
      rw [hx]
    · rw [image_eq_zero_of_notMem_tsupport hy]
      simp [placedTest,image_eq_zero_of_notMem_tsupport hy]
  dsimp only
  rw [heq]
  exact ⟨hs.comp (contMDiff_const.prodMk contMDiff_id),fun t ht => hbound t ht a ha⟩

end BryantBlueprint.SphericalEnd
