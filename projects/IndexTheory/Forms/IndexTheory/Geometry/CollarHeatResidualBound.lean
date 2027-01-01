import IndexTheory.Geometry.CollarResidualBound
import IndexTheory.Geometry.CollarHeatKernels
import IndexTheory.Geometry.WhitneyChiralContinuity
import IndexTheory.Geometry.CollarCommutatorD2Decay
import IndexTheory.Geometry.CollarAdjCommutatorD2Decay
import IndexTheory.Geometry.CollarWeightedContinuity

/-! # Actual collar residual bounds for the Levi heat construction -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar

private theorem exp_neg_div_le_div {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    Real.exp (-d / t) ≤ t / d := by
  have h := (Real.mul_exp_neg_le_exp_neg_one (d / t)).trans
    (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  calc Real.exp (-d / t) = ((d / t) * Real.exp (-(d / t))) * (t / d) := by
        rw [neg_div]; field_simp
    _ ≤ 1 * (t / d) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = t / d := one_mul _

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M} {o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Euclidean4) (Y × ℝ) M ∞}

/-- The actual plus projected collar residual has a uniform linear small-time bound. -/
theorem exists_norm_collarResidualPlus_le_mul_time {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (K : Set M) [CompactSpace K]
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {δ a c₀ : ℝ} (hδ : 0 < δ) (hac : δ ≤ a - c₀)
    (hψa : ∀ u, 0 ≤ u → u < a → deriv ψ u = 0 ∧ deriv (deriv ψ) u = 0)
    (hϕc : ∀ v, c₀ < v → ϕ v = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, 0 < t → t ≤ 1 → ∀ x y : K,
      ‖B08.collarResidual WM c (cylKernel4 WY WM h oY c c.symm)
        (cylKernel4Du WY WM h oY c c.symm) (A4Geom.projPlusW WM g o) ψ ϕ K t x y‖ ≤ A * t := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨BP,hBP⟩ := hK.exists_bound_of_continuousOn
    (A4Geom.continuous_projPlusW WM g o).continuousOn
  obtain ⟨D,hD,hbound⟩ := exists_norm_collarR_le WY WM h oY c hwS hK hKs
    hψ hψ0 hψε hϕ hϕ0 hϕε hδ hac hψa hϕc hBP
  refine ⟨D / (δ ^ 2 / 16), by positivity, fun t ht ht1 x y => ?_⟩
  have hr := hbound t ht ht1 x x.property y y.property
  have hr' : ‖B08.collarResidual WM c (cylKernel4 WY WM h oY c c.symm)
      (cylKernel4Du WY WM h oY c c.symm) (A4Geom.projPlusW WM g o) ψ ϕ K t x y‖ ≤
      D * Real.exp (-(δ ^ 2 / 16) / t) := by
    simpa only [B08.collarResidual, norm_neg, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.add_comp, smul_add, smul_smul, mul_comm] using hr
  calc _ ≤ D * Real.exp (-(δ ^ 2 / 16) / t) := hr'
    _ ≤ D * (t / (δ ^ 2 / 16)) :=
      mul_le_mul_of_nonneg_left (exp_neg_div_le_div (by positivity) ht) hD
    _ = D / (δ ^ 2 / 16) * t := by ring

/-- The actual minus projected collar residual has a uniform linear small-time bound. -/
theorem exists_norm_collarResidualMinus_le_mul_time {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (K : Set M) [CompactSpace K]
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {δ a c₀ : ℝ} (hδ : 0 < δ) (hac : δ ≤ a - c₀)
    (hψa : ∀ u, 0 ≤ u → u < a → deriv ψ u = 0 ∧ deriv (deriv ψ) u = 0)
    (hϕc : ∀ v, c₀ < v → ϕ v = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, 0 < t → t ≤ 1 → ∀ x y : K,
      ‖B08.collarResidual WM c (cylKernel4Minus WY WM h oY c c.symm)
        (cylKernel4MinusDu WY WM h oY c c.symm) (A4Geom.projMinusW WM g o) ψ ϕ K t x y‖ ≤ A * t := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨BP,hBP⟩ := hK.exists_bound_of_continuousOn
    (A4Geom.continuous_projMinusW WM g o).continuousOn
  obtain ⟨D,hD,hbound⟩ := exists_norm_collarRMinus_le WY WM h oY c hwS hK hKs
    hψ hψ0 hψε hϕ hϕ0 hϕε hδ hac hψa hϕc hBP
  refine ⟨D / (δ ^ 2 / 16), by positivity, fun t ht ht1 x y => ?_⟩
  have hr := hbound t ht ht1 x x.property y y.property
  have hr' : ‖B08.collarResidual WM c (cylKernel4Minus WY WM h oY c c.symm)
      (cylKernel4MinusDu WY WM h oY c c.symm) (A4Geom.projMinusW WM g o) ψ ϕ K t x y‖ ≤
      D * Real.exp (-(δ ^ 2 / 16) / t) := by
    simpa only [B08.collarResidual, norm_neg, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.add_comp, smul_add, smul_smul, mul_comm] using hr
  calc _ ≤ D * Real.exp (-(δ ^ 2 / 16) / t) := hr'
    _ ≤ D * (t / (δ ^ 2 / 16)) :=
      mul_le_mul_of_nonneg_left (exp_neg_div_le_div (by positivity) ht) hD
    _ = D / (δ ^ 2 / 16) * t := by ring

end IndexTheory.Collar
