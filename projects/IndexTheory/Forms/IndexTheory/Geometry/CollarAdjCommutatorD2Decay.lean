import IndexTheory.Geometry.CollarAdjCommutatorD2Kernel

/-!
# Uniform small-time decay of the squared adjoint collar residual

A smooth collar cutoff separated from the column cutoff has an exponentially
small squared residual on the entire compact domain, uniformly in both points.
-/
noncomputable section
open Set Filter Topology Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.Collar

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- Uniform decay of the actual transported squared commutator on a compact domain,
with a continuous column weight supported strictly before the derivative cutoff. -/
theorem uniform_small_cylAdjCommutatorD2Kernel4 {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M} (hK : IsCompact K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {B : ℝ}
    (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    {δ a c₀ : ℝ} (hδ : 0 < δ) (hac : δ ≤ a - c₀)
    (hψa : ∀ u, 0 ≤ u → u < a → ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ u = 0)
    {φ : M → ℝ} (hφ : ContinuousOn φ K)
    (hφs : ∀ x' ∈ K, φ x' ≠ 0 → ∃ (y' : Y) (u' : ℝ),
      c.symm x' = (y', -u') ∧ 0 ≤ u' ∧ u' ≤ c₀ ∧
        (y', -u') ∈ (univ : Set Y) ×ˢ Icc (-R / 2) ε) :
    ∀ η > 0, ∃ τ > 0, ∀ t ∈ Ioo 0 τ, ∀ x ∈ K, ∀ x' ∈ K,
      ‖φ x' • (neckWeight c (fun _ => 1) x •
        cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x x')‖ ≤ η := by
  obtain ⟨D, N, hD, hb⟩ := exists_norm_cylAdjCommutatorD2Kernel4_le WY WM h oY c hwS hK hKs
    hψ hψ0 hψε hB hδ hac hψa
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ
  have hdecay : Tendsto (fun t : ℝ => max C 0 * D * (1 / t) ^ N *
      Real.exp (-δ ^ 2 / (8 * t))) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (-(N : ℝ))
      (show 0 < δ ^ 2 / 8 by positivity)).const_mul (max C 0 * D)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    rw [Real.rpow_neg ht0.le, Real.rpow_natCast]
    simp only [one_div, inv_pow]
    rw [show -(δ ^ 2 / 8) / t = -δ ^ 2 / (8 * t) by ring]
    ring
  intro η hη
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), max C 0 * D * (1 / t) ^ N *
      Real.exp (-δ ^ 2 / (8 * t)) < η := hdecay.eventually (gt_mem_nhds hη)
  obtain ⟨τ, hτ, hτb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨min τ 1, lt_min hτ zero_lt_one, fun t ht x hx x' hx' => ?_⟩
  by_cases hφx : φ x' = 0
  · simp only [hφx, zero_smul, norm_zero]
    exact hη.le
  · obtain ⟨y', u', hx'e, hu', huc, hwin⟩ := hφs x' hx' hφx
    have hb' := hb t ht.1 (ht.2.trans_le (min_le_right _ _)).le x hx x' y' u'
      hx'e hu' huc hwin
    calc _ = ‖φ x'‖ * ‖neckWeight c (fun _ => 1) x •
          cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x x'‖ := norm_smul _ _
      _ ≤ max C 0 * (D * (1 / t) ^ N * Real.exp (-δ ^ 2 / (8 * t))) :=
        mul_le_mul ((hC x' hx').trans (le_max_left _ _)) hb' (norm_nonneg _)
          (le_max_right _ _)
      _ = max C 0 * D * (1 / t) ^ N * Real.exp (-δ ^ 2 / (8 * t)) := by ring
      _ ≤ η := (hτb ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).le

end IndexTheory.Collar
