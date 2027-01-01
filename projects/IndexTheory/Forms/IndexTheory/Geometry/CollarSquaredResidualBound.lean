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

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M} {o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Euclidean4) (Y × ℝ) M ∞}

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] in
private theorem weighted_source_window {R ε c₀ : ℝ} {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ϕ : ℝ → ℝ} (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0)
    (hϕε : ∀ u, u < -ε → ϕ u = 0) (hϕc : ∀ u, c₀ < u → ϕ u = 0)
    {x : M} (hx : x ∈ K) (hw : neckWeight c ϕ x ≠ 0) :
    ∃ (y : Y) (u : ℝ), c.symm x = (y,-u) ∧ 0 ≤ u ∧ u ≤ c₀ ∧
      (y,-u) ∈ (univ : Set Y) ×ˢ Icc (-R / 2) ε := by
  obtain ⟨y,u,hu,hσ⟩ := exists_cylPoint_of_neckWeight_ne_zero hKs hϕ0 hϕε hx hw
  have ht : x ∈ c.target := by
    by_contra hn; exact hw (by simp only [neckWeight,hn,↓reduceIte])
  have hϕu : ϕ u ≠ 0 := by simpa only [neckWeight,ht,↓reduceIte,hσ,neg_neg] using hw
  refine ⟨y,u,hσ,hu,?_,mem_univ _,?_,?_⟩
  · by_contra hn; exact hϕu (hϕc u (lt_of_not_ge hn))
  · by_contra hn; exact hϕu (hϕ0 u (by linarith))
  · by_contra hn; exact hϕu (hϕε u (by linarith))

/-- Uniform decay of the actual projected plus squared collar residual
on the entire compact domain, including the source chirality projection. -/
theorem uniform_small_collarSquaredResidualPlus {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (K : Set M) [CompactSpace K]
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {B δ a c₀ : ℝ} (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    (hδ : 0 < δ) (hac : δ ≤ a - c₀)
    (hψa : ∀ u, 0 ≤ u → u < a → ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ u = 0)
    (hϕc : ∀ v, c₀ < v → ϕ v = 0) :
    ∀ η > 0, ∃ τ > 0, ∀ t ∈ Ioo 0 τ, ∀ x y : K,
      ‖-(B08.collarKernel WM c (cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ)
        (A4Geom.projPlusW WM g o) (fun _ => 1) ϕ K t x y)‖ ≤ η := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨BP,hBP⟩ := hK.exists_bound_of_continuousOn
    (A4Geom.continuous_projPlusW WM g o).continuousOn
  let C := max BP 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hp : ∀ y ∈ K, ‖A4Geom.projPlusW WM g o y‖ ≤ C := fun y hy =>
    (hBP y hy).trans ((le_max_left BP 0).trans (by dsimp [C]; linarith))
  have hs := uniform_small_cylCommutatorD2Kernel4 WY WM h oY c hwS hK hKs hψ hψ0 hψε hB hδ hac hψa
    (continuous_neckWeight c hϕ hϕ0 hϕε hwS).continuousOn
    (fun y hy hw => weighted_source_window hKs hϕ0 hϕε hϕc hy hw)
  intro η hη
  obtain ⟨τ,hτ,ht⟩ := hs (η / C) (div_pos hη hC)
  refine ⟨τ,hτ,fun t htt x y => ?_⟩
  have hb := ht t htt x x.property y y.property
  have hb' : ‖(neckWeight c (fun _ => 1) x * neckWeight c ϕ y) •
      cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x y‖ ≤ η / C := by
    simpa only [smul_smul,mul_comm] using hb
  rw [norm_neg, B08.collarKernel, ← ContinuousLinearMap.smul_comp]
  calc _ ≤ ‖(neckWeight c (fun _ => 1) x * neckWeight c ϕ y) •
      cylCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x y‖ * ‖A4Geom.projPlusW WM g o y‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (η / C) * C := mul_le_mul hb' (hp y y.property) (norm_nonneg _) (by positivity)
    _ = η := div_mul_cancel₀ η hC.ne'

/-- Uniform decay of the actual projected minus squared collar residual
on the entire compact domain, including the source chirality projection. -/
theorem uniform_small_collarSquaredResidualMinus {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (K : Set M) [CompactSpace K]
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {B δ a c₀ : ℝ} (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    (hδ : 0 < δ) (hac : δ ≤ a - c₀)
    (hψa : ∀ u, 0 ≤ u → u < a → ∀ j ∈ Finset.Icc 1 4, deriv^[j] ψ u = 0)
    (hϕc : ∀ v, c₀ < v → ϕ v = 0) :
    ∀ η > 0, ∃ τ > 0, ∀ t ∈ Ioo 0 τ, ∀ x y : K,
      ‖-(B08.collarKernel WM c (cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ)
        (A4Geom.projMinusW WM g o) (fun _ => 1) ϕ K t x y)‖ ≤ η := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨BP,hBP⟩ := hK.exists_bound_of_continuousOn
    (A4Geom.continuous_projMinusW WM g o).continuousOn
  let C := max BP 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hp : ∀ y ∈ K, ‖A4Geom.projMinusW WM g o y‖ ≤ C := fun y hy =>
    (hBP y hy).trans ((le_max_left BP 0).trans (by dsimp [C]; linarith))
  have hs := uniform_small_cylAdjCommutatorD2Kernel4 WY WM h oY c hwS hK hKs hψ hψ0 hψε hB hδ hac hψa
    (continuous_neckWeight c hϕ hϕ0 hϕε hwS).continuousOn
    (fun y hy hw => weighted_source_window hKs hϕ0 hϕε hϕc hy hw)
  intro η hη
  obtain ⟨τ,hτ,ht⟩ := hs (η / C) (div_pos hη hC)
  refine ⟨τ,hτ,fun t htt x y => ?_⟩
  have hb := ht t htt x x.property y y.property
  have hb' : ‖(neckWeight c (fun _ => 1) x * neckWeight c ϕ y) •
      cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x y‖ ≤ η / C := by
    simpa only [smul_smul,mul_comm] using hb
  rw [norm_neg, B08.collarKernel, ← ContinuousLinearMap.smul_comp]
  calc _ ≤ ‖(neckWeight c (fun _ => 1) x * neckWeight c ϕ y) •
      cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x y‖ * ‖A4Geom.projMinusW WM g o y‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (η / C) * C := mul_le_mul hb' (hp y y.property) (norm_nonneg _) (by positivity)
    _ = η := div_mul_cancel₀ η hC.ne'

end IndexTheory.Collar
