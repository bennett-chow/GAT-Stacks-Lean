import IndexTheory.Geometry.WhitneyChiralContinuity
import IndexTheory.Geometry.CollarKernelTimeContinuity
import IndexTheory.Geometry.CollarKernelTimeMinus
import IndexTheory.Geometry.CollarWeightedContinuity

/-! # Continuity of weighted projected collar kernels -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M} {o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Euclidean4) (Y × ℝ) M ∞}
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}
  {V : Set (Y × ℝ)}

/-- The weighted plus collar kernel with its actual source chirality projection
is jointly continuous on each positive compact time interval and the whole domain. -/
theorem continuousOn_weighted_cylKernel4_proj {R ε : ℝ} (hε : 0 < ε)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) :
    ContinuousOn (fun w : ℝ × M × M =>
      (neckWeight c ψ w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4 WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp
          (A4Geom.projPlusW WM g o w.2.2)) (Icc t₀ 1 ×ˢ (K ×ˢ K)) := by
  have hk := (continuousOn_cylKernel4_time WY WM h oY c c.symm
    c.open_source c.contMDiffOn c.open_target c.symm.contMDiffOn
    (fun z hz => c.toPartialEquiv.map_target hz) ht₀ ht₀1).1
  have hw := continuousOn_weighted_collarKernel c hε hwS hKs hψ hψ0 hψε hϕ hϕ0 hϕε hk
  exact hw.clm_comp (((A4Geom.continuous_projPlusW WM g o).comp
    (continuous_snd.comp continuous_snd)).continuousOn)

/-- The weighted minus collar kernel with its actual source chirality projection
is jointly continuous on each positive compact time interval and the whole domain. -/
theorem continuousOn_weighted_cylKernel4Minus_proj {R ε : ℝ} (hε : 0 < ε)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) :
    ContinuousOn (fun w : ℝ × M × M =>
      (neckWeight c ψ w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Minus WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp
          (A4Geom.projMinusW WM g o w.2.2)) (Icc t₀ 1 ×ˢ (K ×ˢ K)) := by
  have hk := (continuousOn_cylKernel4Minus_time WY WM h oY c c.symm
    c.open_source c.contMDiffOn c.open_target c.symm.contMDiffOn
    (fun z hz => c.toPartialEquiv.map_target hz) ht₀ ht₀1).1
  have hw := continuousOn_weighted_collarKernel c hε hwS hKs hψ hψ0 hψε hϕ hϕ0 hϕε hk
  exact hw.clm_comp (((A4Geom.continuous_projMinusW WM g o).comp
    (continuous_snd.comp continuous_snd)).continuousOn)

end IndexTheory.Collar
