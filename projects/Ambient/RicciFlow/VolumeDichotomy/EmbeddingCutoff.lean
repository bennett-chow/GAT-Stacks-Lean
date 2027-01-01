/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenteredChartBump
import RicciFlow.VolumeDichotomy.TransportScalarJets
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # The actual cutoff transported from the common outer chart -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {D M : Type*} [TopologicalSpace D] [TopologicalSpace M] [ChartedSpace E D] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ D] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space D] [T2Space M]

/-- Actual zero extension through the entire injective local chart. -/
def embeddingCutoff (f : D → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hi : Injective f) (p : D) (χ : D → ℝ) : M → ℝ :=
  transportedScalar (embeddingPartialDiffeomorph f hf hi p) (fun _ => χ) 0

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ D]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space D] [T2Space M] in
@[simp]
theorem embeddingCutoff_apply (f : D → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hi : Injective f) (p : D) (χ : D → ℝ) (y : D) :
    embeddingCutoff f hf hi p χ (f y) = χ y := by
  have hs : y ∈ (embeddingPartialDiffeomorph f hf hi p).source := by
    rw [embeddingPartialDiffeomorph_source]
    exact mem_univ y
  simpa only [embeddingCutoff,embeddingPartialDiffeomorph_apply] using
    transportedScalar_apply (embeddingPartialDiffeomorph f hf hi p) (fun _ => χ) hs 0

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ D]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space D] in
/-- Compact support and smoothness across the chart-image boundary are
consequences of the common reference bump, not assumptions about an extension. -/
theorem embeddingCutoff_contMDiff (f : D → M)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hi : Injective f) (p : D)
    {χ : D → ℝ} (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (embeddingCutoff f hf hi p χ) := by
  have hs : tsupport χ ⊆ (embeddingPartialDiffeomorph f hf hi p).source := by
    rw [embeddingPartialDiffeomorph_source]
    exact subset_univ _
  have hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (uncurry (fun _ : ℝ => χ)) (univ ×ˢ univ) := (hχ.comp contMDiff_snd).contMDiffOn
  have hz : ∀ t ∈ (univ : Set ℝ), ∀ y, y ∉ tsupport χ → χ y = 0 :=
    fun _ _ _ hy => image_eq_zero_of_notMem_tsupport hy
  have hu := transportedScalar_contMDiffOn (embeddingPartialDiffeomorph f hf hi p)
    (fun _ => χ) hc hs hv hz
  apply contMDiffOn_univ.mp
  exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
    (fun y _ => ⟨mem_univ (0 : ℝ),mem_univ y⟩)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ D]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space D] in
/-- The support stays in the actual compact image, including its boundary. -/
theorem embeddingCutoff_tsupport_subset (f : D → M)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hi : Injective f) (p : D)
    {χ : D → ℝ} (hc : HasCompactSupport χ) :
    tsupport (embeddingCutoff f hf hi p χ) ⊆ f '' tsupport χ := by
  have hcompact : IsCompact (f '' tsupport χ) := hc.image hf.contMDiff.continuous
  apply closure_minimal _ hcompact.isClosed
  intro x hx
  by_contra hn
  apply hx
  have hz : ∀ t ∈ (univ : Set ℝ), ∀ y, y ∉ tsupport χ → χ y = 0 :=
    fun _ _ _ hy => image_eq_zero_of_notMem_tsupport hy
  have hnot : x ∉ (embeddingPartialDiffeomorph f hf hi p) '' tsupport χ := by
    rintro ⟨y,hy,he⟩
    apply hn
    exact ⟨y,hy,(embeddingPartialDiffeomorph_apply f hf hi p y).symm.trans he⟩
  exact transportedScalar_eq_zero (embeddingPartialDiffeomorph f hf hi p) (fun _ => χ)
    hz (mem_univ (0 : ℝ)) hnot

/-- Exact spatial operator in the actual outer pullback metric. -/
theorem embeddingCutoff_laplacian (f : D → M)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hi : Injective f) (p : D)
    {χ : D → ℝ} (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : D) :
    laplacian (LeviCivita g) g (embeddingCutoff f hf hi p χ) (f y) =
      laplacian (LeviCivita (localPullMetric g f hf)) (localPullMetric g f hf) χ y := by
  let F := embeddingPartialDiffeomorph f hf hi p
  have hF : (F : D → M) = f := funext (embeddingPartialDiffeomorph_apply f hf hi p)
  have hs : y ∈ F.source := by rw [embeddingPartialDiffeomorph_source]; exact mem_univ y
  have he := transportedScalar_laplacian F (fun _ => χ) (localPullMetric g f hf) g hs 0
    hχ.contMDiffAt (Eventually.of_forall fun z v w => by
      rw [hF]
      exact localPullMetric_inner g f hf z v w)
  simpa only [embeddingCutoff,hF] using he

/-- A global outer cutoff-Laplacian bound follows from its actual pullback
on the reference chart and vanishing outside the compact image. -/
theorem embeddingCutoff_laplacian_abs_le (f : D → M)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hi : Injective f) (p : D)
    {χ : D → ℝ} (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {C : ℝ} (hC : 0 ≤ C)
    (hLap : ∀ y, |laplacian (LeviCivita (localPullMetric g f hf))
      (localPullMetric g f hf) χ y| ≤ C) (x : M) :
    |laplacian (LeviCivita g) g (embeddingCutoff f hf hi p χ) x| ≤ C := by
  by_cases hx : x ∈ f '' tsupport χ
  · obtain ⟨y,_,rfl⟩ := hx
    rw [embeddingCutoff_laplacian f hf hi p hχ g y]
    exact hLap y
  · have hn : x ∉ tsupport (embeddingCutoff f hf hi p χ) :=
      fun h => hx (embeddingCutoff_tsupport_subset f hf hi p hc h)
    rw [(laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (notMem_tsupport_iff_eventuallyEq.mp hn)).1,abs_zero]
    exact hC

end RicciFlow.VolumeDichotomy
