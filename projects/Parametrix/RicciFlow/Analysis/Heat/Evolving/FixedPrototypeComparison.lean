/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FixedPoleWeakTransport
import RicciFlow.Analysis.Heat.Evolving.FixedPoleResidualTransport
import RicciFlow.Analysis.Heat.Evolving.FixedPoleDuhamel

/-!
# Comparison of a fixed supported prototype in another closed manifold

The fixed partial diffeomorphism represents the given open smooth embedding
and its inverse on the image. Its local metric identity is the only input
about the target geometry used to transport the original residual estimate.
The target kernel is the target family's own actual heat kernel.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry RicciFlow.Geometry.Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A fixed supported later-variable prototype has the same exact signed
Duhamel remainder against any target heat kernel, with the original coefficient
and time cap. Only the original metric identity on the embedding image is used. -/
theorem supported_fixedPole_signedDuhamel
    (e : PartialDiffeomorph I J M N ∞)
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {K : KernelFunction N} (u : ℝ → M → ℝ) {a b s A h₀ α : ℝ}
    (hG : MetricFamilyLocallySmoothOn G a b) (hK : IsEvolvingHeatKernel G a b K)
    (has : a ≤ s) {y : M} (hy : y ∈ e.source)
    {C : Set M} (hC : IsCompact C) (hCs : C ⊆ e.source)
    (hs : ∀ r ∈ Ioc s b, tsupport (u r) ⊆ C)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s b ×ˢ univ))
    (hδ : FixedPoleSignedApproximateIdentity g u s b y)
    (hmetric : ∀ r ∈ Ioc s b, ∀ x ∈ e.source, ∀ v w : TangentSpace I x,
      (g r).inner x v w = (G r).inner (e x) (mfderiv I J e x v) (mfderiv I J e x w))
    (hA : 0 ≤ A) (hα : -1 < α)
    (hR : ∀ r : ℝ, s < r → r ≤ b → r - s ≤ h₀ → ∀ x : M,
      |fixedPoleResidual g u s b x r| ≤ A * (r - s) ^ α) :
    ∀ t : ℝ, s < t → t ≤ b → t - s ≤ h₀ → ∀ x : N,
      (∀ r ∈ Ioo s t, Integrable (fun z => K x t z r *
        fixedPoleResidual G (compactTransport e u) s b z r) (sliceVolume G r)) ∧
      IntegrableOn (fun r => ∫ z, K x t z r *
        fixedPoleResidual G (compactTransport e u) s b z r ∂sliceVolume G r) (Ioo s t) ∧
      K x t (e y) s - compactTransport e u t x =
        -(∫ r in Ioo s t, ∫ z, K x t z r *
          fixedPoleResidual G (compactTransport e u) s b z r ∂sliceVolume G r) ∧
      |K x t (e y) s - compactTransport e u t x| ≤
        A / (α + 1) * (t - s) ^ (α + 1) := by
  have hq := contMDiffOn_compactTransport e u hC hCs hu hs
  have hqδ := hδ.transport e g G u hy hC hCs hs hu hmetric
  apply fixedPole_signedDuhamel_of_realPowerBound hG hK hq hqδ has hα
  intro r hsr hrb hcap z
  have hslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun x _ => ⟨⟨hsr, hrb⟩, mem_univ x⟩)
  exact fixedPoleResidual_compactTransport_bound e g G u ⟨hsr, hrb⟩
    (mul_nonneg hA (Real.rpow_nonneg (sub_pos.mpr hsr).le _))
    hC hCs hs hslice (hmetric r ⟨hsr, hrb⟩) (hR r hsr hrb hcap) z

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
