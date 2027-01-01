/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FixedPrototypeComparison
import RicciFlow.Geometry.Manifold.OpenEmbedding

/-!
# Uniform comparison through the original open smooth embedding

All earlier poles use the same prototype, common support, residual coefficient
and time cap. The inverse is derived from the supplied open smooth embedding;
it is not an additional input. The actual transport is defined even for empty
source or pole sets.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory TopologicalSpace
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

/-- The fixed prototype has the original remainder estimate after transport
through any given open smooth isometric embedding into a closed target.
Constants are fixed before every earlier pole and both times. -/
theorem fixedPrototype_remainder_of_open_embedding
    (U : Opens M) (f : U → N) (hf : IsSmoothEmbedding I J ∞ f)
    (ho : IsOpen (range f))
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    (P : KernelFunction M) {K : KernelFunction N} {a b A h₀ α : ℝ}
    (hG : MetricFamilyLocallySmoothOn G a b) (hK : IsEvolvingHeatKernel G a b K)
    {V C : Set M} (hVU : V ⊆ U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hs : ∀ s ∈ Ico a b, ∀ y ∈ V, ∀ r ∈ Ioc s b,
      tsupport (fun z => P z r y s) ⊆ C)
    (hu : ∀ s ∈ Ico a b, ∀ y ∈ V,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => P p.2 p.1 y s) (Ioc s b ×ˢ univ))
    (hδ : ∀ s ∈ Ico a b, ∀ y ∈ V,
      FixedPoleSignedApproximateIdentity g (fun r z => P z r y s) s b y)
    (hmetric : ∀ r ∈ Icc a b, ∀ x : U, ∀ v w : TangentSpace I x,
      (g r).inner (x : M) v w = (G r).inner (f x)
        (mfderiv I J f x v) (mfderiv I J f x w))
    (hA : 0 ≤ A) (hα : -1 < α)
    (hR : ∀ s ∈ Ico a b, ∀ y ∈ V, ∀ r : ℝ,
      s < r → r ≤ b → r - s ≤ h₀ → ∀ x : M,
      |fixedPoleResidual g (fun q z => P z q y s) s b x r| ≤ A * (r - s) ^ α) :
    ∀ s ∈ Ico a b, ∀ y : M, ∀ hy : y ∈ V,
      ∀ t : ℝ, s < t → t ≤ b → t - s ≤ h₀ → ∀ x : N,
        |K x t (f ⟨y, hVU hy⟩) s -
          openEmbeddingTransport f (fun r z => P z r y s) t x| ≤
          A / (α + 1) * (t - s) ^ (α + 1) := by
  intro s hsa y hy t hst htb hcap x
  let : Nonempty U := ⟨⟨y, hVU hy⟩⟩
  obtain ⟨e, heS, heT, heF, heD⟩ :=
    exists_partialDiffeomorph_of_open_smooth_embedding U f hf ho
  have hemetric (r : ℝ) (hr : r ∈ Ioc s b) (z : M) (hz : z ∈ e.source)
      (v w : TangentSpace I z) :
      (g r).inner z v w = (G r).inner (e z)
        (mfderiv I J e z v) (mfderiv I J e z w) := by
    let zU : U := ⟨z, by rwa [heS] at hz⟩
    have hh := hmetric r ⟨hsa.1.trans hr.1.le, hr.2⟩ zU v w
    change (g r).inner z v w = (G r).inner (f zU)
      ((mfderiv I J f zU : E →L[ℝ] F) v) ((mfderiv I J f zU : E →L[ℝ] F) w) at hh
    have hd : (mfderiv I J e z : E →L[ℝ] F) = mfderiv I J f zU := by
      ext q
      exact heD zU q
    change (g r).inner z v w = (G r).inner (e z)
      ((mfderiv I J e z : E →L[ℝ] F) v) ((mfderiv I J e z : E →L[ℝ] F) w)
    rw [hd, heF zU]
    exact hh
  have h := supported_fixedPole_signedDuhamel e g G (fun r z => P z r y s)
    hG hK hsa.1 (by simpa only [heS] using hVU hy) hC (by simpa only [heS] using hCU)
    (hs s hsa y hy) (hu s hsa y hy) (hδ s hsa y hy) hemetric hA hα
    (hR s hsa y hy) t hst htb hcap x
  rw [compactTransport_eq_openEmbeddingTransport f hf.isEmbedding.injective
    e heS heT heF, heF ⟨y, hVU hy⟩] at h
  exact h.2.2.2

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
