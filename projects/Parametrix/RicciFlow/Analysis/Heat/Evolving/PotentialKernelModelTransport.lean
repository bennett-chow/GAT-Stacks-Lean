/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelModelTransport
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCore
import RicciFlow.Analysis.Parabolic.PotentialExtension

/-!
# Actual potential equations and kernels under an identity change of model

The potential is the same scalar function, and the metric is the actual
cross-model pullback. The original volume, solution class, initial trace and
uniqueness domain are retained, with no compatibility of auxiliary model norms.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open scoped ContDiff Topology Manifold
open RicciFlow.Geometry.Manifold RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold J ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I ∞ M] [IsManifold J ∞ M] [T2Space M] [CompactSpace M] in
/-- The local scalar coefficient hypothesis is invariant under an identity
change of manifold model, retaining its exact closed slab. -/
theorem potentialLocallySmoothOn_identity_model_iff
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x) (Q : ℝ → M → ℝ) (a b : ℝ) :
    PotentialLocallySmoothOn (I := J) Q a b ↔ PotentialLocallySmoothOn (I := I) Q a b := by
  let Ψ := timeModelDiffeomorph Φ
  have hΨ (p : ℝ × M) : Ψ p = p := identity_diffeomorph_time_product Φ hΦ p
  constructor
  · intro h p hp
    obtain ⟨U, hU, l, hl, he⟩ := h p hp
    exact ⟨U, hU, l, (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mp hl, he⟩
  · intro h p hp
    obtain ⟨U, hU, l, hl, he⟩ := h p hp
    exact ⟨U, hU, l, (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr hl, he⟩

omit [CompactSpace M] in
/-- The actual finite-regularity potential solution class is invariant under
the identity cross-model metric pullback and unchanged scalar potential. -/
theorem isPotentialHeatSolution_identity_model_pullback_iff
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {a b : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ} :
    IsPotentialHeatSolution (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) Q a b φ u ↔
      IsPotentialHeatSolution g Q a b φ u := by
  constructor
  · intro h
    have hc (t : ℝ) (ht : t ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) 2 (u t) :=
      (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mp (h.spatialC2 t ht)
    refine ⟨h.continuous, hc, ?_, h.initial⟩
    intro t ht x
    have hd := h.equation t ht x
    change HasDerivAt _ (sliceLaplacian (fun r => Diffeomorph.pullbackMetricCross (g r) Φ)
      t (u t) x - Q t x * u t x) t at hd
    rwa [sliceLaplacian_identity_model_pullback Φ hΦ g t (hc t ht).contMDiffAt] at hd
  · intro h
    refine ⟨h.continuous, fun t ht =>
      (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr (h.spatialC2 t ht),
      ?_, h.initial⟩
    intro t ht x
    change HasDerivAt _ (sliceLaplacian (fun r => Diffeomorph.pullbackMetricCross (g r) Φ)
      t (u t) x - Q t x * u t x) t
    rw [sliceLaplacian_identity_model_pullback Φ hΦ g t (h.spatialC2 t ht).contMDiffAt]
    exact h.equation t ht x

/-- Every classical potential kernel field transfers to the actual identity
pullback metric, with the same scalar potential and same kernel density. -/
theorem IsClassicalPotentialKernelCore.identity_model_pullback
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ}
    {a b : ℝ} {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x) :
    IsClassicalPotentialKernelCore (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) Q a b K := by
  have hsp (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => K x t y s) := hK.spatialSmooth s t has hst htb y
  refine ⟨hK.continuousPoles, ?_, hK.nonnegative, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t has hst htb y
    exact (contMDiff_iff_of_identity_diffeomorph Φ hΦ le_rfl).mpr (hsp s t has hst htb y)
  · intro s t has hst htb x y
    change HasDerivWithinAt _
      (sliceLaplacian (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) t
        (fun v => K v t y s) x - Q t x * K x t y s) (Icc s b) t
    rw [sliceLaplacian_identity_model_pullback Φ hΦ g t
      ((hsp s t has hst htb y).of_le (by simp)).contMDiffAt]
    exact hK.forward s t has hst htb x y
  · intro s t has hst htb x φ hφ
    rw [sliceVolume_identity_model_pullback Φ hΦ g]
    exact hK.integrableEarlier s t has hst htb x φ hφ
  · intro s t has hst htb y φ hφ
    rw [sliceVolume_identity_model_pullback Φ hΦ g]
    exact hK.integrableLater s t has hst htb y φ hφ
  · intro s r t has hsr hrt htb x y
    rw [sliceVolume_identity_model_pullback Φ hΦ g]
    exact hK.composition s r t has hsr hrt htb x y
  · intro s hs φ hφ
    rw [kernelEvolution_identity_model_pullback Φ hΦ g K s φ]
    exact (isPotentialHeatSolution_identity_model_pullback_iff Φ hΦ g Q).mpr
      (hK.solvesContinuousData s hs φ hφ)
  · intro s hs φ hφ u hu t ht x
    rw [kernelEvolution_identity_model_pullback Φ hΦ g K s φ]
    exact hK.uniqueContinuousData s hs φ hφ u
      ((isPotentialHeatSolution_identity_model_pullback_iff Φ hΦ g Q).mp hu) t ht x
  · intro s hs φ hφ
    rw [kernelEvolution_identity_model_pullback Φ hΦ g K s φ]
    exact hK.uniformInitial s hs φ hφ

end RicciFlow.Analysis.Heat.Evolving
