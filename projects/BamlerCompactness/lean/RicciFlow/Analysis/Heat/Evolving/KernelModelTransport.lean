/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelModelGeometry
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion

/-!
# The same full kernel under an identity change of manifold model

All fifteen original kernel fields pass through the actual identity metric
pullback. The density, time interval, uniqueness class, test functions and
underlying manifold remain the same. Both model norms may be arbitrary.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open RicciFlow.Geometry.Manifold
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
/-- The exact kernel smooth-extension field survives an identity model change. -/
theorem KernelSmoothOn.identity_model_transport
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x) {K : KernelFunction M} {a b : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) : KernelSmoothOn (I := J) K a b := by
  let Ψ := squareModelDiffeomorph (timeModelDiffeomorph Φ)
  have hΨ (q : (ℝ × M) × (ℝ × M)) : Ψ q = q :=
    identity_diffeomorph_square _ (identity_diffeomorph_time_product Φ hΦ) q
  intro q hq
  obtain ⟨U, hU, f, hf, he⟩ := hK q hq
  exact ⟨U, hU, f, (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr hf, he⟩

omit [I.Boundaryless] in
/-- The actual integral evolution is unchanged, including its explicit
identity at equal time, under the identity metric pullback. -/
theorem kernelEvolution_identity_model_pullback
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x)
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (s : ℝ) (φ : M → ℝ) :
    kernelEvolution (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) K s φ =
      kernelEvolution g K s φ := by
  funext t x
  simp only [kernelEvolution, sliceVolume_identity_model_pullback Φ hΦ g]

omit [CompactSpace M] in
/-- The original finite-regularity uniqueness class is invariant under an
identity change of model with the actual pulled-back metric. -/
theorem isHeatSolution_identity_model_pullback_iff
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x)
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ} :
    IsHeatSolution (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) a b φ u ↔
      IsHeatSolution g a b φ u := by
  constructor
  · intro h
    have hc (t : ℝ) (ht : t ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) 2 (u t) :=
      (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mp (h.spatialC2 t ht)
    refine ⟨h.continuous, hc, ?_, h.initial⟩
    intro t ht x
    have hd := h.equation t ht x
    rwa [sliceLaplacian_identity_model_pullback Φ hΦ g t (hc t ht).contMDiffAt] at hd
  · intro h
    refine ⟨h.continuous, fun t ht =>
      (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr (h.spatialC2 t ht),
      ?_, h.initial⟩
    intro t ht x
    rw [sliceLaplacian_identity_model_pullback Φ hΦ g t (h.spatialC2 t ht).contMDiffAt]
    exact h.equation t ht x

/-- Every field of the full original kernel contract transfers to the actual
identity pullback metric, on the same slab and for the same density. -/
theorem IsEvolvingHeatKernel.identity_model_pullback
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x) :
    IsEvolvingHeatKernel (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) a b K := by
  let Ψ := timeModelDiffeomorph Φ
  have hΨ (q : ℝ × M) : Ψ q = q := identity_diffeomorph_time_product Φ hΦ q
  have hsp (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => K x t y s) :=
    hK.classicalCore.spatialSmooth s t has hst htb y
  have hear (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K x t y s) := by
    have hm : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => (s, y)) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.mp ((hK.smooth.contMDiffOn_fixed_pole htb x).comp hm.contMDiffOn
      (fun _ _ => ⟨⟨has, hst⟩, mem_univ _⟩))
  refine ⟨hK.smooth.identity_model_transport Φ hΦ, hK.positive, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t has hst htb x y
    rw [sliceLaplacian_identity_model_pullback Φ hΦ g t
      ((hsp s t has hst htb y).of_le (by simp)).contMDiffAt]
    exact hK.forward s t has hst htb x y
  · intro s t has hst htb x y
    rw [sliceLaplacian_identity_model_pullback Φ hΦ g s
      ((hear s t has hst htb x).of_le (by simp)).contMDiffAt,
      volumeRateWithin_identity_model_pullback Φ hΦ hg hab ⟨has, hst.le.trans htb⟩ y]
    exact hK.adjoint s t has hst htb x y
  · intro s t has hst htb x φ hφ
    rw [sliceVolume_identity_model_pullback Φ hΦ g]
    exact hK.integrableEarlier s t has hst htb x φ hφ
  · intro s t has hst htb y φ hφ
    rw [sliceVolume_identity_model_pullback Φ hΦ g]
    exact hK.integrableLater s t has hst htb y φ hφ
  · intro s t has hst htb x
    rw [sliceVolume_identity_model_pullback Φ hΦ g]
    exact hK.mass s t has hst htb x
  · intro s r t has hsr hrt htb x y
    rw [sliceVolume_identity_model_pullback Φ hΦ g]
    exact hK.composition s r t has hsr hrt htb x y
  · intro s hs φ hφ
    rw [kernelEvolution_identity_model_pullback Φ hΦ g K s φ]
    exact (isHeatSolution_identity_model_pullback_iff Φ hΦ g).mpr
      (hK.solvesContinuousData s hs φ hφ)
  · intro s hs φ hφ u hu t ht x
    rw [kernelEvolution_identity_model_pullback Φ hΦ g K s φ]
    exact hK.uniqueContinuousData s hs φ hφ u
      ((isHeatSolution_identity_model_pullback_iff Φ hΦ g).mp hu) t ht x
  · intro s hs φ hφ
    rw [kernelEvolution_identity_model_pullback Φ hΦ g K s φ]
    exact (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr
      (hK.smoothPositiveTimeData s hs φ hφ)
  · intro s hs φ hφ
    rw [kernelEvolution_identity_model_pullback Φ hΦ g K s φ]
    exact hK.uniformInitial s hs φ hφ
  · intro s hs φ hφ
    rw [kernelEvolution_identity_model_pullback Φ hΦ g K s φ]
    exact (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr
      (hK.smoothInitial s hs φ ((contMDiff_iff_of_identity_diffeomorph Φ hΦ le_rfl).mp hφ))
  · intro t ht x φ hφ
    simpa only [sliceVolume_identity_model_pullback Φ hΦ g] using hK.weakEarlier t ht x φ hφ
  · intro s hs y φ hφ
    simpa only [sliceVolume_identity_model_pullback Φ hΦ g] using hK.weakLater s hs y φ hφ

end RicciFlow.Analysis.Heat.Evolving
