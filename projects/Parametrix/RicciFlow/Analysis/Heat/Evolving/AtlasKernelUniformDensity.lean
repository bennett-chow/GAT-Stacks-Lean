/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AtlasKernelUniformDensityBound
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixUniformBlowup
import RicciFlow.Analysis.Calculus.Compactness.PositiveUniformLimits

/-! # Compact terminal-parameter Gaussian limits of the actual kernel -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry HeatParametrix
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- The actual kernel has its exact Gaussian limit uniformly over compact
admissible terminal-time sets, every pole and every bounded metric tangent ball. -/
theorem atlasKernel_uniform_normalized_density_limit
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    (hJ₀ : IsOpen J₀)
    (hg₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J)
    (hg : MetricFamilyLocallySmoothOn g a b) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) {S : Set ℝ} (hS : IsCompact S)
    (hSab : S ⊆ Ioc a b) {R : ℝ} (hR : 0 < R) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ S, ∀ p : M, ∀ v : TangentSpace I p,
      (g T).inner p v v ≤ R ^ 2 →
      |Real.exp (-(g T).inner p v v / 4) -
        normalizedTerminalDensity (Module.finrank ℝ E) K p T τ
          (expMap (g T) p (Real.sqrt τ • v))| < ε := by
  let n := Module.finrank ℝ E
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hN : (Module.finrank ℝ E : ℝ) / 2 < n := by dsimp only [n]; linarith
  obtain ⟨_, _, A, _, h₀, hh₀, _, hF⟩ :=
    actual_parametrix_remainder basis g J₀ J d a b hab hKJ hg n hN
  let P := atlasParametrix basis g J₀ J d n
  let D := (4 * Real.pi) ^ ((n : ℝ) / 2) * (A / ((n : ℝ) + 1 - (n : ℝ) / 2))
  have hproto := d.normalized_gaussian_uniform_compact_terminal basis g n hJ₀ hg₀ hS
    (fun T hT => hKJ ⟨(hSab hT).1.le, (hSab hT).2⟩) hR
  obtain ⟨η, hη, hηT⟩ :=
    RicciFlow.Analysis.Calculus.Compactness.exists_positive_lower_bound_on_compact hS
      (continuous_id.sub continuous_const).continuousOn
      (fun T hT => sub_pos.mpr (hSab hT).1)
  have hpow : Tendsto (fun τ : ℝ => D * τ ^ (n + 1)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [id_eq, zero_pow (Nat.succ_ne_zero n), mul_zero] using
      (((tendsto_id : Tendsto (fun τ : ℝ => τ) (𝓝 0) (𝓝 0)).pow (n + 1)).const_mul D).mono_left
        nhdsWithin_le_nhds
  intro ε hε
  filter_upwards [hproto (ε / 2) (by linarith),
    (gt_mem_nhds hh₀).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds hη).filter_mono nhdsWithin_le_nhds,
    hpow.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)),
    self_mem_nhdsWithin] with τ hp hcap hgap herr hτ T hT p v hv
  let y := expMap (g T) p (Real.sqrt τ • v)
  have hτ0 : 0 < τ := hτ
  have hrem := (hF K hK).normalized_bound (hSab hT)
    ⟨hτ0, le_min hcap.le (hgap.le.trans (hηT T hT))⟩ p y
  change |normalizedTerminalDensity n K p T τ y - normalizedTerminalDensity n P p T τ y| ≤
    D * τ ^ (n + 1) at hrem
  have hp' : |Real.exp (-(g T).inner p v v / 4) -
      normalizedTerminalDensity n P p T τ y| < ε / 2 := hp T hT p v hv
  have htri := abs_sub_le (Real.exp (-(g T).inner p v v / 4))
    (normalizedTerminalDensity n P p T τ y) (normalizedTerminalDensity n K p T τ y)
  rw [abs_sub_comm (normalizedTerminalDensity n P p T τ y)] at htri
  exact htri.trans_lt (by linarith only [hp', hrem, herr])

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
