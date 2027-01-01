/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AtlasKernelDensityBound
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixBlowup

/-!
# The original closed density control from the actual retained atlas

The same finite remainder transfers both the pointwise envelope and the
normal-coordinate Gaussian limit from the actual order-n parametrix to the
original kernel. All limits use the original backward-time filter.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry HeatParametrix
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [T2Space (TangentBundle I M)]
open DifferentialGeometry.Geometry.Riemannian.Exponential

/-- The exact normal-coordinate Gaussian limit for an arbitrary full kernel
compared with the retained actual atlas. -/
theorem atlasKernel_normalized_density_limit
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J)
    (hg : MetricFamilyLocallySmoothOn g a b) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) {T : ℝ} (hT : T ∈ Ioc a b) (p : M)
    {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn
      (fun τ (v : TangentSpace I p) => normalizedTerminalDensity (Module.finrank ℝ E)
        K p T τ (expMap (g T) p (Real.sqrt τ • v)))
      (fun v => Real.exp (-(g T).inner p v v / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | (g T).inner p v v ≤ R ^ 2} := by
  let n := Module.finrank ℝ E
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hN : (Module.finrank ℝ E : ℝ) / 2 < n := by dsimp only [n]; linarith
  obtain ⟨_, _, A, _, h₀, hh₀, _, hF⟩ :=
    actual_parametrix_remainder basis g J₀ J d a b hab hKJ hg n hN
  let P := atlasParametrix basis g J₀ J d n
  let D := (4 * Real.pi) ^ ((n : ℝ) / 2) * (A / ((n : ℝ) + 1 - (n : ℝ) / 2))
  have hproto := d.normalized_terminal_gaussian_limit basis g n
    (hKJ ⟨hT.1.le, hT.2⟩) p hR
  rw [Metric.tendstoUniformlyOn_iff] at hproto ⊢
  have hpow : Tendsto (fun τ : ℝ => D * τ ^ (n + 1))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 (0 : ℝ)) := by
    simpa only [id_eq, zero_pow (Nat.succ_ne_zero n), mul_zero] using
      (((tendsto_id : Tendsto (fun τ : ℝ => τ) (𝓝 0) (𝓝 0)).pow (n + 1)).const_mul D).mono_left
        nhdsWithin_le_nhds
  intro ε hε
  have hp := (hproto (ε / 2) (by linarith)).filter_mono
    (nhdsWithin_mono 0 (fun τ (ht : τ ∈ Ioc (0 : ℝ) (T - a)) => ht.1))
  have hcap : ∀ᶠ τ : ℝ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, τ < h₀ :=
    (gt_mem_nhds hh₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp, hcap, hpow.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)),
    self_mem_nhdsWithin] with τ hpτ hcapτ herr hτ v hv
  let y := expMap (g T) p (Real.sqrt τ • v)
  have hrem := (hF K hK).normalized_bound hT ⟨hτ.1, le_min hcapτ.le hτ.2⟩ p y
  change |normalizedTerminalDensity n K p T τ y - normalizedTerminalDensity n P p T τ y| ≤
    D * τ ^ (n + 1) at hrem
  have hp' : dist (Real.exp (-(g T).inner p v v / 4))
      (normalizedTerminalDensity n P p T τ y) < ε / 2 := hpτ v hv
  have hr' : dist (normalizedTerminalDensity n P p T τ y)
      (normalizedTerminalDensity n K p T τ y) < ε / 2 := by
    rw [Real.dist_eq, abs_sub_comm]
    exact hrem.trans_lt herr
  exact (dist_triangle _ (normalizedTerminalDensity n P p T τ y) _).trans_lt
    (by linarith only [hp', hr'])

/-- Both original density outputs for the same full kernel and retained
actual geometric atlas, with no density estimate among the inputs. -/
theorem atlasKernel_closedDensityControl
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J)
    (hg : MetricFamilyLocallySmoothOn g a b) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) : ClosedDensityControl g K a b := by
  intro T hT p
  exact ⟨atlasKernel_normalized_density_envelope basis g d hab hKJ hg hK hT p,
    fun R hR => atlasKernel_normalized_density_limit basis g d hab hKJ hg hK hT p hR⟩

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
