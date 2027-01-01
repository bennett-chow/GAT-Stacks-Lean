/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactCoreComparison
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixBlowup
import RicciFlow.Analysis.Heat.Evolving.ScalarParametrixNormalization
import RicciFlow.Geometry.Exponential.CoreRescaling
import RicciFlow.Topology.Manifold.CorePartialDiffeomorph

/-! # Leading Gaussian in the retained core's actual normal coordinates -/
noncomputable section
open Set Function Manifold DifferentialGeometry Filter HeatParametrix
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Exponential RicciFlow.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- The uniform finite remainder transfers the actual atlas Gaussian to the
same kernel evaluated in the retained core's genuine normal coordinates. -/
theorem core_gaussian_limit_of_uniform_comparison
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J₁ : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J₁)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (p : U)
    {a b T : ℝ} (hT : T ∈ Ioc a b) (hTJ : T ∈ J₁)
    {C : Set M} (hC : C ∈ 𝓝 p.val) (hCU : C ⊆ U)
    {K : KernelFunction N} (n : ℕ) {A : ℝ}
    (hcomp : ∀ y : U, y.val ∈ C → ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x : N,
      let q := fun r => (Subtype.val : V → N).extend
        (fun z : V => atlasParametrix basis g J₀ J₁ d n (Φ.symm z).val r y.val s) 0
      |K x t (Φ y).val s - q t x| ≤
        A / ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2 + 1) *
          (t - s) ^ ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2 + 1))
    {R : ℝ} (hR : 0 < R) :
    let e := corePartialDiffeomorph U V Φ p.val (Φ p).val
    TendstoUniformlyOn
      (fun τ (v : TangentSpace I p.val) => (4 * Real.pi * τ) ^
        ((Module.finrank ℝ E : ℝ) / 2) * K (Φ p).val T
          (e (expMap (g T) p.val (Real.sqrt τ • v))) (T - τ))
      (fun v => Real.exp (-(g T).inner p.val v v / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | (g T).inner p.val v v ≤ R ^ 2} := by
  classical
  intro e
  let P := atlasParametrix basis g J₀ J₁ d n
  let D := (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    (A / ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2 + 1))
  have hproto := d.normalized_terminal_gaussian_limit basis g n hTJ p.val hR
  have hmem := eventually_scaled_exp_mem (g T) p.val hC hR.le
  have hfilter : 𝓝[Ioc (0 : ℝ) (T - a)] 0 ≤ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_mono _ (fun _ h => h.1)
  have hpow : Tendsto (fun τ : ℝ => D * τ ^ (n + 1))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 (0 : ℝ)) := by
    simpa only [id_eq, zero_pow (Nat.succ_ne_zero n), mul_zero] using
      (((tendsto_id : Tendsto (fun τ : ℝ => τ) (𝓝 0) (𝓝 0)).pow (n + 1)).const_mul D).mono_left
        nhdsWithin_le_nhds
  rw [Metric.tendstoUniformlyOn_iff] at hproto ⊢
  intro ε hε
  filter_upwards [(hproto (ε / 2) (by linarith)).filter_mono hfilter,
    hmem.filter_mono hfilter,
    hpow.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)),
    self_mem_nhdsWithin] with τ hpτ hmτ herr hτ v hv
  let y := expMap (g T) p.val (Real.sqrt τ • v)
  have hyC : y ∈ C := hmτ v hv
  have hyU : y ∈ U := hCU hyC
  have he : e y = (Φ ⟨y, hyU⟩).val := by
    change (Subtype.val : U → M).extend (fun z : U => (Φ z).val)
      (fun _ => (Φ p).val) y = _
    exact Subtype.val_injective.extend_apply _ _ (⟨y, hyU⟩ : U)
  have hrem := hcomp ⟨y, hyU⟩ hyC (T - τ) T
    (by linarith [hτ.2]) (by linarith [hτ.1]) hT.2 (Φ p).val
  dsimp only at hrem
  rw [Subtype.val_injective.extend_apply, Φ.symm_apply_apply, sub_sub_cancel] at hrem
  have hn := normalized_scalar_parametrix_bound (Module.finrank ℝ E) n hτ.1 hrem
  have hp' : dist (Real.exp (-(g T).inner p.val v v / 4))
      ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) * P p.val T y (T - τ)) <
        ε / 2 := hpτ v hv
  have hr' : dist ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      P p.val T y (T - τ)) ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        K (Φ p).val T (e y) (T - τ)) < ε / 2 := by
    rw [he, Real.dist_eq, abs_sub_comm]
    exact hn.trans_lt herr
  exact (dist_triangle _ ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    P p.val T y (T - τ)) _).trans_lt (by linarith only [hp', hr'])

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
