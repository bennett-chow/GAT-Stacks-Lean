/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu and Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashLocalComparison
import RicciFlow.Analysis.Heat.Evolving.ClosedCoreGaussian
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixBlowup
import RicciFlow.Analysis.Heat.Evolving.ScalarParametrixNormalization
import RicciFlow.Geometry.Exponential.CoreRescaling
import RicciFlow.Topology.Manifold.CorePartialDiffeomorph

/-! # Local Gaussian profile for a fixed chart heat density in cap coordinates -/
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

/-- The fixed-pole finite remainder transfers the atlas Gaussian to the chart
density read through its isometry on the core. -/
private theorem fixedPole_gaussian_limit
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J₁ : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J₁)
    (U : TopologicalSpace.Opens M) (p : U)
    {a T : ℝ} (hTJ : T ∈ J₁)
    {C : Set M} (hC : C ∈ 𝓝 p.val) (hCU : C ⊆ U)
    (w : ℝ → M → ℝ) (n : ℕ) {A : ℝ}
    (hcomp : ∀ y : U, y.val ∈ C → ∀ s ∈ Ico a T,
      |w s y.val - atlasParametrix basis g J₀ J₁ d n p.val T y.val s| ≤
        A / ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2 + 1) *
          (T - s) ^ ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2 + 1))
    {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn
      (fun τ (v : TangentSpace I p.val) => (4 * Real.pi * τ) ^
        ((Module.finrank ℝ E : ℝ) / 2) * w (T - τ)
          (expMap (g T) p.val (Real.sqrt τ • v)))
      (fun v => Real.exp (-(g T).inner p.val v v / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | (g T).inner p.val v v ≤ R ^ 2} := by
  classical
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
  have hrem := hcomp ⟨y,hyU⟩ hyC (T-τ) ⟨by linarith [hτ.2],by linarith [hτ.1]⟩
  rw [sub_sub_cancel] at hrem
  have hn := normalized_scalar_parametrix_bound (Module.finrank ℝ E) n hτ.1 hrem
  have hp' : dist (Real.exp (-(g T).inner p.val v v / 4))
      ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) * P p.val T y (T - τ)) <
        ε / 2 := hpτ v hv
  have hr' : dist ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      P p.val T y (T - τ)) ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        w (T - τ) y) < ε / 2 := by
    rw [Real.dist_eq, abs_sub_comm]
    exact hn.trans_lt herr
  exact (dist_triangle _ ((4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    P p.val T y (T - τ)) _).trans_lt (by linarith only [hp', hr'])


variable [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
    [SigmaCompactSpace N] [CompactSpace M]

/-- The chart density extended by zero to the closed cap has the standard
leading Gaussian at its marked terminal point in true cap normal coordinates. -/
theorem localAdjointRow_cap_gaussian
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {a T : ℝ} (ha : a < T) (hg : MetricFamilyLocallySmoothOn g a T)
    (hG : MetricFamilyLocallySmoothOn G a T)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ r ∈ Icc a T, Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ =
      (g r).restrictOpen U)
    (p : U) (v : ℝ → N → ℝ) (hv : BryantBlueprint.LocalAdjointRow G a T (Φ p).val v)
    {R : ℝ} (hR : 0 < R) :
    let w := fun s => (Subtype.val : U → M).extend (fun z : U => v s (Φ z).val) 0
    TendstoUniformlyOn
      (fun τ (u : TangentSpace I p.val) => (4 * Real.pi * τ) ^
        ((Module.finrank ℝ E : ℝ)/2) * w (T-τ) (expMap (g T) p.val (Real.sqrt τ • u)))
      (fun u => Real.exp (-(g T).inner p.val u u / 4))
      (𝓝[Ioc (0 : ℝ) (T-a)] 0) {u | (g T).inner p.val u u ≤ R^2} := by
  classical
  intro w
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨C,hC,hpC,hCU⟩ := exists_compact_subset U.isOpen p.property
  let basis := stdOrthonormalBasis ℝ E
  obtain ⟨ε,hε,gext,hgext,heq,Q,hQ,_,hQU,d,hz⟩ :=
    HeatParametrix.exists_compact_prototype_atlas basis g ha.le hg U.isOpen hC hCU
  have hKJ : Icc a T ⊆ Ioo (a-ε/2) (T+ε/2) := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hgloc : MetricFamilyLocallySmoothOn gext a T := by
    intro z hz
    have hz' : z ∈ Ioo (a-ε) (T+ε) ×ˢ univ :=
      ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,mem_univ _⟩
    exact ⟨_,(isOpen_Ioo.prod isOpen_univ).mem_nhds hz',fun q => (gext q.1).inner q.2,
      hgext,fun _ _ _ => rfl⟩
  let n := Module.finrank ℝ E
  have hn : -1 < (n : ℝ) - (Module.finrank ℝ E : ℝ)/2 := by
    have hpos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (NeZero.pos _)
    dsimp only [n]
    linarith
  obtain ⟨A,_,hcomp⟩ := compact_parametrix_bound_of_localAdjointRow basis gext G d ha hKJ
    hgloc hG U V Φ (fun r hr => by rw [heq r hr]; exact hmetric r hr) hQ hQU hz
    (Φ p).val v hv n hn
  have he := heq T ⟨ha.le,le_rfl⟩
  rw [← he]
  apply fixedPole_gaussian_limit basis gext d U p (hKJ ⟨ha.le,le_rfl⟩)
    (mem_interior_iff_mem_nhds.mp hpC) hCU w n (A := A) _ hR
  intro y hy s hs
  have hb := hcomp y hy s hs
  dsimp only at hb
  rw [Subtype.val_injective.extend_apply,Φ.symm_apply_apply] at hb
  simpa only [w,Subtype.val_injective.extend_apply] using hb

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
