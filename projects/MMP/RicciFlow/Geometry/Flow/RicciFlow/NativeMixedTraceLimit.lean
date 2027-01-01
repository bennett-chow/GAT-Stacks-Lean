/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactTrials
import RicciFlow.Analysis.Complex.SchwarzPotentialRealization

/-! # Mixed trace convergence under the local metric limit -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The trace is raised using the source metric in the first slot. -/
def nativeMixedTrace (g k : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) : ℝ :=
  MixedTrace.complexTrace g (ComplexManifold.canonicalFundamentalForm k) x

/-- Freeze at b on the full original source. The limit metric is defined
only on W. No derivatives at the terminal time or on its complement occur. -/
def nativeMixedTraceLimitContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (T : ℝ) (W : TopologicalSpace.Opens M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) W) (τ : ℝ → M → ℝ),
    let g := S.family.metric
    (∀ᶠ b in 𝓝[<] T, CanonicalKahler.Hermitian (g b)) →
    CanonicalKahler.Hermitian h → nativeTerminalMetricLimit S T W h →
    (∀ r ∈ D.regular, ∀ x : W, τ r x = nativeMixedTrace ((g r).restrictOpen W) h x) →
    (∀ b, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => nativeMixedTrace (g p.1) (g b) p.2) (D.regular ×ˢ univ)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => τ p.1 p.2) (D.regular ×ˢ (W : Set M)) ∧
    ∀ r ∈ D.regular, ∀ x : W,
      Tendsto (fun b => nativeMixedTrace (g r) (g b) x.val) (𝓝[<] T) (𝓝 (τ r x))

open ComplexManifold
open private trace_eq_orthonormal_sum from
  RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
local notation "II" => 𝓘(ℝ, E)
variable {D : RealTimeInterval}

omit [T2Space M] [SigmaCompactSpace M] in
private lemma mixed_sum (g k : SmoothRiemannianMetric II M)
    (hk : CanonicalKahler.Hermitian k) (x : M)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace II x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0) :
    nativeMixedTrace g k x = (∑ i, k.inner x (b i) (b i)) / 2 := by
  unfold nativeMixedTrace MixedTrace.complexTrace MixedTrace.realTrace
  rw [trace_eq_orthonormal_sum g x b hb]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [MixedTrace.inner_raisedEndomorphism, canonicalFundamentalForm_apply k hk, hk]

omit [SigmaCompactSpace M] in
private lemma mixed_diagonal (S : SolutionOn (I := II) (M := M) D)
    {T : ℝ} (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W)
    (hm : nativeTerminalMetricLimit S T W h) (x : W) (v : TangentSpace II x) :
    Tendsto (fun b => (S.family.metric b).inner x.val v v) (𝓝[<] T)
      (𝓝 (h.inner x v v)) := by
  let L := h.inner x v v
  have hl : 0 ≤ L := metric_inner_self_nonneg h x v
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε / (L + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have he' : δ * L < ε := by
    have hδ : δ * (L + 1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith only [hd, hδ]
  filter_upwards [hm {x} isCompact_singleton δ hd] with b hb
  obtain ⟨ha, hc⟩ := inner_bounds_of_metricTensorErrorNorm_le
    ((S.family.metric b).restrictOpen W) h hb x (mem_singleton _) v
  change dist (((S.family.metric b).restrictOpen W).inner x v v) L < ε
  rw [Real.dist_eq, abs_lt]
  change (1 - δ) * L ≤ _ at ha
  change _ ≤ (1 + δ) * L at hc
  constructor <;> linarith only [ha, hc, he']

omit [SigmaCompactSpace M] in
private lemma mixed_fixed (S : SolutionOn (I := II) (M := M) D)
    {T : ℝ} (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W)
    (hg : ∀ᶠ b in 𝓝[<] T, CanonicalKahler.Hermitian (S.family.metric b))
    (hh : CanonicalKahler.Hermitian h) (hm : nativeTerminalMetricLimit S T W h)
    (r : ℝ) (x : W) :
    Tendsto (fun b => nativeMixedTrace (S.family.metric r) (S.family.metric b) x.val)
      (𝓝[<] T) (𝓝 (nativeMixedTrace ((S.family.metric r).restrictOpen W) h x)) := by
  let g := S.family.metric r
  let e := smoothOrthoFrameBasis (g.restrictOpen W) x
  have ho : ∀ i j, (g.restrictOpen W).inner x (e i) (e j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame]
      using CurvedMapEnergy.frame_orthonormal (g.restrictOpen W) x i j
  rw [mixed_sum (g.restrictOpen W) h hh x e ho]
  have ht : Tendsto
      (fun b => ∑ i, (S.family.metric b).inner x.val (e i) (e i)) (𝓝[<] T)
      (𝓝 (∑ i, h.inner x (e i) (e i))) :=
    tendsto_finsetSum _ fun i _ => mixed_diagonal S W h hm x (e i)
  apply (ht.div_const 2).congr'
  filter_upwards [hg] with b hb
  exact (mixed_sum g (S.family.metric b) hb x.val e ho).symm

/-- Freeze the second metric and pass to its regular limit in a fixed frame. -/
theorem native_mixed_trace_limit (S : SolutionOn (I := II) (M := M) D) :
    nativeMixedTraceLimitContract S := by
  classical
  intro hS T W h τ g hg hh hm he
  refine ⟨fun b => SchwarzPotential.complexTrace_joint_contMDiffOn g D.regular
    D.regular_isOpen (fun z i j => hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) Subset.rfl z i j) (canonicalFundamentalForm (g b)), ?_, ?_⟩
  · let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    let : IsManifold II 1 M := IsManifold.of_le (n := ∞) (by decide)
    let : IsManifold II 1 W := IsManifold.of_le (n := ∞) (by decide)
    let sw := solutionOnRestrictOpen S W
    have hw := metricFamilySmoothOn_restrictOpen S hS W
    have ht := SchwarzPotential.complexTrace_joint_contMDiffOn sw.family.metric D.regular
      D.regular_isOpen (fun z i j => hw.chartGramMatrix_contDiffOn
        (G := sw.family) Subset.rfl z i j) (canonicalFundamentalForm h)
    intro p hp
    let L (z : ℝ × M) : W := if a : z.2 ∈ W then ⟨z.2, a⟩ else ⟨p.2, hp.2⟩
    let A := D.regular ×ˢ (W : Set M)
    have hL : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod II) II ∞ L A p := by
      apply (ContMDiffWithinAt.subtypeVal_comp_iff W L A p).mp
      apply contMDiffWithinAt_snd.congr
      · intro z hz
        simp [L, show z.2 ∈ W from hz.2]
      · simp [L, show p.2 ∈ W from hp.2]
    have hm' : MapsTo (fun z => (z.1, L z)) A (D.regular ×ˢ univ) :=
      fun _ hz => ⟨hz.1, mem_univ _⟩
    have hc := (ht _ (hm' hp)).comp p (contMDiffWithinAt_fst.prodMk hL) hm'
    have hu : ∀ z ∈ A, τ z.1 z.2 =
        nativeMixedTrace (sw.family.metric z.1) h (L z) := by
      intro z hz
      change τ z.1 z.2 = nativeMixedTrace ((g z.1).restrictOpen W) h (L z)
      simpa only [L, dite_eq_left (show z.2 ∈ W from hz.2)] using
        he z.1 hz.1 ⟨z.2, hz.2⟩
    exact hc.congr hu (hu p hp)
  · intro r hr x
    rw [he r hr x]
    exact mixed_fixed S W h hg hh hm r x

end DifferentialGeometry.PDE.RicciFlow
end
