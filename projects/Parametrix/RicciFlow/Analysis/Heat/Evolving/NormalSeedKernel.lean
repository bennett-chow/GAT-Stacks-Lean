/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixReferenceGaussian
import RicciFlow.Analysis.Integration.Measure.RiemannianGaussianSeed

/-!
# The actual causal seed and its genuine spacetime row integrability

The original finite parametrix is reordered into later-endpoint-first form
and zero-truncated only outside the closed carrier and positive-gap domain.
The diagonal singularity does not require a pointwise bound on the seed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual seed, later endpoint first, on the strict positive-gap closed carrier. -/
def normalSeedKernelOnSlab (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ)
    (a z : ℝ) (p q : ℝ × M) : ℝ :=
  {w : (ℝ × M) × (ℝ × M) | w.1.1 ∈ Icc a z ∧ w.2.1 ∈ Icc a z ∧ w.2.1 < w.1.1}.indicator
    (fun w => normalParametrix g ψ D ρ N w.2.1 (w.1.1, w.2.2, w.1.2)) (p, q)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The causal seed retains every original positive-gap parametrix value on the carrier. -/
theorem normalSeedKernelOnSlab_eq (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ)
    {a z : ℝ} (p q : ℝ × M) (hp : p.1 ∈ Icc a z) (hq : q.1 ∈ Icc a z)
    (hqp : q.1 < p.1) : normalSeedKernelOnSlab g ψ D ρ N a z p q =
      normalParametrix g ψ D ρ N q.1 (p.1, q.2, p.2) := by
  apply indicator_of_mem
  exact ⟨hp, hq, hqp⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The actual seed is zero on every nonpositive time gap. -/
theorem normalSeedKernelOnSlab_causal (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ)
    (a z : ℝ) (p q : ℝ × M) (hpq : p.1 ≤ q.1) :
    normalSeedKernelOnSlab g ψ D ρ N a z p q = 0 := by
  apply indicator_of_notMem
  exact fun h => (not_lt.mpr hpq) h.2.2

omit [I.Boundaryless] [T2Space M] in
/-- Joint measurability of the actual seed follows from original parametrix
smoothness on the positive-gap carrier; no diagonal boundedness is assumed. -/
theorem NormalParametrixAtlas.seedKernelOnSlab_measurable
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {a z : ℝ} (hKJ : Icc a z ⊆ J) :
    Measurable (Function.uncurry
      (normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z)) := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let S : Set ((ℝ × M) × (ℝ × M)) :=
    {w | w.1.1 ∈ Icc a z ∧ w.2.1 ∈ Icc a z ∧ w.2.1 < w.1.1}
  have hS : MeasurableSet S :=
    (measurable_fst.fst measurableSet_Icc).inter
      ((measurable_snd.fst measurableSet_Icc).inter
        (measurableSet_lt measurable_snd.fst measurable_fst.fst))
  have hc : ContinuousOn (fun w : (ℝ × M) × (ℝ × M) =>
      normalParametrix g d.coefficients d.domain d.radius N w.2.1
        (w.1.1, w.2.2, w.1.2)) S := by
    have h := (contMDiffOn_normalParametrix g d.coefficients d.isOpen_domain d.base
      d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero).continuousOn
    exact h.comp (continuous_snd.fst.prodMk
      (continuous_fst.fst.prodMk (continuous_snd.snd.prodMk continuous_fst.snd))).continuousOn
      (fun w hw => ⟨hw.2.2, d.full_base _ (hKJ hw.1) _⟩)
  have he : Function.uncurry
      (normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z) =
      S.piecewise (fun w => normalParametrix g d.coefficients d.domain d.radius N w.2.1
        (w.1.1, w.2.2, w.1.2)) (fun _ => 0) := by
    funext w
    change S.indicator (fun w => normalParametrix g d.coefficients d.domain d.radius N w.2.1
      (w.1.1, w.2.2, w.1.2)) w = _
    by_cases hw : w ∈ S <;> simp [Set.indicator, Set.piecewise, hw]
  rw [he]
  exact hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hS

variable [PreconnectedSpace M] [NeZero (Module.finrank ℝ E)]

/-- Every finite actual parametrix order has a genuinely integrable spacetime
seed row, including the terminal face, with no global seed norm bound. -/
theorem NormalParametrixAtlas.seedKernelOnSlab_row_integrable
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) (N : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {t : ℝ} (ht : t ∈ Icc a z) (x : M) :
    Integrable (normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z (t, x))
      (riemannianSpacetimeMeasure q g a z) := by
  have hloc : LocallySmoothOn g (Icc a z) := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds
      ⟨hJJ₀ (hKJ hp.1), mem_univ _⟩, fun z => (g z.1).inner z.2,
      hg, fun _ _ _ => rfl⟩
  obtain ⟨B, hB, c, hc, hb⟩ := d.reference_gaussian_bounds b g N (ht.1.trans ht.2) hKJ hloc q
  apply integrable_riemannianSpacetime_of_gaussian_bound q g hJ₀ hg (hKJ.trans hJJ₀)
    hc (zero_le_one.trans hB) ht.2 x _
    ((d.seedKernelOnSlab_measurable b g (fun _ _ => 0) N hKJ).comp
      (measurable_const.prodMk measurable_id))
  · intro r _hr htr y
    exact normalSeedKernelOnSlab_causal g d.coefficients d.domain d.radius N a z (t, x) (r, y) htr
  · intro r hr hrt y
    change ‖normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z (t, x) (r, y)‖ ≤ _
    rw [normalSeedKernelOnSlab_eq g d.coefficients d.domain d.radius N (t, x) (r, y) ht hr hrt,
      Real.norm_eq_abs]
    have h := (hb r t hr.1 hrt ht.2 x y).1
    simpa only [riemannianGaussian, riemannianEDistOf_comm] using h

end HeatParametrix
