/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGeneratorLimit
import RicciFlow.Analysis.Calculus.RightEndpoint

/-!
# The actual parametrix generator at the initial diagonal

Set the zero-gap action to the identity observation, leaving every positive-gap
value unchanged. For finite C^(m+2) input and N>=1, its genuine one-sided
Banach derivative is the canonical initial generator. A common constant gives
the first-order time-gap estimate on the original compact time slab.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Calculus
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual retained observation curve at gap h, with only its value at
h=0 set to the actual input observation. -/
def NormalParametrixAtlas.initialChartJetCurve
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (s : ℝ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ℝ → FiniteChartJetSpace d.cores m :=
  Function.update
    (fun h => d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous (s + h)) 0
    (finiteChartJetObservation d.cores m φ hφ)

/-- The extended action has exactly the identity observation at zero gap. -/
theorem NormalParametrixAtlas.initialChartJetCurve_zero
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (s : ℝ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    d.initialChartJetCurve b g Q hJ N m s φ hφ 0 =
      finiteChartJetObservation d.cores m φ hφ := Function.update_self _ _ _

/-- At positive gap this is the actual original parametrix observation. -/
theorem NormalParametrixAtlas.initialChartJetCurve_pos
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (s : ℝ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    {h : ℝ} (hh : 0 < h) (ht : s + h ∈ J)
    (hU : ContMDiff I 𝓘(ℝ, ℝ) m
      (normalParametrixOperator g d.coefficients d.domain d.radius N s (s + h) φ)) :
    d.initialChartJetCurve b g Q hJ N m s φ hφ h =
      finiteChartJetObservation d.cores m _ hU := by
  rw [initialChartJetCurve, Function.update_of_ne hh.ne']
  exact d.operatorChartJetCurve_eq b g Q hJ N m s φ hφ.continuous ht (by linarith) hU

/-- The actual positive-gap action and its actual later-time chart derivative
have the expected right limits at each fixed admissible base time. -/
theorem NormalParametrixAtlas.tendsto_operator_chartJet_generator
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    {K : Set ℝ} (hK : IsCompact K) (hcK : Convex ℝ K) (hKJ : K ⊆ J) (N m : ℕ) (hN : 1 ≤ N)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ)
    (s : ℝ) (hs : s ∈ K) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hstay : ∀ h ∈ Icc (0 : ℝ) h₀, s + h ∈ K) :
    ∃ hAs : ContMDiff I 𝓘(ℝ, ℝ) m (laplacianSubPotential (g s) (Q s) φ),
      Tendsto
        (fun h => d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous (s + h))
        (𝓝[>] (0 : ℝ)) (𝓝 (finiteChartJetObservation d.cores m φ (hφ.of_le (by simp)))) ∧
      Tendsto
        (fun h => deriv (d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous) (s + h))
        (𝓝[>] (0 : ℝ)) (𝓝 (finiteChartJetObservation d.cores m _ hAs)) := by
  classical
  let : NormedAddCommGroup (FiniteChartJetSpace d.cores m) := by
    dsimp only [FiniteChartJetSpace]
    infer_instance
  have hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ := hφ.of_le (by simp)
  have hQs : ContMDiff I 𝓘(ℝ, ℝ) m (Q s) := by
    rw [← contMDiffOn_univ]
    exact (hQ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ => ⟨hJJ₀ (hKJ hs), mem_univ _⟩)).of_le (by simp)
  have hAs := contMDiff_laplacianSubPotential (g s) m hQs hφ
  let f (h : ℝ) := d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous (s + h)
  let f' (h : ℝ) := deriv (d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous) (s + h)
  let v := finiteChartJetObservation d.cores m φ hφm
  let w := finiteChartJetObservation d.cores m _ hAs
  let z : Icc (0 : ℝ) h₀ := ⟨0, ⟨le_rfl, hh₀.le⟩⟩
  let l := 𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] z
  let : CompactSpace ({s} : Set ℝ) := isCompact_iff_compactSpace.mp isCompact_singleton
  have hSK : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ r ∈ ({s} : Set ℝ), r ∈ K ∧ r + h ∈ K := by
    intro h hh r hr
    have hr' : r = s := mem_singleton_iff.mp hr
    subst r
    exact ⟨hs, hstay h hh⟩
  have hSJ : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ r ∈ ({s} : Set ℝ), r ∈ J ∧ r + h ∈ J :=
    fun h hh r hr => ⟨hKJ (hSK h hh r hr).1, hKJ (hSK h hh r hr).2⟩
  have hpos : ∀ᶠ h : Icc (0 : ℝ) h₀ in l, 0 < h.val := self_mem_nhdsWithin
  have hvsub : Tendsto (fun h : Icc (0 : ℝ) h₀ => f h.val) l (𝓝 v) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hl := d.strong_limit b g hg Q hJ hJJ₀ N m hh₀ hSJ φ hφm ε hε
    filter_upwards [hl, hpos] with h hl hp
    obtain ⟨hU, hn⟩ := hl ⟨s, mem_singleton _⟩
    change dist (d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous (s + h.val)) v < ε
    rw [dist_eq_norm, d.operatorChartJetCurve_eq b g Q hJ N m s φ hφ.continuous
      (hKJ (hstay h.val h.property)) (by linarith) hU]
    exact hn
  have hwsub : Tendsto (fun h : Icc (0 : ℝ) h₀ => f' h.val) l (𝓝 w) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hc : IsCompact (range (fun _ : Unit =>
        finiteChartJetObservation d.cores (m + 2) φ hφ)) := (finite_range _).isCompact
    have hl := d.compact_input_generator_limit b g hJ₀ hg Q hQ hJ hJJ₀
      hK hcK hKJ N m hN hh₀ hSK (fun _ : Unit => φ) (fun _ => hφ) hc ε hε
    filter_upwards [hl] with h hl
    obtain ⟨hR, hAs', hd, hn⟩ := hl ⟨s, mem_singleton _⟩ ()
    change dist (deriv (d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous)
      (s + h.val)) w < ε
    have hde := HasDerivAt.deriv (𝕜 := ℝ) (F := FiniteChartJetSpace d.cores m) hd
    rw [dist_eq_norm, hde]
    exact hn
  have hv : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 v) := (tendsto_nhdsGT_iff_Icc hh₀).mpr hvsub
  have hw : Tendsto f' (𝓝[>] (0 : ℝ)) (𝓝 w) := (tendsto_nhdsGT_iff_Icc hh₀).mpr hwsub
  exact ⟨hAs, hv, hw⟩

/-- A common bound for the actual derivative after translating later time to gap. -/
theorem NormalParametrixAtlas.gap_derivative_bounds
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    {K : Set ℝ} (hK : IsCompact K) (hcK : Convex ℝ K) (hKJ : K ⊆ J) (N m : ℕ) :
    ∃ C ≥ 1, ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ,
      ∀ s ∈ K, ∀ h > 0, s + h ∈ K →
        HasDerivAt
          (fun r => d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous (s + r))
          (deriv (d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous) (s + h)) h ∧
        ‖deriv (d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous) (s + h)‖ ≤
          C * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖ := by
  classical
  let : NormedAddCommGroup (FiniteChartJetSpace d.cores m) := by
    dsimp only [FiniteChartJetSpace]
    infer_instance
  obtain ⟨C, hC, hb⟩ := d.generator_bounds b g hJ₀ hg Q hQ hJ hJJ₀ hK hcK hKJ N m
  refine ⟨C, hC, ?_⟩
  intro φ hφ s hs h hh ht
  obtain ⟨_, hR, _, hd, hn, _⟩ := hb φ hφ s hs (s + h) ht (by linarith)
  have hde := HasDerivAt.deriv (𝕜 := ℝ) (F := FiniteChartJetSpace d.cores m) hd
  have hshift := HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℝ)
    (F := FiniteChartJetSpace d.cores m) h hd ((hasDerivAt_id h).const_add s)
  simp only [one_smul] at hshift
  constructor
  · rw [hde]
    exact hshift
  · rw [hde]
    exact hn

/-- The diagonal identity extension has the genuine one-sided canonical generator,
and a uniform first-order gap bound for every actual finite C^(m+2) input. -/
theorem NormalParametrixAtlas.initial_generator_and_gap_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    {K : Set ℝ} (hK : IsCompact K) (hcK : Convex ℝ K) (hKJ : K ⊆ J) (N m : ℕ) (hN : 1 ≤ N) :
    ∃ C ≥ 1, ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ,
      ∀ s ∈ K, ∀ h₀ > 0, (∀ h ∈ Icc (0 : ℝ) h₀, s + h ∈ K) →
      ∃ hAs : ContMDiff I 𝓘(ℝ, ℝ) m (laplacianSubPotential (g s) (Q s) φ),
        HasDerivWithinAt
          (d.initialChartJetCurve b g Q hJ N m s φ (hφ.of_le (by simp)))
          (finiteChartJetObservation d.cores m _ hAs) (Ici 0) 0 ∧
        ∀ h ∈ Icc (0 : ℝ) h₀,
          ‖d.initialChartJetCurve b g Q hJ N m s φ (hφ.of_le (by simp)) h -
              finiteChartJetObservation d.cores m φ (hφ.of_le (by simp))‖ ≤
            C * h * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖ := by
  classical
  let : NormedAddCommGroup (FiniteChartJetSpace d.cores m) := by
    dsimp only [FiniteChartJetSpace]
    infer_instance
  obtain ⟨C, hC, hb⟩ := d.gap_derivative_bounds b g hJ₀ hg Q hQ hJ hJJ₀ hK hcK hKJ N m
  refine ⟨C, hC, ?_⟩
  intro φ hφ s hs h₀ hh₀ hstay
  have hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ := hφ.of_le (by simp)
  obtain ⟨hAs, hv, hw⟩ := d.tendsto_operator_chartJet_generator b g hJ₀ hg Q hQ hJ hJJ₀
    hK hcK hKJ N m hN φ hφ s hs hh₀ hstay
  let f (h : ℝ) := d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous (s + h)
  let f' (h : ℝ) := deriv (d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous) (s + h)
  let v := finiteChartJetObservation d.cores m φ hφm
  let P := ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖
  have hdb (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) h₀) :
      HasDerivAt f (f' h) h ∧ ‖f' h‖ ≤ C * P :=
    hb φ hφ s hs h hh.1 (hstay h ⟨hh.1.le, hh.2⟩)
  have he := hasDerivWithinAt_update_of_right_limits hh₀
    (fun h hh => (hdb h (Ioo_subset_Ioc_self hh)).1) hv hw
  refine ⟨hAs, he, ?_⟩
  intro h hh
  rcases eq_or_lt_of_le hh.1 with rfl | hp
  · simp only [initialChartJetCurve, Function.update_self, sub_self, norm_zero, mul_zero, zero_mul]
    exact le_rfl
  · change ‖Function.update f 0 v h - v‖ ≤ _
    rw [Function.update_of_ne hp.ne']
    have hn := norm_sub_le_mul_sub_of_right_limits hh₀ (fun h hh => (hdb h hh).1)
      hv hw (fun h hh => (hdb h hh).2) h ⟨hp, hh.2⟩
    calc
      _ ≤ (C * P) * (h - 0) := hn
      _ = C * h * P := by ring

/-- The actual mass action has initial one-sided derivative -Q_s, and its
positive-gap time derivatives converge to this same actual potential function. -/
theorem NormalParametrixAtlas.initial_mass_generator
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    {K : Set ℝ} (hK : IsCompact K) (hcK : Convex ℝ K) (hKJ : K ⊆ J) (N m : ℕ) (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ K) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hstay : ∀ h ∈ Icc (0 : ℝ) h₀, s + h ∈ K) :
    ∃ hQs : ContMDiff I 𝓘(ℝ, ℝ) m (Q s),
      HasDerivWithinAt
        (d.initialChartJetCurve b g Q hJ N m s (fun _ => 1) contMDiff_const)
        (finiteChartJetObservation d.cores m (fun x => -Q s x) hQs.neg) (Ici 0) 0 ∧
      Tendsto
        (fun h => deriv (d.operatorChartJetCurve b g Q hJ N m s (fun _ => 1)
          continuous_const) (s + h))
        (𝓝[>] (0 : ℝ))
        (𝓝 (finiteChartJetObservation d.cores m (fun x => -Q s x) hQs.neg)) := by
  have hQs : ContMDiff I 𝓘(ℝ, ℝ) m (Q s) := by
    rw [← contMDiffOn_univ]
    exact (hQ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ => ⟨hJJ₀ (hKJ hs), mem_univ _⟩)).of_le (by simp)
  obtain ⟨_, _, hb⟩ := d.initial_generator_and_gap_bound b g hJ₀ hg Q hQ hJ hJJ₀
    hK hcK hKJ N m hN
  obtain ⟨hAs, hd, _⟩ := hb (fun _ => 1) contMDiff_const s hs h₀ hh₀ hstay
  obtain ⟨hAs', _, hl⟩ := d.tendsto_operator_chartJet_generator b g hJ₀ hg Q hQ hJ hJJ₀
    hK hcK hKJ N m hN (fun _ => 1) contMDiff_const s hs hh₀ hstay
  have he : laplacianSubPotential (g s) (Q s) (fun _ => 1) = fun x => -Q s x := by
    rw [laplacianSubPotential_const]
    funext x
    exact mul_one _
  have ho := finiteChartJetObservation_congr d.cores m hAs hQs.neg he
  rw [ho] at hd
  have ho' := finiteChartJetObservation_congr d.cores m hAs' hQs.neg he
  rw [ho'] at hl
  exact ⟨hQs, hd, hl⟩

end HeatParametrix
