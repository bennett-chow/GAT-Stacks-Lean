/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixJointTimes
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixJetGenerator
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlasOperators
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorAlgebra
import RicciFlow.Analysis.Manifold.ChartJetFamily
import RicciFlow.Analysis.Manifold.ChartJetSub

/-!
# Positive-gap continuity with moving actual inputs

Both time variables and the input parameter vary. Exactly the finite input
order is retained, with no parameter derivative or compactness of all inputs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private theorem continuous_of_uniform_input_difference
    {X P V W : Type*} [TopologicalSpace X] [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    (F : X → P → V) (f : P → W) (hf : Continuous f) (A : ℝ)
    (ht : ∀ p, Continuous (fun x => F x p))
    (hb : ∀ x p r, ‖F x p - F x r‖ ≤ A * ‖f p - f r‖) :
    Continuous (fun z : X × P => F z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z₀
  change Tendsto (fun z : X × P => F z.1 z.2) (𝓝 z₀) (𝓝 (F z₀.1 z₀.2))
  have htime : Tendsto (fun z : X × P => F z.1 z₀.2) (𝓝 z₀) (𝓝 (F z₀.1 z₀.2)) :=
    ((ht z₀.2).comp continuous_fst).tendsto z₀
  have hin : Tendsto (fun z : X × P => ‖f z.2 - f z₀.2‖) (𝓝 z₀) (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using
      (((hf.comp continuous_snd).tendsto z₀).sub (tendsto_const_nhds (x := f z₀.2))).norm
  have hdif : Tendsto (fun z : X × P => F z.1 z.2 - F z.1 z₀.2) (𝓝 z₀) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun z : X × P => norm_nonneg (F z.1 z.2 - F z.1 z₀.2))
      (fun z : X × P => hb z.1 z.2 z₀.2)
    simpa only [mul_zero] using (tendsto_const_nhds (x := A)).mul hin
  simpa only [sub_add_cancel, zero_add] using hdif.add htime

/-- On a compact positive-gap time set, the actual finite-observation output
is continuous jointly in both times and a continuously varying actual C^m input.
The input parameter space is arbitrary and its observation image need not be
compact. No derivative of the input with respect to that parameter is used. -/
theorem NormalParametrixAtlas.continuous_operatorJetCurve_movingInput
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ J)
    (hCpos : ∀ t ∈ C, t.1 < t.2)
    {P : Type*} [TopologicalSpace P]
    (φ : P → M → ℝ) (hφ : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (φ p))
    (hc : Continuous (fun p => finiteChartJetObservation d.cores m (φ p) (hφ p))) :
    Continuous (fun z : C × P => d.operatorJetCurve b g Q hJ N m z.1.val.1
      (φ z.2) (hφ z.2).continuous z.1.val.2) := by
  classical
  obtain ⟨A, _, _, _, hb⟩ := d.global_bounds b g hJ₀ hg Q hQ hJ hJJ₀ N m hC hCJ
  let U (t : C) (p : P) := normalParametrixOperator g d.coefficients d.domain d.radius N
    t.val.1 t.val.2 (φ p)
  have hU (t : C) (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m (U t p) :=
    (hb (φ p) (hφ p) t.val t.property (hCpos t.val t.property)).2.choose
  let F (t : C) (p : P) := finiteChartJetObservation d.cores m (U t p) (hU t p)
  have hval (t : C) (p : P) : d.operatorJetCurve b g Q hJ N m t.val.1
      (φ p) (hφ p).continuous t.val.2 = F t p := by
    obtain ⟨_, hv⟩ := d.operatorJetCurve_of_mem b g Q hJ N m t.val.1 (φ p)
      (hφ p).continuous (hCJ t.property).2 (hCpos t.val t.property)
    exact hv
  simp_rw [hval]
  have hfixed (p : P) : Continuous (fun t : C => F t p) := by
    let T : Set (ℝ × ℝ) := (J ×ˢ J) ∩ {t : ℝ × ℝ | t.1 < t.2}
    have hT : IsOpen T := (hJ.prod hJ).inter (isOpen_lt continuous_fst continuous_snd)
    have hs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : (ℝ × ℝ) × M => normalParametrixOperator g d.coefficients d.domain
          d.radius N z.1.1 z.1.2 (φ p) z.2) (T ×ˢ univ) := by
      have hfirst : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun z : (ℝ × ℝ) × M => z.1.1) := contDiff_fst.contMDiff.comp contMDiff_fst
      have hsecond : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun z : (ℝ × ℝ) × M => z.1.2) := contDiff_snd.contMDiff.comp contMDiff_fst
      exact (d.contMDiffOn_operator_joint_times b g hg Q hJ hJJ₀ N
        (φ p) (hφ p).continuous).comp
        ((hfirst.prodMk hsecond).prodMk contMDiff_snd).contMDiffOn (fun _ hz => hz)
    exact continuous_finiteChartJetObservation_of_joint_contMDiffOn d.cores m hT
      (fun t ht => ⟨hCJ ht, hCpos t ht⟩)
      (fun t => normalParametrixOperator g d.coefficients d.domain d.radius N t.1 t.2 (φ p))
      hs (fun t => hU t p)
  have hdiff (t : C) (p r : P) : ‖F t p - F t r‖ ≤ A *
      ‖finiteChartJetObservation d.cores m (φ p) (hφ p) -
        finiteChartJetObservation d.cores m (φ r) (hφ r)‖ := by
    have hp := hb (φ p) (hφ p) t.val t.property (hCpos t.val t.property)
    have hr := hb (φ r) (hφ r) t.val t.property (hCpos t.val t.property)
    obtain ⟨_, hD, _, hnorm, _⟩ := hb (φ p - φ r) ((hφ p).sub (hφ r))
      t.val t.property (hCpos t.val t.property)
    have he := normalParametrixOperator_sub g d.coefficients d.domain d.radius N
      t.val.1 t.val.2 (φ p) (φ r) (fun x => (hp.1 x).1) (fun x => (hr.1 x).1)
    have heq : F t p - F t r = finiteChartJetObservation d.cores m
        (normalParametrixOperator g d.coefficients d.domain d.radius N
          t.val.1 t.val.2 (φ p - φ r)) hD := by
      change finiteChartJetObservation d.cores m (U t p) (hU t p) -
        finiteChartJetObservation d.cores m (U t r) (hU t r) = _
      rw [← finiteChartJetObservation_sub d.cores m (U t p) (U t r) (hU t p) (hU t r)]
      exact finiteChartJetObservation_congr d.cores m ((hU t p).sub (hU t r)) hD he.symm
    rw [heq]
    simpa only [finiteChartJetObservation_sub d.cores m (φ p) (φ r) (hφ p) (hφ r)]
      using hnorm
  exact continuous_of_uniform_input_difference F
    (fun p => finiteChartJetObservation d.cores m (φ p) (hφ p)) hc A hfixed hdiff

end HeatParametrix
