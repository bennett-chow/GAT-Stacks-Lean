/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedHeatPhysicalSlab

/-! # Smooth compactness of converging caloric functions on a fixed regular Ricci slab -/
noncomputable section
open Set Metric Filter Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic RicciFlow.Geometry.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Geometry.Flow.Compactness
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- Compact convergence of genuine caloric functions on a fixed regular Ricci-flow
slab determines a smooth caloric limit and a subsequence converging in all local jets.
No bound on earlier initial data or on the entire spatial chart is required. -/
theorem closedRegularChart_caloric_limit_of_compact_convergence
    (W : Opens M) [Nonempty W] [SigmaCompactSpace W] {l h : ℝ} (hl : l < h)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) W)
    (hg : IsSolutionOn ({ base.metric := g } : SolutionOn (RealTimeInterval.closed l h hl.le)))
    (f : ℕ → ℝ × M → ℝ) (v : ℝ × M → ℝ)
    (hf : ∀ n, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n) (Ioo l h ×ˢ (W : Set M)))
    (hPDE : ∀ n, ∀ t ∈ Ioo l h, ∀ x : W, HasDerivAt (fun s => f n (s,x.val))
      (laplacian (LeviCivita (g t)) (g t) (fun y : W => f n (t,y.val)) x) t)
    (loc : ∀ C ⊆ Ioo l h ×ˢ (W : Set M), IsCompact C → TendstoUniformlyOn f v atTop C) :
    let D := Ioo l h ×ˢ (W : Set M)
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ v D ∧
      (∀ t ∈ Ioo l h, ∀ x : W, HasDerivAt (fun s => v (s,x.val))
        (laplacian (LeviCivita (g t)) (g t) (fun y : W => v (t,y.val)) x) t) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ c : OpenPartialHomeomorph (ℝ × M) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
          ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ).prod 𝓘(ℝ, E))
            ∞ c.symm c.target → MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
              (fun n z => f (σ n) (c.symm z)) (fun z => v (c.symm z)) := by
  intro D
  let θ := closedForwardTime h (h - l)
  have hwindow : θ ⁻¹' Ioo 0 (h - l) = Ioo l h := by
    ext s
    change (0 < (h - l)-(h-s) ∧ (h - l)-(h-s) < h-l) ↔ (l < s ∧ s < h)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have htime {τ : ℝ} (hτ : τ ∈ Ioo 0 (h - l)) : θ.symm τ ∈ Ioo l h := by
    change l < h-((h - l)-τ) ∧ h-((h - l)-τ) < h
    constructor <;> linarith [hτ.1,hτ.2]
  have hf' (n : ℕ) : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n)
      ((θ ⁻¹' Ioo 0 (h - l)) ×ˢ (W : Set M)) := by rw [hwindow]; exact hf n
  have hEq (n : ℕ) (τ : ℝ) (hτ : τ ∈ Ioo 0 (h - l)) (x : W) :
      HasDerivAt (fun s => f n (θ.symm s, x.val))
        (laplacian (LeviCivita (g (θ.symm τ))) (g (θ.symm τ))
          (fun y : W => f n (θ.symm τ, y.val)) x) τ := by
    have hc := (hPDE n _ (htime hτ) x).comp τ
      (((hasDerivAt_id' τ).const_sub (h - l)).const_sub h)
    simpa only [θ, closedForwardTime_symm_apply, Function.comp_def, one_mul, mul_one, neg_neg]
      using hc
  have coef := closedForward_coefficient_time_reversal W
    (parabolicCoefficientConvergence_of_ricci_flow_solutions hl W (fun _ => g) g
      (fun _ => hg) hg (g l) (fun C _ d η pos => ⟨0, fun _ _ t _ => by
        simpa only [metricDerivNormSupOn_self] using pos⟩))
  obtain ⟨σ,u,hσ,hu,conv,_,jets,heat,_⟩ := exists_smooth_limit_of_parabolic_family W θ
    (contDiff_closedForwardTime h _) (contDiff_closedForwardTime_symm h _) (sub_pos.mpr hl)
    coef f hf' (fun n t ht x => by
      simpa only [θ,closedForwardTime_symm_apply,zero_mul,add_zero] using hEq n t ht x) (by
      intro p a₀ a b R r x₀ ha₀ h₁ hab hb hR hR' hr hball
      let c := timeSpacetimeChart 𝓘(ℝ, E) θ W p
      let A := Icc a b ×ˢ Metric.closedBall x₀ r
      have cp : IsCompact A := isCompact_Icc.prod (isCompact_closedBall x₀ r)
      have sub : A ⊆ c.target := by
        rintro ⟨t,y⟩ ⟨_,hy⟩
        refine ⟨mem_univ _,?_⟩
        rw [RicciFlow.Geometry.Manifold.openDomainEuclideanChart_target]
        exact hball (Metric.closedBall_subset_closedBall hr.le hy)
      have cp' := cp.image_of_continuousOn (c.symm.continuousOn.mono sub)
      have inside : c.symm '' A ⊆ D := by
        rintro _ ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
        exact ⟨htime ⟨(ha₀.trans h₁).trans_le ht.1,ht.2.trans_lt hb⟩,Subtype.property _⟩
      have lim := loc _ inside cp'
      have cv := lim.tendstoLocallyUniformlyOn.continuousOn
        (Frequently.of_forall fun n => (hf n).continuousOn.mono inside)
      obtain ⟨B,hB⟩ := cp'.exists_bound_of_continuousOn cv
      refine ⟨⟨max B 0 + 1,by positivity⟩,?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim 1 one_pos] with n hn t ht y hy
      have mem : c.symm (t,y) ∈ c.symm '' A := mem_image_of_mem _ ⟨ht,hy⟩
      have near := hn _ mem
      have size := hB _ mem
      have tri := norm_le_norm_add_norm_sub (v (c.symm (t,y))) (f n (c.symm (t,y)))
      rw [Real.dist_eq] at near
      simp only [Real.norm_eq_abs] at size tri
      change |f n (c.symm (t,y))| ≤ max B 0 + 1
      linarith [le_max_left B 0])
  rw [hwindow] at hu conv jets
  have same : EqOn v u D := fun z hz => tendsto_nhds_unique
    (((loc {z} (singleton_subset_iff.mpr hz) isCompact_singleton).tendsto_at (mem_singleton z)).comp
      hσ.tendsto_atTop) (conv.tendsto_at hz)
  refine ⟨hu.congr same,?_,σ,hσ,?_⟩
  · intro t ht x
    have q : (h-l) - (h-t) ∈ Ioo 0 (h-l) := by constructor <;> linarith [ht.1,ht.2]
    have H := (heat _ q x).comp t (((hasDerivAt_id' t).const_sub h).const_sub (h-l))
    simp only [θ,closedForwardTime_symm_apply,Function.comp_def,sub_sub_cancel,zero_mul,add_zero,
      neg_neg,mul_one] at H
    have slice : (fun y : W => v (t,y.val)) = fun y : W => u (t,y.val) :=
      funext fun y => same ⟨ht,y.property⟩
    rw [slice]
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with q hq
    exact same ⟨hq,x.property⟩
  · intro c hc
    apply (jets c hc).congr_eventually
      (c.symm.continuousOn.isOpen_inter_preimage c.open_target (isOpen_Ioo.prod W.isOpen))
    · exact .of_forall fun _ _ _ => rfl
    · exact fun z hz => same hz.2

end RicciFlow.VolumeDichotomy
