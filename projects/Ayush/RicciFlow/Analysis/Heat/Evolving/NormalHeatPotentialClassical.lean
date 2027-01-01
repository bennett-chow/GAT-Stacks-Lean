/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialDuhamel
import RicciFlow.Analysis.Calculus.ClosedIntervalDerivative

/-!
# Classical finite-regularity heat potentials on a closed time slab

The original scalar potential is continuous in actual Cm+2 observations and
C1 in actual Cm observations. Its Duhamel derivative is continuous through
both time endpoints, with the corresponding one-sided derivative laws.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Analysis.Integration RicciFlow.Geometry.Operator RicciFlow.Analysis.Calculus
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

private instance (a b : ℝ) : IsFiniteMeasure (volume : Measure (Icc a b)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

/-- The actual potential is continuous in Cm+2 and its actual Duhamel right
side is continuous in Cm on the entire original closed time slab. -/
theorem NormalParametrixAtlas.heatPotential_duhamel_continuous
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (hN : 1 ≤ N) {a z : ℝ}
    (haz : a < z) (hKJ : Icc a z ⊆ J) (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property))) :
    ∃ hV : ∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
        (d.heatPotential b g Q N a t f),
      ContinuousOn (finiteChartJetFamily d.cores (m + 2) (Icc a z)
        (fun t => d.heatPotential b g Q N a t f) hV) (Icc a z) ∧
      ∃ hR : ∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m
        (f t + laplacianSubPotential (g t) (Q t) (d.heatPotential b g Q N a t f) +
          d.residualPotential b g Q N a t f),
        ContinuousOn (finiteChartJetFamily d.cores m (Icc a z)
          (fun t => f t + laplacianSubPotential (g t) (Q t) (d.heatPotential b g Q N a t f) +
            d.residualPotential b g Q N a t f) hR) (Icc a z) := by
  obtain ⟨hV, hcV, _⟩ := d.heatPotential_continuous_and_initial_derivative b g hJ₀ hg Q
    hJ hJJ₀ N (m + 2) haz hKJ f hf hc
  let hfm (r : ℝ) (hr : r ∈ Icc a z) : ContMDiff I 𝓘(ℝ, ℝ) m (f r) :=
    (hf r hr).of_le (by simp)
  have hcm : Continuous (fun r : Icc a z =>
      finiteChartJetObservation d.cores m (f r.val) (hfm r.val r.property)) :=
    (finiteChartJetRestrict d.cores (show m ≤ m + 2 by omega)).continuous.comp hc
  obtain ⟨hE, hcE, _⟩ := d.residualPotential_continuous_and_initial_derivative
    b g hJ₀ hg Q hQ hJ hJJ₀ N m hN haz hKJ f hfm hcm
  let V (p : Icc a z) := d.heatPotential b g Q N a p.val f
  have hVc : Continuous (fun p : Icc a z =>
      finiteChartJetObservation d.cores (m + 2) (V p) (hV p.val p.property)) := by
    apply (continuousOn_iff_continuous_domRestrict.mp hcV).congr
    intro p
    exact finiteChartJetFamily_eq d.cores (m + 2) (Icc a z) _ hV p.property
      (hV p.val p.property)
  obtain ⟨hA, hcA⟩ := continuousOn_scalarGenerator_observation g Q isCompact_Icc
    (convex_Icc a z) (hg.mono (prod_mono (hKJ.trans hJJ₀) Subset.rfl))
    (hQ.mono (prod_mono (hKJ.trans hJJ₀) Subset.rfl)) d.cores m univ V
    (fun p => hV p.val p.property) hVc.continuousOn
  let hAt (t : ℝ) (ht : t ∈ Icc a z) := hA ⟨t, ht⟩ t ht
  have hAc : Continuous (fun p : Icc a z =>
      finiteChartJetObservation d.cores m
        (laplacianSubPotential (g p.val) (Q p.val) (V p)) (hAt p.val p.property)) := by
    have hh := hcA.comp_continuous (continuous_subtype_val.prodMk continuous_id)
      (fun p : Icc a z => ⟨p.property, mem_univ p⟩)
    apply hh.congr
    intro p
    exact finiteChartJetFamily_eq d.cores m (Icc a z) _ (hA p) p.property
      (hAt p.val p.property)
  have hEc : Continuous (fun p : Icc a z => finiteChartJetObservation d.cores m
      (d.residualPotential b g Q N a p.val f) (hE p.val p.property)) := by
    apply (continuousOn_iff_continuous_domRestrict.mp hcE).congr
    intro p
    exact finiteChartJetFamily_eq d.cores m (Icc a z) _ hE p.property (hE p.val p.property)
  let hR (t : ℝ) (ht : t ∈ Icc a z) := ((hfm t ht).add (hAt t ht)).add (hE t ht)
  refine ⟨hV, hcV, hR, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  apply ((hcm.add hAc).add hEc).congr
  intro p
  rw [Set.domRestrict, finiteChartJetFamily_eq d.cores m (Icc a z) _ hR p.property
    (hR p.val p.property)]
  exact (finiteChartJetObservation_add d.cores m _ _
    ((hfm p.val p.property).add (hAt p.val p.property)) (hE p.val p.property)).trans
      (congrArg (fun v => v + finiteChartJetObservation d.cores m _ (hE p.val p.property))
        (finiteChartJetObservation_add d.cores m _ _ (hfm p.val p.property)
          (hAt p.val p.property))) |>.symm

/-- The original scalar heat potential is continuous in Cm+2 and genuinely C1
in Cm. The actual Duhamel formula holds as a derivative within the closed slab,
including the initial right derivative and terminal left derivative. -/
theorem NormalParametrixAtlas.heatPotential_C1_duhamel
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (hN : 1 ≤ N) {a z : ℝ}
    (haz : a < z) (hKJ : Icc a z ⊆ J) (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property))) :
    ∃ hV : ∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
        (d.heatPotential b g Q N a t f),
      ContinuousOn (finiteChartJetFamily d.cores (m + 2) (Icc a z)
        (fun t => d.heatPotential b g Q N a t f) hV) (Icc a z) ∧
      ∃ hR : ∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m
        (f t + laplacianSubPotential (g t) (Q t) (d.heatPotential b g Q N a t f) +
          d.residualPotential b g Q N a t f),
        ContinuousOn (finiteChartJetFamily d.cores m (Icc a z)
          (fun t => f t + laplacianSubPotential (g t) (Q t) (d.heatPotential b g Q N a t f) +
            d.residualPotential b g Q N a t f) hR) (Icc a z) ∧
        ContDiffOn ℝ 1 (finiteChartJetFamily d.cores m (Icc a z)
          (fun t => d.heatPotential b g Q N a t f)
          (fun t ht => (hV t ht).of_le (by simp))) (Icc a z) ∧
        ∀ t, ∀ ht : t ∈ Icc a z,
          HasDerivWithinAt (finiteChartJetFamily d.cores m (Icc a z)
            (fun t => d.heatPotential b g Q N a t f)
            (fun t ht => (hV t ht).of_le (by simp)))
            (finiteChartJetObservation d.cores m _ (hR t ht)) (Icc a z) t := by
  obtain ⟨hV, hcV, hR, hcR⟩ := d.heatPotential_duhamel_continuous b g hJ₀ hg Q hQ
    hJ hJJ₀ N m hN haz hKJ f hf hc
  let F := finiteChartJetFamily d.cores m (Icc a z)
    (fun t => d.heatPotential b g Q N a t f) (fun t ht => (hV t ht).of_le (by simp))
  let D := finiteChartJetFamily d.cores m (Icc a z)
    (fun t => f t + laplacianSubPotential (g t) (Q t) (d.heatPotential b g Q N a t f) +
      d.residualPotential b g Q N a t f) hR
  have hcF : ContinuousOn F (Icc a z) := by
    have hh := (finiteChartJetRestrict d.cores (show m ≤ m + 2 by omega)).continuous
      |>.comp_continuousOn hcV
    apply hh.congr
    intro t ht
    dsimp only [Function.comp_def]
    rw [finiteChartJetFamily_eq d.cores (m + 2) (Icc a z) _ hV ht (hV t ht)]
    exact (finiteChartJetFamily_eq d.cores m (Icc a z) _ _ ht
      ((hV t ht).of_le (by simp))).trans
        (finiteChartJetRestrict_observation d.cores (show m ≤ m + 2 by omega) _
          ((hV t ht).of_le (by simp)) (hV t ht)).symm
  obtain ⟨hV₀, hd⟩ := d.heatPotential_hasDerivAt_duhamel b g hJ₀ hg Q hQ
    hJ hJJ₀ N m hN hKJ f hf hc
  have hdF (t : ℝ) (ht : t ∈ Ioo a z) : HasDerivAt F (D t) t := by
    obtain ⟨hRt, hh⟩ := hd t ht
    have he : D t = finiteChartJetObservation d.cores m _ hRt :=
      finiteChartJetFamily_eq d.cores m (Icc a z) _ hR (Ioo_subset_Icc_self ht) hRt
    rw [he]
    exact hh
  refine ⟨hV, hcV, hR, hcR,
    contDiffOn_one_Icc_of_continuous_derivative haz hcF hcR hdF, ?_⟩
  intro t ht
  have hh := hasDerivWithinAt_Icc_of_continuous_derivative haz hcF hcR hdF t ht
  have he : D t = finiteChartJetObservation d.cores m _ (hR t ht) :=
    finiteChartJetFamily_eq d.cores m (Icc a z) _ hR ht (hR t ht)
  change HasDerivWithinAt F (D t) (Icc a z) t at hh
  rw [he] at hh
  exact hh

end HeatParametrix
