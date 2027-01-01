/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorJetLimit
import RicciFlow.Analysis.Manifold.ChartJetLimit

/-!
# Strong diagonal convergence in the actual finite chart norm

The same actual function is used in every chart. The fixed compact base-time
set is retained through h=0; only the operator is filled by the identity there.
The pointwise parametrix kernel itself is never evaluated at equal times.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩


/-- Every fixed actual Cm input has a strong diagonal limit in the actual
finite observation norm, uniformly over the fixed compact set of base times.
The witnesses concern the genuine global positive-gap operator. -/
theorem normalParametrix_operator_global_tendsto_jets
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))} (hD : IsOpen D)
    (V₀ : Set (ℝ × M)) {ρ : ℝ} (hρ : 0 < ρ) (N m : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V₀ → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    (hbase : ∀ t ∈ J, ∀ y : M, (t, y) ∈ V₀)
    (hdiag : ∀ t ∈ J, ∀ x : M, (t, x, x) ∈ D ∧ ψ 0 (t, x, x) = 1)
    {ι : Type*} [Fintype ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hUc : ∀ i, U i ⊆ (extChartAt I (K i).center).target)
    (hKU : ∀ i, (K i).carrier ⊆ U i)
    (T : (i : ι) → NormalChartTube b g J (K i).center)
    (hUT : ∀ i, ∀ t ∈ J, ∀ x ∈ U i, (t, (extChartAt I (K i).center).symm x) ∈ (T i).base)
    (hρr : ∀ i, 3 * ρ < (T i).radius)
    {S : Set ℝ} [CompactSpace S] {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hSJ : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ s ∈ S, s ∈ J ∧ s + h ∈ J)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ∀ ε > 0, ∀ᶠ h : Icc (0 : ℝ) h₀ in
        𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩,
      ∀ s : S, ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m
        (normalParametrixOperator g ψ D ρ N s.val (s.val + h.val) φ),
        ‖finiteChartJetObservation K m
            (normalParametrixOperator g ψ D ρ N s.val (s.val + h.val) φ) hU -
          finiteChartJetObservation K m φ hφ‖ < ε := by
  classical
  let θ (z : Icc (0 : ℝ) h₀ × S) : ℝ × ℝ := (z.2.val, z.2.val + z.1.val)
  have hθ : Continuous θ := by fun_prop
  have hC : IsCompact (range θ) := isCompact_range hθ
  have hCJ : range θ ⊆ J ×ˢ J := by
    rintro p ⟨z, rfl⟩
    exact hSJ _ z.1.property _ z.2.property
  obtain ⟨_, _, hb⟩ := normalParametrix_operator_global_bound b g hJ hg ψ hD V₀ hρ N m
    hS hψ hzero hfinite hbase K hcover U hU hUc hKU T hUT hρr hC hCJ
  let W (h : Icc (0 : ℝ) h₀) (s : S) : M → ℝ :=
    if h.val = 0 then φ else normalParametrixOperator g ψ D ρ N s.val (s.val + h.val) φ
  have hW (h : Icc (0 : ℝ) h₀) (s : S) : ContMDiff I 𝓘(ℝ, ℝ) m (W h s) := by
    by_cases hh : h.val = 0
    · simpa only [W, ite_eq_left hh] using hφ
    · have hpos : 0 < h.val := lt_of_le_of_ne h.property.1 (Ne.symm hh)
      have hr := (hb φ hφ (θ (h, s)) (mem_range_self _) (by dsimp only [θ]; linarith)).2
      obtain ⟨hr, _⟩ := hr
      simpa only [W, ite_eq_right hh] using hr
  have hjets : ∀ i, ∀ q : Fin (m + 1),
      ∃ F : Icc (0 : ℝ) h₀ → C(S × (K i).carrier, E [×q.val]→L[ℝ] ℝ),
      ∃ G : C(S × (K i).carrier, E [×q.val]→L[ℝ] ℝ),
        (∀ h sx, F h sx = iteratedFDeriv ℝ q.val
          (W h sx.1 ∘ (extChartAt I (K i).center).symm) sx.2.val) ∧
        (∀ sx, G sx = iteratedFDeriv ℝ q.val
          (φ ∘ (extChartAt I (K i).center).symm) sx.2.val) ∧
        Tendsto F (𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩)
          (𝓝 G) := by
    intro i q
    obtain ⟨F, hF, hF₀, hlim⟩ := normalParametrix_operator_chart_tendsto_jets b g hJ hg ψ hD
      V₀ hρ N m hS hψ hzero hfinite hbase hdiag (K i).center (hU i) (hUc i) (T i)
      (hUT i) (hρr i) (hKU i) hh₀ hSJ φ hφ q.val (by omega)
    refine ⟨F, F ⟨0, ⟨le_rfl, hh₀.le⟩⟩, ?_, hF₀, hlim⟩
    intro h sx
    by_cases hh : h.val = 0
    · have heq : h = ⟨0, ⟨le_rfl, hh₀.le⟩⟩ := Subtype.ext hh
      simpa only [heq, W, ite_eq_left rfl] using hF₀ sx
    · have hpos : 0 < h.val := lt_of_le_of_ne h.property.1 (Ne.symm hh)
      simpa only [W, ite_eq_right hh] using hF h hpos sx
  intro ε hε
  have hlimit := eventually_finiteChartJetObservation_norm_sub_lt K m W hW φ hφ hjets ε hε
  have hpos : ∀ᶠ h : Icc (0 : ℝ) h₀ in
      𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩, 0 < h.val :=
    self_mem_nhdsWithin
  filter_upwards [hlimit, hpos] with h hh hp s
  have hw : W h s = normalParametrixOperator g ψ D ρ N s.val (s.val + h.val) φ := by
    simp only [W, ite_eq_right hp.ne']
  have hr : ContMDiff I 𝓘(ℝ, ℝ) m
      (normalParametrixOperator g ψ D ρ N s.val (s.val + h.val) φ) := hw ▸ hW h s
  refine ⟨hr, ?_⟩
  have heobs : finiteChartJetObservation K m (W h s) (hW h s) =
      finiteChartJetObservation K m
        (normalParametrixOperator g ψ D ρ N s.val (s.val + h.val) φ) hr := by
    funext i q
    apply ContinuousMap.ext
    intro x
    change iteratedFDeriv ℝ q.val (W h s ∘ (extChartAt I (K i).center).symm) x.val = _
    rw [hw]
    rfl
  rw [← heobs]
  exact hh s

end HeatParametrix
