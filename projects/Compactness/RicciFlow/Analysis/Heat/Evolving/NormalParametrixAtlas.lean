/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParametrixProduction
import RicciFlow.Geometry.Metric.Family.FiniteNormalAtlas

/-!
# Retained actual coefficient family and compatible finite normal atlas

This record contains actual geometric objects and their construction laws.
No operator estimate, convergence conclusion or heat-kernel existence claim is
among its fields. The constructor selects its witnesses before all finite orders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Actual coherent transport coefficients and one compatible finite normal
atlas. All fields refer to the original metric, potential and normal cutoff. -/
structure NormalParametrixAtlas
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (J₀ J : Set ℝ) where
  /-- One coherent sequence, independent of the requested truncation order. -/
  coefficients : ℕ → ℝ × (M × M) → ℝ
  /-- The common actual normal domain for all coefficients. -/
  domain : Set (ℝ × (M × M))
  /-- The actual time-and-pole base of that normal domain. -/
  base : Set (ℝ × M)
  /-- The final cutoff radius, selected after all output normal charts. -/
  radius : ℝ
  isOpen_domain : IsOpen domain
  radius_pos : 0 < radius
  domain_time : ∀ q ∈ domain, q.1 ∈ J₀
  smooth_phase : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
    (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) domain
  smooth_coefficients : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
    (coefficients j) domain
  positive_leading : ∀ q ∈ domain, 0 < coefficients 0 q
  diagonal : ∀ t ∈ J, ∀ x : M, (t, x, x) ∈ domain ∧ coefficients 0 (t, x, x) = 1
  eikonal : ∀ q ∈ domain, (g q.1).inner q.2.2
    (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2)
    (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2) =
      4 * (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2
  transport_zero : ∀ q ∈ domain, coefficientTransportOperator g 0 (coefficients 0) q = 0
  transport_succ : ∀ j q, q ∈ domain →
    coefficientTransportOperator g (j + 1) (coefficients (j + 1)) q =
      -coefficientHeatOperator g Q (coefficients j) q
  cutoff_zero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ base → q ∉ domain →
    normalCutoff g domain radius =ᶠ[𝓝 q] 0
  finite_distance : ∀ q ∈ domain, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤
  full_base : ∀ t ∈ J, ∀ y : M, (t, y) ∈ base
  /-- The finite set of original preferred-chart centers. -/
  indices : Finset M
  /-- Actual compact coordinate cores, used for both input and output norms. -/
  cores : {i // i ∈ indices} → CompactPreferredChartCore I M
  cover : ∀ y : M, ∃ i, y ∈ (extChartAt I (cores i).center).symm '' (cores i).carrier
  /-- Open preferred-chart neighborhoods of the compact cores. -/
  neighborhoods : {i // i ∈ indices} → Set E
  open_neighborhoods : ∀ i, IsOpen (neighborhoods i)
  neighborhood_target : ∀ i, neighborhoods i ⊆ (extChartAt I (cores i).center).target
  core_subset : ∀ i, (cores i).carrier ⊆ neighborhoods i
  /-- Genuine normal tubes in the same canonical preferred-chart frames. -/
  tubes : (i : {i // i ∈ indices}) → NormalChartTube b g J (cores i).center
  tube_base : ∀ i, ∀ t ∈ J, ∀ x ∈ neighborhoods i,
    (t, (extChartAt I (cores i).center).symm x) ∈ (tubes i).base
  tube_radius : ∀ i, 3 * radius < (tubes i).radius

/-- Construct actual retained normal data from smooth compact geometry and Q,
with no operator conclusion among the input hypotheses or data fields. -/
theorem exists_normalParametrixAtlas
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {a c : ℝ} (hac : Icc a c ⊆ J₀) :
    Nonempty (NormalParametrixAtlas b g Q J₀ (Ioo a c)) := by
  classical
  have hcomplete (t : ℝ) : RiemannianMetricComplete (g t) :=
    RiemannianMetricComplete.of_compact (g t)
  obtain ⟨V₀, hV₀, hCV₀, hV₀J, r₀, ρ₀, hρ₀, hρ₀r, ψ, hdata⟩ :=
    exists_normal_parametrix_family b g hJ₀ hg (fun t _ => hcomplete t) Q hQ
      (C := Icc a c ×ˢ (univ : Set M)) (isCompact_Icc.prod isCompact_univ)
      (fun _ hp => ⟨hac hp.1, hp.2⟩)
  obtain ⟨Φ, hsrc, htgt, hF, hd, hS, heik⟩ := hdata.1
  obtain ⟨hψ, hpos, hdiag, heq0, heq, _, _, _, _, _⟩ := hdata.2
  let D := {q : ℝ × (M × M) | (q.1, q.2.1) ∈ V₀ ∧
    q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r₀}
  have hD : IsOpen D := by dsimp only [D]; exact htgt ▸ Φ.open_target
  have hr₀ : 0 < r₀ := by linarith
  obtain ⟨f, K₀, L, T, ρ, hρ, hρr, hKL, hcover₀, hT⟩ :=
    exists_finite_normal_atlas b g hJ₀ hg hac hr₀
  let K (i : {i // i ∈ f}) : CompactPreferredChartCore I M :=
    { center := (L i).center
      carrier := (K₀ i).carrier
      isCompact := (K₀ i).isCompact
      subset_target := by
        simpa only [(hKL i).1, (hKL i).2.1] using (K₀ i).subset_target }
  have hcover (y : M) : ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier := by
    obtain ⟨i, x, hx, rfl⟩ := hcover₀ y
    refine ⟨i, x, interior_subset hx, ?_⟩
    change (extChartAt I (L i).center).symm x = (extChartAt I (K₀ i).center).symm x
    rw [(hKL i).1, (hKL i).2.1]
  let J := Ioo a c
  have hbase : ∀ t ∈ J, ∀ y : M, (t, y) ∈ V₀ :=
    fun t ht y => hCV₀ ⟨Ioo_subset_Icc_self ht, mem_univ y⟩
  have hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V₀ → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0 := by
    intro q hqV hq
    have hz := normalCutoff_eventually_zero_of_notMem_target b g hV₀ (hg.mono hV₀J)
      hρ hρr Φ hsrc htgt hF hd (by simpa only [htgt] using hq) hqV
    simpa only [htgt] using hz
  have hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤ :=
    fun q hq => ne_of_lt (hq.2.trans ENNReal.ofReal_lt_top)
  let U (i : {i // i ∈ f}) := interior (L i).carrier
  have hUc (i : {i // i ∈ f}) : U i ⊆ (extChartAt I (K i).center).target :=
    interior_subset.trans (L i).subset_target
  have hUT : ∀ i, ∀ t ∈ J, ∀ x ∈ U i, (t, (extChartAt I (K i).center).symm x) ∈ (T i).base :=
    fun i t ht x hx => (hT i).1 ⟨ht, x, interior_subset hx, rfl⟩
  refine ⟨{
    coefficients := ψ
    domain := D
    base := V₀
    radius := ρ
    isOpen_domain := hD
    radius_pos := hρ
    domain_time := fun q hq => (hV₀J hq.1).1
    smooth_phase := hS
    smooth_coefficients := hψ
    positive_leading := hpos
    diagonal := ?_
    eikonal := heik
    transport_zero := heq0
    transport_succ := heq
    cutoff_zero := hzero
    finite_distance := hfinite
    full_base := hbase
    indices := f
    cores := K
    cover := hcover
    neighborhoods := U
    open_neighborhoods := fun _ => isOpen_interior
    neighborhood_target := hUc
    core_subset := fun i => (hKL i).2.2
    tubes := T
    tube_base := hUT
    tube_radius := fun i => (hT i).2 }⟩
  intro t ht x
  refine ⟨⟨hbase t ht x, ?_⟩, hdiag (t, x) (hbase t ht x)⟩
  change riemannianEDistOf (g t) x x < ENNReal.ofReal r₀
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.mpr hr₀

end HeatParametrix
