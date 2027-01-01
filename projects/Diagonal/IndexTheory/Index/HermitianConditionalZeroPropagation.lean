import IndexTheory.Index.HermitianLocalZeroTransport
import IndexTheory.Index.HermitianChartZeroConverse
import IndexTheory.Index.HermitianFiniteZeroCover
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.HermitianConditionalZeroPropagation
open Bundle Filter Set MeasureTheory
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionL2Overlap
open HermitianLocalZeroTransport HermitianChartZeroConverse HermitianFiniteZeroCover
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

/-- Ordinary connected propagation: local open-set continuation makes the open
zero-neighborhood locus closed. This statement contains no analytic claim. -/
theorem eq_univ_of_local_continuation {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {Z : Set X} (hZ : IsOpen Z) (hne : Z.Nonempty)
    (hloc : ∀ p ∈ closure Z, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ((U ∩ Z).Nonempty → U ⊆ Z)) : Z = univ := by
  have hclosed : IsClosed Z := isClosed_of_closure_subset (by
    intro p hp
    obtain ⟨U,hU,hpU,hprop⟩ := hloc p hp
    exact hprop (mem_closure_iff.mp hp U hU hpU) hpU)
  exact (show IsClopen Z from ⟨hclosed,hZ⟩).eq_univ hne

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [CompactSpace M] [SecondCountableTopology F] [CompleteSpace F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ F]
  [IsManifold I ∞ M] [T2Space M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Genuine original-L2 globalization from local SAME representative continuation.
The actual kernel specialization below must construct these chart witnesses;
this helper itself does not assert a local analytic UCP theorem. -/
theorem eq_zero_of_chart_continuation
    (g : SmoothRiemannianMetric I M)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (b₀ : M) {S₀ : Set M} (hS₀ : IsOpen S₀) (hne : S₀.Nonempty)
    (hb₀ : S₀ ⊆ (trivializationAt F V b₀).baseSet)
    (hz₀ : (localL2 I (riemannianVolumeMeasure I M g) b₀ u : M → F)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict S₀] 0)
    (hcharts : ∀ p : M, ∃ a b : M, ∃ Ω : Set EuStd, ∃ w : EuStd → F,
      IsOpen Ω ∧ p ∈ inverseChartImage I a Ω ∧
      Ω ⊆ chartTargetEuclid (I := I) a ∧
      inverseChartImage I a Ω ⊆ (trivializationAt F V b).baseSet ∧
      ContinuousOn w Ω ∧
      (∀ᵐ y ∂(volume : Measure EuStd), y ∈ Ω →
        w y = localL2 I (riemannianVolumeMeasure I M g) b u
          ((extChartAt I a).symm (toEuclidean.symm y))) ∧
      (∀ T : Set EuStd, IsOpen T → T.Nonempty → T ⊆ Ω → EqOn w 0 T → EqOn w 0 Ω)) :
    u = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let Z : Set M := {p | ∃ b : M, ∃ S : Set M, IsOpen S ∧ p ∈ S ∧
    S ⊆ (trivializationAt F V b).baseSet ∧ (localL2 I μ b u : M → F) =ᵐ[μ.restrict S] 0}
  have hZ : IsOpen Z := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨b,S,hS,hp,hb,hz⟩
    exact ⟨S,fun x hx => ⟨b,S,hS,hx,hb,hz⟩,hS,hp⟩
  have hZne : Z.Nonempty := by
    obtain ⟨p,hp⟩ := hne
    exact ⟨p,b₀,S₀,hS₀,hp,hb₀,hz₀⟩
  have hZu : Z = univ := eq_univ_of_local_continuation hZ hZne (by
    intro p _
    obtain ⟨a,b,Ω,w,hΩ,hp,hΩt,hΩb,hw,hwAE,hcont⟩ := hcharts p
    let U := inverseChartImage I a Ω
    have hU : IsOpen U := inverseChartImage_isOpen I a hΩ hΩt
    refine ⟨U,hU,hp,?_⟩
    rintro ⟨q,hqU,hqZ⟩
    obtain ⟨b',S,hS,hqS,hSb,hSz⟩ := hqZ
    let T := S ∩ (trivializationAt F V b).baseSet
    have hT : IsOpen T := hS.inter (trivializationAt F V b).open_baseSet
    let W := Ω ∩ (fun y => (extChartAt I a).symm (toEuclidean.symm y)) ⁻¹' T
    have hW : IsOpen W :=
      ((continuousOn_symm_toEuclideanSymm (I := I) a).mono hΩt).isOpen_inter_preimage hΩ hT
    have hWne : W.Nonempty := by
      have hqb := hΩb hqU
      obtain ⟨y,hy,hyq⟩ := hqU
      exact ⟨y,hy,by change _ ∈ T; rw [hyq]; exact ⟨hqS,hqb⟩⟩
    have hWΩ : W ⊆ Ω := inter_subset_left
    have hwzero : EqOn w 0 W :=
      continuous_chart_eq_zero_of_local_zero I g a b' b hT.measurableSet
        (fun _ hx => ⟨hSb hx.1,hx.2⟩) u
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left hSz)
        hW (hWΩ.trans hΩt) (fun _ hy => hy.2) w (hw.mono hWΩ)
        (by filter_upwards [hwAE] with y hy; exact fun h => hy (hWΩ h))
    have hzΩ := hcont W hW hWne hWΩ hwzero
    have hzU := localL2_ae_zero_of_chart_zero I g a b u hΩ hΩt w hwAE hzΩ
    intro x hx
    exact ⟨b,U,hU,hx,hΩb,hzU⟩)
  apply eq_zero_of_local_zero_neighborhoods I μ u
  intro p
  have hp : p ∈ Z := by rw [hZu]; exact mem_univ p
  exact hp
end IndexTheory.Index.HermitianConditionalZeroPropagation
