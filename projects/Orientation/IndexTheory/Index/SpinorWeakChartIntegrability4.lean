import IndexTheory.Index.SpinorWeakChartTranspose4

/-!
Separate integrability for the actual weighted chart pairings. This bounded
proposal closes the total-integral interpretation issue; it does not identify
cutoff chartL2 representatives, split all differential summands, or prove a
Euclidean distribution equation or graph approximation.
-/
noncomputable section
namespace IndexTheory.Index.Spin4.WeakChartIntegrability4
open Bundle Filter Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionLocalL2 WeakChartTranspose4
open scoped Manifold ContDiff Topology ENNReal

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrability itself, not just equality of total integrals, transports
from the original volume to the actual density-weighted chart measure. -/
theorem integrable_chartDensity_of_integrable_supported
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (a : M) {f : M → ℂ}
    (hf : Integrable f (riemannianVolumeMeasure I M g))
    (hs : ∀ x, x ∉ (chartAt H a).source → f x = 0) :
    IntegrableOn
      (fun y => (chartDensity g a ((extChartAt I a).symm y) : ℂ) *
        f ((extChartAt I a).symm y))
      (extChartAt I a).target (modelHaar (E := E)) := by
  have hlocal : Integrable f (chartLocalMeasure (I := I) g a) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := (chartAt H a).source) _ hs
    change Integrable f ((chartLocalMeasure (I := I) g a).restrict (chartAt H a).source)
    rw [← volume_restrict_eq (I := I) g a]
    exact hf.integrableOn
  let μ₀ := (modelHaar (E := E)).restrict (extChartAt I a).target
  let w : E → ℝ≥0∞ := fun y => ENNReal.ofReal
    (chartDensity g a ((extChartAt I a).symm y))
  let μ₁ := μ₀.withDensity w
  have hsymm : AEMeasurable (extChartAt I a).symm μ₁ :=
    (aemeasurable_extChartAt_symm_restrict_target (I := I) (E := E) a).mono_ac
      (withDensity_absolutelyContinuous (μ := μ₀) w)
  have hmap : Integrable f (Measure.map (extChartAt I a).symm μ₁) := hlocal
  have hcomp := hmap.comp_aemeasurable hsymm
  have hw : AEMeasurable w μ₀ := aemeasurable_chartDensity_symm_pullback (I := I) g a
  have hfinite : ∀ᵐ y ∂μ₀, w y < (⊤ : ℝ≥0∞) :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hweighted : Integrable (fun y => (w y).toReal • f ((extChartAt I a).symm y)) μ₀ :=
    (integrable_withDensity_iff_integrable_smul₀' hw hfinite).mp hcomp
  refine hweighted.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target (I := I) a)] with y hy
  have hsource : (extChartAt I a).symm y ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hy
  have hbase : (extChartAt I a).symm y ∈
      (trivializationAt E (TangentSpace I) a).baseSet := hsource
  have hp := chartDensity_pos (I := I) g a hbase
  dsimp only [w]
  rw [ENNReal.toReal_ofReal hp.le, RCLike.real_smul_eq_coe_mul]
  rfl

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [SecondCountableTopology F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [UnitaryAtlas F V]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

/-- Every original completed L2 section can be paired integrably in the actual
weighted chart with an original smooth test supported in that base chart. -/
theorem integrable_chartDensity_smooth_localL2_pairing
    (g : SmoothRiemannianMetric I M) (a b : M)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (hs : ∀ x, x ∉ (chartAt H a).source →
      toSection I (riemannianVolumeMeasure I M g) s x = 0) :
    IntegrableOn
      (fun y => (chartDensity g a ((extChartAt I a).symm y) : ℂ) *
        inner ℂ
          (coordinates I (riemannianVolumeMeasure I M g) b s ((extChartAt I a).symm y))
          (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E)) := by
  let μ := riemannianVolumeMeasure I M g
  apply integrable_chartDensity_of_integrable_supported g a
    (f := fun x => inner ℂ (coordinates I μ b s x) (localL2 I μ b u x))
  · have h := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (smoothCoordinates I μ b s) (localL2 I μ b u)
    refine h.congr ?_
    filter_upwards [(coordinates_memLp I μ b s).coeFn_toLp] with x hx
    change inner ℂ (((coordinates_memLp I μ b s).toLp _) x) (localL2 I μ b u x) = _
    rw [hx]
  · intro x hx
    have hz : toSection I μ s x = 0 := hs x hx
    simp only [coordinates, hz, map_zero, inner_zero_left]

end Generic

section Chiral
open WeakDirac4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
include hmatch R
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both actual weighted test integrands are separately integrable for arbitrary
original completed L2 inputs. No weak-graph premise or individual weak derivative
is needed to establish these integrability assertions. -/
theorem integrable_plus_chart_pairings (a b : M) (ψ : E4 → negativeSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    IntegrableOn (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (negativeChartExpression A g q a b ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E4)) ∧
    IntegrableOn (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ (ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E4)) := by
  let μ := riemannianVolumeMeasure I M g
  let t := negativeChartTest g a b ψ hψ hψc hψt hψb
  have hts : tsupport (fun x => ‖toSection I μ t x‖) ⊆
      (extChartAt I a).symm '' tsupport ψ := bundleTest_tsupport a b ψ hψ hψc hψt hψb
  have hta : tsupport (fun x => ‖toSection I μ t x‖) ⊆ (chartAt H a).source := by
    rintro x hx
    obtain ⟨z,hz,rfl⟩ := hts hx
    simpa only [extChartAt_source] using (extChartAt I a).map_target (hψt hz)
  have hDa : ∀ x, x ∉ (chartAt H a).source →
      toSection I μ (negativeTestOperator A g q hmatch R t) x = 0 := by
    intro x hx
    exact bundleDiracMinus_eq_zero_of_notMem_tsupport A g q (toSection I μ t)
      (fun hs => hx (hta hs))
  have hza : ∀ x, x ∉ (chartAt H a).source → toSection I μ t x = 0 := by
    intro x hx
    exact norm_eq_zero.mp (image_eq_zero_of_notMem_tsupport
      (f := fun y => ‖toSection I μ t y‖) (fun hs => hx (hta hs)))
  constructor
  · apply (integrable_chartDensity_smooth_localL2_pairing g a b
      (negativeTestOperator A g q hmatch R t) u hDa).congr_fun
      (hs := measurableSet_extChartAt_target a)
    intro y hy
    dsimp only [t]
    rw [negativeChartTest_dirac_on_target A g q hmatch R a b ψ hψ hψc hψt hψb hy]
    rfl
  · apply (integrable_chartDensity_smooth_localL2_pairing g a b t v hza).congr_fun
      (hs := measurableSet_extChartAt_target a)
    intro y hy
    dsimp only [t]
    rw [negativeChartTest_coordinates, modelTestPullback_inverseChart a hy]

set_option backward.isDefEq.respectTransparency false in
/-- Both actual weighted test integrands are separately integrable for arbitrary
original completed L2 inputs. No weak-graph premise or individual weak derivative
is needed to establish these integrability assertions. -/
theorem integrable_minus_chart_pairings (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    (u : NegativeL2Space C g) (v : PositiveL2Space C g) :
    IntegrableOn (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (positiveChartExpression A g q a b ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E4)) ∧
    IntegrableOn (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ (ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E4)) := by
  let μ := riemannianVolumeMeasure I M g
  let t := positiveChartTest g a b ψ hψ hψc hψt hψb
  have hts : tsupport (fun x => ‖toSection I μ t x‖) ⊆
      (extChartAt I a).symm '' tsupport ψ := bundleTest_tsupport a b ψ hψ hψc hψt hψb
  have hta : tsupport (fun x => ‖toSection I μ t x‖) ⊆ (chartAt H a).source := by
    rintro x hx
    obtain ⟨z,hz,rfl⟩ := hts hx
    simpa only [extChartAt_source] using (extChartAt I a).map_target (hψt hz)
  have hDa : ∀ x, x ∉ (chartAt H a).source →
      toSection I μ (positiveTestOperator A g q hmatch R t) x = 0 := by
    intro x hx
    exact bundleDiracPlus_eq_zero_of_notMem_tsupport A g q (toSection I μ t)
      (fun hs => hx (hta hs))
  have hza : ∀ x, x ∉ (chartAt H a).source → toSection I μ t x = 0 := by
    intro x hx
    exact norm_eq_zero.mp (image_eq_zero_of_notMem_tsupport
      (f := fun y => ‖toSection I μ t y‖) (fun hs => hx (hta hs)))
  constructor
  · apply (integrable_chartDensity_smooth_localL2_pairing g a b
      (positiveTestOperator A g q hmatch R t) u hDa).congr_fun
      (hs := measurableSet_extChartAt_target a)
    intro y hy
    dsimp only [t]
    rw [positiveChartTest_dirac_on_target A g q hmatch R a b ψ hψ hψc hψt hψb hy]
    rfl
  · apply (integrable_chartDensity_smooth_localL2_pairing g a b t v hza).congr_fun
      (hs := measurableSet_extChartAt_target a)
    intro y hy
    dsimp only [t]
    rw [positiveChartTest_coordinates, modelTestPullback_inverseChart a hy]

end Chiral
end IndexTheory.Index.Spin4.WeakChartIntegrability4
