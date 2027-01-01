import IndexTheory.Index.HermitianSectionL2Overlap
import IndexTheory.Index.HermitianSectionChartAE
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.HermitianLocalZeroTransport
open Bundle Filter Set MeasureTheory
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionL2Overlap
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [CompactSpace M] [SecondCountableTopology F] [CompleteSpace F]
section OriginalVolume
variable [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Original completed local coordinates vanish AE outside their actual chart.
This is proved from the same smooth completion, not from a chosen Lp representative's support. -/
theorem localL2_ae_zero_off_baseSet (b : M)
    (u : L2Space (F := F) (V := V) I μ) :
    (localL2 I μ b u : M → F) =ᵐ[μ.restrict (trivializationAt F V b).baseSetᶜ] 0 := by
  let S := (trivializationAt F V b).baseSetᶜ
  let R := LpToLpRestrictCLM M F ℂ μ 2 S
  have hR : R (localL2 I μ b u) = 0 := by
    apply isClosed_property (denseRange_smoothEmbedding I μ)
      (isClosed_eq (R.continuous.comp (localL2 I μ b).continuous) continuous_const)
    intro s
    change R (localL2 I μ b (smoothEmbedding I μ s)) = 0
    rw [localL2_smoothEmbedding]
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ S (smoothCoordinates I μ b s),
      ae_restrict_of_ae ((coordinates_memLp I μ b s).coeFn_toLp),
      ae_restrict_mem ((trivializationAt F V b).open_baseSet.measurableSet.compl),
      (Lp.coeFn_zero F 2 (μ.restrict S))] with x hrestrict hcoord hx hzero
    rw [hzero, hrestrict]
    change ((coordinates_memLp I μ b s).toLp _) x = 0
    rw [hcoord]
    simp only [coordinates, Trivialization.linearMapAt_apply, ite_eq_right hx]
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ S (localL2 I μ b u),
    (Lp.coeFn_zero F 2 (μ.restrict S))] with x hrestrict hzero
  have he := congrArg (fun f : Lp F 2 (μ.restrict S) => f x) hR
  exact hrestrict.symm.trans (he.trans hzero)

/-- Finite actual chart restrictions detect zero in the SAME original completion. -/
theorem eq_zero_of_finite_local_ae_zero (t : Finset M)
    (hcover : ∀ x, ∃ b ∈ t, x ∈ (trivializationAt F V b).baseSet)
    (u : L2Space (F := F) (V := V) I μ)
    (hzero : ∀ b ∈ t,
      (localL2 I μ b u : M → F) =ᵐ[μ.restrict (trivializationAt F V b).baseSet] 0) : u = 0 := by
  have hz (b : M) (hb : b ∈ t) : localL2 I μ b u = 0 := by
    apply Lp.ext
    exact Filter.EventuallyEq.trans
      (ae_of_ae_restrict_of_ae_restrict_compl (trivializationAt F V b).baseSet
        (hzero b hb) (localL2_ae_zero_off_baseSet I μ b u)) (Lp.coeFn_zero F 2 μ).symm
  have h := norm_le_localL2_sum I μ t hcover u
  have hs : (∑ b ∈ t, ‖localL2 I μ b u‖ ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    simp only [hz b hb, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [hs] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

variable [FiniteDimensional ℂ F]
/-- Actual transition of the SAME original section transports restricted AE zero. -/
theorem localL2_ae_zero_on_overlap (b₀ b₁ : M) {S : Set M}
    (hS : S ⊆ chartOverlap (F := F) (V := V) b₀ b₁)
    (u : L2Space (F := F) (V := V) I μ)
    (hzero : (localL2 I μ b₀ u : M → F) =ᵐ[μ.restrict S] 0) :
    (localL2 I μ b₁ u : M → F) =ᵐ[μ.restrict S] 0 := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hS
    (localL2_overlap_ae I μ b₀ b₁ u), hzero] with x htrans hz
  rw [htrans, hz, Pi.zero_apply, map_zero]
end OriginalVolume

section Geometry
variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ F]
  [IsManifold I ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The same continuous uncut chart representative is pointwise zero on an open
Euclidean overlap. AE transport uses the actual volume/chart-density theorem
on smaller compact coordinate balls, never an arbitrary coordinate null-set assertion. -/
theorem continuous_chart_eq_zero_of_local_zero
    (g : SmoothRiemannianMetric I M) (a b₀ b₁ : M) {S : Set M}
    (hSmeas : MeasurableSet S)
    (hS : S ⊆ chartOverlap (F := F) (V := V) b₀ b₁)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (hzero : (localL2 I (riemannianVolumeMeasure I M g) b₀ u : M → F)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict S] 0)
    {Ω : Set EuStd} (hΩ : IsOpen Ω)
    (hΩtarget : Ω ⊆ chartTargetEuclid (I := I) a)
    (hΩS : ∀ y ∈ Ω, (extChartAt I a).symm (toEuclidean.symm y) ∈ S)
    (w : EuStd → F) (hw : ContinuousOn w Ω)
    (hwAE : ∀ᵐ y ∂(volume : Measure EuStd), y ∈ Ω →
      w y = localL2 I (riemannianVolumeMeasure I M g) b₁ u
        ((extChartAt I a).symm (toEuclidean.symm y))) : EqOn w 0 Ω := by
  have hzero₁ := localL2_ae_zero_on_overlap I (riemannianVolumeMeasure I M g)
    b₀ b₁ hS u hzero
  have hglobal : ∀ᵐ p ∂(riemannianVolumeMeasure I M g), p ∈ S →
      localL2 I (riemannianVolumeMeasure I M g) b₁ u p = 0 :=
    (ae_restrict_iff' hSmeas).mp hzero₁
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ y hy
  let T := Metric.ball y (r / 2)
  have hcl : closure T ⊆ Ω :=
    Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball (by linarith)).trans hball)
  have hc : IsCompact (closure T) :=
    (isCompact_closedBall y (r / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have ht : T ⊆ Ω := subset_closure.trans hcl
  have htransport := ae_chartInverse_of_ae (I := I) g a Metric.isOpen_ball.measurableSet hc
    (hcl.trans hΩtarget) hglobal
  have hz : w =ᵐ[(volume : Measure EuStd).restrict T] 0 := by
    filter_upwards [htransport, ae_restrict_of_ae hwAE,
      ae_restrict_mem (show MeasurableSet T from Metric.isOpen_ball.measurableSet)] with z hz hwz hzt
    exact (hwz (ht hzt)).trans (hz (hΩS z (ht hzt)))
  exact Measure.eqOn_open_of_ae_eq hz Metric.isOpen_ball (hw.mono ht) continuousOn_const
    (Metric.mem_ball_self (by positivity))
end Geometry
end IndexTheory.Index.HermitianLocalZeroTransport
