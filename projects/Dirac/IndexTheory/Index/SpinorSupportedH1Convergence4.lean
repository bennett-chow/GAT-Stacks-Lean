import IndexTheory.Index.SpinorSupportedH1Reconstruction4
import IndexTheory.Index.SpinorH1ChartDerivatives4

/-! Actual first-jet convergence controls the unchanged original H1 norm on
supported smooth sections. Completeness constructs the limit and the faithful
original L2 inclusion identifies it. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.FiniteJetConvergence
open Filter
open scoped Topology

/-- A uniform finite-jet lower bound transfers genuine coordinate Cauchy
sequences to the given normed carrier. No completeness is required here. -/
theorem cauchySeq_of_finite_jet_bound
    {E V W J : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
    [NormedAddCommGroup W] [Fintype J]
    (s : ℕ → E) (v : ℕ → V) (d : J → ℕ → W)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ m n, dist (s m) (s n) ≤ C *
      (dist (v m) (v n) + ∑ j, dist (d j m) (d j n)))
    (hv : CauchySeq v) (hd : ∀ j, CauchySeq (d j)) : CauchySeq s := by
  classical
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ := ε / ((C + 1) * (Fintype.card J + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨Nv,hNv⟩ := Metric.cauchySeq_iff.mp hv δ hδ
  choose Nj hNj using fun j => Metric.cauchySeq_iff.mp (hd j) δ hδ
  refine ⟨max Nv (Finset.univ.sup Nj), fun m hm n hn => ?_⟩
  have hvmn := hNv m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have hjmn (j : J) : dist (d j m) (d j n) ≤ δ := by
    have hj : Nj j ≤ max Nv (Finset.univ.sup Nj) :=
      (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
    exact (hNj j m (hj.trans hm) n (hj.trans hn)).le
  have hsum : (∑ j, dist (d j m) (d j n)) ≤ Fintype.card J * δ := by
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hjmn j)
  have heq : ((C + 1) * (Fintype.card J + 1)) * δ = ε := by
    dsimp only [δ]
    exact mul_div_cancel₀ ε (by positivity)
  have hh := hb m n
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hvmn.le hsum) hC
  have hcard : (0 : ℝ) ≤ Fintype.card J := by positivity
  nlinarith

/-- Complete the actual finite-jet Cauchy sequence and identify its limit by
a given faithful continuous inclusion. This retains the original carrier. -/
theorem tendsto_of_finite_jet_bound
    {E L V W J : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [NormedAddCommGroup L] [NormedAddCommGroup V] [NormedAddCommGroup W] [Fintype J]
    (incl : E → L) (hcont : Continuous incl) (hinj : Function.Injective incl)
    (s : ℕ → E) (u : E) (v : ℕ → V) (d : J → ℕ → W)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ m n, dist (s m) (s n) ≤ C *
      (dist (v m) (v n) + ∑ j, dist (d j m) (d j n)))
    (hu : Tendsto (fun n => incl (s n)) atTop (𝓝 (incl u)))
    (hv : CauchySeq v) (hd : ∀ j, CauchySeq (d j)) :
    Tendsto s atTop (𝓝 u) := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_finite_jet_bound s v d C hC hb hv hd)
  have he : z = u := hinj (tendsto_nhds_unique ((hcont.tendsto z).comp hz) hu)
  rwa [he] at hz

end IndexTheory.Index.FiniteJetConvergence

namespace IndexTheory.Index.Spin4.SupportedH1Convergence4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
open HermitianScalarMultiplier SupportedH1Reconstruction4 FiniteJetConvergence
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- Supported original smooth positive sections whose actual chart value and
first jets are Cauchy converge in the SAME oldH1 whenever their oldL2 limit
is the inclusion of the specified oldH1 section. No new realization is assumed. -/
theorem positive_tendsto_oldH1_of_chart_jets
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => smoothEmbedding I _ (s n)) atTop
      (𝓝 (inclusion I g ρ a b ha hb u)))
    (hv : CauchySeq (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)))
    (hj : ∀ k : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
        (toSection I _ (s n)))) :
    Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  obtain ⟨B,hB,hbound⟩ := exists_positive_oldH1_le_chart_of_fixed
    A g q R ρ a b ha hb c d χ hc hd
  apply tendsto_of_finite_jet_bound
    (inclusion I g ρ a b ha hb) (inclusion I g ρ a b ha hb).continuous
    (inclusion_injective I g ρ a b ha hb)
    (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) u
    (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n))
    (fun k n => derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
      (toSection I _ (s n))) B hB _ _ hv hj
  · intro m n
    have hfixed : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
        (s m - s n) = s m - s n := by rw [map_sub, hs m, hs n]
    have h := hbound (s m - s n) hfixed
    have hsec : toSection I (riemannianVolumeMeasure I M g) (s m - s n) =
        toSection I (riemannianVolumeMeasure I M g) (s m) - toSection I (riemannianVolumeMeasure I M g) (s n) := rfl
    simpa only [hsec, map_sub, ← dist_eq_norm] using h
  · simpa only [inclusion_smoothEmbedding] using hu

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- Supported original smooth negative sections whose actual chart value and
first jets are Cauchy converge in the SAME oldH1 whenever their oldL2 limit
is the inclusion of the specified oldH1 section. No new realization is assumed. -/
theorem negative_tendsto_oldH1_of_chart_jets
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => smoothEmbedding I _ (s n)) atTop
      (𝓝 (inclusion I g ρ a b ha hb u)))
    (hv : CauchySeq (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)))
    (hj : ∀ k : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
        (toSection I _ (s n)))) :
    Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  obtain ⟨B,hB,hbound⟩ := exists_negative_oldH1_le_chart_of_fixed
    A g q R ρ a b ha hb c d χ hc hd
  apply tendsto_of_finite_jet_bound
    (inclusion I g ρ a b ha hb) (inclusion I g ρ a b ha hb).continuous
    (inclusion_injective I g ρ a b ha hb)
    (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) u
    (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n))
    (fun k n => derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
      (toSection I _ (s n))) B hB _ _ hv hj
  · intro m n
    have hfixed : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
        (s m - s n) = s m - s n := by rw [map_sub, hs m, hs n]
    have h := hbound (s m - s n) hfixed
    have hsec : toSection I (riemannianVolumeMeasure I M g) (s m - s n) =
        toSection I (riemannianVolumeMeasure I M g) (s m) - toSection I (riemannianVolumeMeasure I M g) (s n) := rfl
    simpa only [hsec, map_sub, ← dist_eq_norm] using h
  · simpa only [inclusion_smoothEmbedding] using hu

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- Convergence of actual supported chart values and first jets determines
convergence in the unchanged original H1; the oldL2 limit is reconstructed. -/
theorem positive_tendsto_oldH1_of_supported_chart
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (inclusion I g ρ a b ha hb u) = inclusion I g ρ a b ha hb u)
    (hv : Tendsto (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)) atTop
      (𝓝 (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u))))
    (hj : ∀ k : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
        (toSection I _ (s n)))) :
    Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  apply positive_tendsto_oldH1_of_chart_jets A g q R ρ a b ha hb c d χ hc hd s hs u _ hv.cauchySeq hj
  refine LocalizedReconstruction.tendsto_of_chart_tendsto I g c d χ.contMDiff hc hd
    (fun n => smoothEmbedding I _ (s n)) (inclusion I g ρ a b ha hb u) ?_ hu ?_
  · exact Eventually.of_forall fun n => by rw [multiplierL2_smooth, hs n]
  · simpa only [chartL2_smoothEmbedding] using hv

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- Raw L2 convergence of the actual smooth chart coordinates and each actual
first derivative implies original H1 convergence. The jet limits are actual Lp
classes, not an assumed alternate Sobolev section. -/
theorem positive_tendsto_oldH1_of_raw_chart_jets
    (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (inclusion I g ρ a b ha hb u) = inclusion I g ρ a b ha hb u)
    (G : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (hv : Tendsto (fun n => eLpNorm
      (chartCoordinatesLinear I c d χ (toSection I _ (s n)) -
        ⇑(chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u))) 2 volume)
      atTop (𝓝 0))
    (hj : ∀ k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (chartCoordinatesLinear I c d χ (toSection I _ (s n))) x
        (EuclideanSpace.single k 1)) - ⇑(G k)) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  apply positive_tendsto_oldH1_of_supported_chart A g q R ρ a b ha hb c d χ hc hd s hs u hu
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply hv.congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I _ (s n))).coeFn_toLp.sub EventuallyEq.rfl)).symm
  · intro k
    apply Filter.Tendsto.cauchySeq (x := G k)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (hj k).congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (EuclideanSpace.single k 1)).coeFn_toLp.sub EventuallyEq.rfl)).symm

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- Convergence of actual supported chart values and first jets determines
convergence in the unchanged original H1; the oldL2 limit is reconstructed. -/
theorem negative_tendsto_oldH1_of_supported_chart
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (inclusion I g ρ a b ha hb u) = inclusion I g ρ a b ha hb u)
    (hv : Tendsto (fun n => smoothChartL2 I g c d χ.contMDiff hc hd (s n)) atTop
      (𝓝 (chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u))))
    (hj : ∀ k : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single k 1)
        (toSection I _ (s n)))) :
    Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  apply negative_tendsto_oldH1_of_chart_jets A g q R ρ a b ha hb c d χ hc hd s hs u _ hv.cauchySeq hj
  refine LocalizedReconstruction.tendsto_of_chart_tendsto I g c d χ.contMDiff hc hd
    (fun n => smoothEmbedding I _ (s n)) (inclusion I g ρ a b ha hb u) ?_ hu ?_
  · exact Eventually.of_forall fun n => by rw [multiplierL2_smooth, hs n]
  · simpa only [chartL2_smoothEmbedding] using hv

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- Raw L2 convergence of the actual smooth chart coordinates and each actual
first derivative implies original H1 convergence. The jet limits are actual Lp
classes, not an assumed alternate Sobolev section. -/
theorem negative_tendsto_oldH1_of_raw_chart_jets
    (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ n, smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff (s n) = s n)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (inclusion I g ρ a b ha hb u) = inclusion I g ρ a b ha hb u)
    (G : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (hv : Tendsto (fun n => eLpNorm
      (chartCoordinatesLinear I c d χ (toSection I _ (s n)) -
        ⇑(chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u))) 2 volume)
      atTop (𝓝 0))
    (hj : ∀ k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (chartCoordinatesLinear I c d χ (toSection I _ (s n))) x
        (EuclideanSpace.single k 1)) - ⇑(G k)) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 u) := by
  apply negative_tendsto_oldH1_of_supported_chart A g q R ρ a b ha hb c d χ hc hd s hs u hu
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply hv.congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I _ (s n))).coeFn_toLp.sub EventuallyEq.rfl)).symm
  · intro k
    apply Filter.Tendsto.cauchySeq (x := G k)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    apply (hj k).congr
    intro n
    exact (eLpNorm_congr_ae ((chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I _ (s n)) (EuclideanSpace.single k 1)).coeFn_toLp.sub EventuallyEq.rfl)).symm

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- A SAME sequence of genuine supported smooth chart tests converges in the
original H1 once its actual Euclidean value and first jets converge in L2.
Both the smooth bundle lift and the oldL2 recovery are constructed internally. -/
theorem positive_tendsto_chartTest_oldH1
    (ψ : ℕ → E4 → positiveSpinors)
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    (hψt : ∀ n, tsupport (ψ n) ⊆ (extChartAt I c).target)
    (hψb : ∀ n, (extChartAt I c).symm '' tsupport (ψ n) ⊆ C.baseSet (C.indexAt d))
    (hχone : ∀ n, ∀ x ∈ (extChartAt I c).symm '' tsupport (ψ n), χ x = 1)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (inclusion I g ρ a b ha hb u) = inclusion I g ρ a b ha hb u)
    (G : Fin (Module.finrank ℝ E4) → Lp positiveSpinors 2 (volume : Measure EuStd))
    (hv : Tendsto (fun n => eLpNorm ((ψ n ∘ toEuclidean.symm) -
      ⇑(chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u))) 2 volume)
      atTop (𝓝 0))
    (hj : ∀ k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (ψ n ∘ toEuclidean.symm) x (EuclideanSpace.single k 1)) -
        ⇑(G k)) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb
      (ChartTestReconstruction.liftTest (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g c d (ψ n) (hψ n) (hψc n) (hψt n) (hψb n))) atTop (𝓝 u) := by
  let s : ℕ → PositiveSmoothL2 C g := fun n => ChartTestReconstruction.liftTest
    I g c d (ψ n) (hψ n) (hψc n) (hψt n) (hψb n)
  have hs (n : ℕ) : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
      (s n) = s n := ChartTestReconstruction.smoothMultiplier_liftTest
        I g c d (ψ n) (hψ n) (hψc n) (hψt n) (hψb n) χ.contMDiff (hχone n)
  have he (n : ℕ) : chartCoordinatesLinear I c d χ (toSection I _ (s n)) =
      ψ n ∘ toEuclidean.symm := ChartTestReconstruction.chartCoordinates_liftTest
        I g c d (ψ n) (hψ n) (hψc n) (hψt n) (hψb n) χ (hχone n)
  apply positive_tendsto_oldH1_of_raw_chart_jets A g q R ρ a b ha hb c d χ hc hd s hs u hu G
  · simpa only [he] using hv
  · intro k
    simpa only [he] using hj k

include A q R in
set_option backward.isDefEq.respectTransparency false in
/-- A SAME sequence of genuine supported smooth chart tests converges in the
original H1 once its actual Euclidean value and first jets converge in L2.
Both the smooth bundle lift and the oldL2 recovery are constructed internally. -/
theorem negative_tendsto_chartTest_oldH1
    (ψ : ℕ → E4 → negativeSpinors)
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    (hψt : ∀ n, tsupport (ψ n) ⊆ (extChartAt I c).target)
    (hψb : ∀ n, (extChartAt I c).symm '' tsupport (ψ n) ⊆ C.baseSet (C.indexAt d))
    (hχone : ∀ n, ∀ x ∈ (extChartAt I c).symm '' tsupport (ψ n), χ x = 1)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) χ.contMDiff
      (inclusion I g ρ a b ha hb u) = inclusion I g ρ a b ha hb u)
    (G : Fin (Module.finrank ℝ E4) → Lp negativeSpinors 2 (volume : Measure EuStd))
    (hv : Tendsto (fun n => eLpNorm ((ψ n ∘ toEuclidean.symm) -
      ⇑(chartL2 I g c d χ.contMDiff hc hd (inclusion I g ρ a b ha hb u))) 2 volume)
      atTop (𝓝 0))
    (hj : ∀ k, Tendsto (fun n => eLpNorm
      ((fun x => fderiv ℝ (ψ n ∘ toEuclidean.symm) x (EuclideanSpace.single k 1)) -
        ⇑(G k)) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb
      (ChartTestReconstruction.liftTest (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g c d (ψ n) (hψ n) (hψc n) (hψt n) (hψb n))) atTop (𝓝 u) := by
  let s : ℕ → NegativeSmoothL2 C g := fun n => ChartTestReconstruction.liftTest
    I g c d (ψ n) (hψ n) (hψc n) (hψt n) (hψb n)
  have hs (n : ℕ) : smoothMultiplier I (riemannianVolumeMeasure I M g) χ.contMDiff
      (s n) = s n := ChartTestReconstruction.smoothMultiplier_liftTest
        I g c d (ψ n) (hψ n) (hψc n) (hψt n) (hψb n) χ.contMDiff (hχone n)
  have he (n : ℕ) : chartCoordinatesLinear I c d χ (toSection I _ (s n)) =
      ψ n ∘ toEuclidean.symm := ChartTestReconstruction.chartCoordinates_liftTest
        I g c d (ψ n) (hψ n) (hψc n) (hψt n) (hψb n) χ (hχone n)
  apply negative_tendsto_oldH1_of_raw_chart_jets A g q R ρ a b ha hb c d χ hc hd s hs u hu G
  · simpa only [he] using hv
  · intro k
    simpa only [he] using hj k

end IndexTheory.Index.Spin4.SupportedH1Convergence4
