/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarChartGradientOverlap
import RicciFlow.Geometry.Coordinates.CountableCover

/-!
# Global chartwise gradients of native scalar H¹ elements

A measurable selection from an actual countable controlled cover glues the local
physical fields. Their overlap laws give agreement on every controlled chart,
independent of the cover. Global energy and weak testing are separate consumers.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal Matrix

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Eucl" => EuclideanSpace ℝ Idx

private lemma exists_global_gradient (g : SmoothRiemannianMetric I M) :
    ∃ G : TensorH1Compl g 0 0 → ∀ x : M, TangentSpace I x,
      ∀ a α (O : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
        (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α),
      (fun x => (G a x : E)) =ᵐ[(riemannianVolumeMeasure I M g).restrict
        ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)]
        (fun x => (scalarChartGradientOnDomain g α hO hOc hOs a x : E)) := by
  classical
  by_cases hM : Nonempty M
  · obtain ⟨S, hS, hcover, hp⟩ := exists_countable_chartBall_cover (I := I) (M := M)
    let : Countable S := hS.to_subtype
    have hpoint : ∃ p ∈ S, Classical.choice hM ∈ chartBallDomain I p.1 p.2 := by
      have hx : Classical.choice hM ∈ ⋃ p ∈ S, chartBallDomain I p.1 p.2 := by
        rw [hcover]
        trivial
      obtain ⟨p, hpS, hx⟩ := mem_iUnion₂.mp hx
      exact ⟨p, hpS, hx⟩
    let : Nonempty S := ⟨⟨hpoint.choose, hpoint.choose_spec.1⟩⟩
    obtain ⟨e, he⟩ := exists_surjective_nat S
    let W := fun n => chartBallDomain I (e n).val.1 (e n).val.2
    have hd (n : ℕ) := hp (e n).val (e n).property
    have hc (x : M) : ∃ n, x ∈ W n := by
      have hx : x ∈ ⋃ p ∈ S, chartBallDomain I p.1 p.2 := by rw [hcover]; trivial
      obtain ⟨p, hpS, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨n, hn⟩ := he ⟨p, hpS⟩
      exact ⟨n, by simpa only [W, hn] using hx⟩
    let k := fun x => Nat.find (hc x)
    have hk : Measurable k := measurable_find hc (fun n => (hd n).2.2.2.2.1.measurableSet)
    let F := fun n a => scalarChartGradientOnDomain g (e n).val.1
      (hd n).2.1 (hd n).2.2.1 (hd n).2.2.2.1 a
    refine ⟨fun a x => F (k x) a x, ?_⟩
    intro a α O hO hOc hOs
    let V := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
    let μ := riemannianVolumeMeasure I M g
    have hV : MeasurableSet V :=
      (exists_scalarChartGradientOnDomain_energy_bounds g α hO hOc hOs).2.1
    have hall (n : ℕ) : ∀ᵐ x ∂μ.restrict V,
        k x = n → (F (k x) a x : E) =
          (scalarChartGradientOnDomain g α hO hOc hOs a x : E) := by
      have hK : MeasurableSet {x | k x = n} := hk (measurableSet_singleton n)
      apply (ae_restrict_iff' hK).mp
      rw [Measure.restrict_restrict hK]
      have hsub : {x | k x = n} ∩ V ⊆ W n ∩ V := by
        rintro x ⟨hx, hv⟩
        change k x = n at hx
        exact ⟨by simpa only [← hx] using Nat.find_spec (hc x), hv⟩
      have h := (scalarChartGradientOnDomain_overlap_restrict g (e n).val.1 α
        (hd n).2.1 (hd n).2.2.1 (hd n).2.2.2.1 hO hOc hOs a
        ({x | k x = n} ∩ V) (hK.inter hV) hsub).2.2
      filter_upwards [h, ae_restrict_mem (hK.inter hV)] with x hx hxn
      have hxk : k x = n := hxn.1
      change (F (k x) a x : E) = (scalarChartGradientOnDomain g α hO hOc hOs a x : E)
      rw [hxk]
      exact hx
    filter_upwards [ae_all_iff.mpr hall] with x hx
    exact hx (k x) rfl
  · refine ⟨fun _ _ => 0, ?_⟩
    intro _ α
    exact (hM ⟨α⟩).elim

/-- A global tangent representative of the native scalar H¹ gradient. Its canonical
meaning is almost-everywhere agreement on every controlled physical chart. -/
def scalarGlobalGradient (g : SmoothRiemannianMetric I M) :
    TensorH1Compl g 0 0 → ∀ x : M, TangentSpace I x :=
  (exists_global_gradient g).choose

/-- The global representative agrees with the canonical local field on every controlled chart. -/
theorem scalarGlobalGradient_local (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[(riemannianVolumeMeasure I M g).restrict
      ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)]
      (fun x => (scalarChartGradientOnDomain g α hO hOc hOs a x : E)) :=
  (exists_global_gradient g).choose_spec a α O hO hOc hOs

/-- Any field with the canonical laws on a countable controlled ball cover is the
same global representative almost everywhere. This includes different cover selections. -/
theorem scalarGlobalGradient_eq_of_cover (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (F : ∀ x : M, TangentSpace I x)
    (S : Set (M × ℝ)) (hS : S.Countable)
    (hcover : (⋃ p ∈ S, chartBallDomain I p.1 p.2) = univ)
    (hF : ∀ p ∈ S,
      ∃ (hO : IsOpen (chartBall I p.1 p.2))
        (hOc : IsCompact (closure (chartBall I p.1 p.2)))
        (hOs : closure (chartBall I p.1 p.2) ⊆ Chart.chartTargetEuclid (I := I) p.1),
      (fun x => (F x : E)) =ᵐ[(riemannianVolumeMeasure I M g).restrict
        (chartBallDomain I p.1 p.2)]
        (fun x => (scalarChartGradientOnDomain g p.1 hO hOc hOs a x : E))) :
    (fun x => (F x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarGlobalGradient g a x : E)) := by
  have ht : (fun x => (F x : E)) =ᵐ[(riemannianVolumeMeasure I M g).restrict
      (⋃ p ∈ S, chartBallDomain I p.1 p.2)]
      (fun x => (scalarGlobalGradient g a x : E)) := by
    apply (ae_eq_restrict_biUnion_iff _ hS _ _).mpr
    intro p hp
    obtain ⟨hO, hOc, hOs, hFp⟩ := hF p hp
    exact hFp.trans (scalarGlobalGradient_local g a p.1 hO hOc hOs).symm
  simpa only [hcover, Measure.restrict_univ] using ht

/-- The every-chart laws determine the global tangent field up to physical a.e. equality. -/
theorem scalarGlobalGradient_unique (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (F : ∀ x : M, TangentSpace I x)
    (hF : ∀ (α : M) (O : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
      (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α),
      (fun x => (F x : E)) =ᵐ[(riemannianVolumeMeasure I M g).restrict
        ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)]
        (fun x => (scalarChartGradientOnDomain g α hO hOc hOs a x : E))) :
    (fun x => (F x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarGlobalGradient g a x : E)) := by
  obtain ⟨S, hS, hc, hp⟩ := exists_countable_chartBall_cover (I := I) (M := M)
  apply scalarGlobalGradient_eq_of_cover g a F S hS hc
  intro p hpS
  obtain ⟨_, hO, hOc, hOs, _⟩ := hp p hpS
  exact ⟨hO, hOc, hOs, hF p.1 _ hO hOc hOs⟩

/-- Native covariant chart pairings are a.e. strongly measurable and recover the actual
canonical partial representatives on every controlled physical chart. -/
theorem scalarGlobalGradient_coefficients (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
    let μW := (riemannianVolumeMeasure I M g).restrict W
    (∀ i, AEStronglyMeasurable
      (fun x => g.inner x (scalarGlobalGradient g a x) (chartBasisVecFiber (I := I) α i x)) μW) ∧
    (∀ i, (fun x => g.inner x (scalarGlobalGradient g a x) (chartBasisVecFiber (I := I) α i x))
      =ᵐ[μW] (fun x => scalarChartPartial g α hO hOc hOs i a
        (toEuclidean (extChartAt I α x)))) := by
  dsimp only
  let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
  let μW := (riemannianVolumeMeasure I M g).restrict W
  let β := fun i => scalarChartPartial g α hO hOc hOs i a
  let c := fun x => chartInvGramMatrix g α x *ᵥ
    (fun i => β i (toEuclidean (extChartAt I α x)))
  obtain ⟨_, hW, _, _, _, _, _, _, hall⟩ :=
    exists_chartMetricVector_riemannianVolume_bounds g α hO hOc hOs
  have hcoeff : ∀ i, AEStronglyMeasurable (fun x => c x i) μW := (hall β β).2.1
  have heq := scalarGlobalGradient_local g a α hO hOc hOs
  constructor
  · intro i
    have hA (j : Idx) : AEStronglyMeasurable (fun x => chartGramMatrix g α x j i) μW :=
      ((chartGramMatrix_entry_contMDiffOn g α j i).continuousOn.mono
        (fun _ hx => hx.1)).aestronglyMeasurable hW
    have hm : AEStronglyMeasurable (fun x => ∑ j, c x j * chartGramMatrix g α x j i) μW :=
      Finset.aestronglyMeasurable_fun_sum _ (fun j _ => (hcoeff j).mul (hA j))
    apply hm.congr
    filter_upwards [heq] with x hx
    rw [hx]
    simp only [scalarChartGradientOnDomain, chartMetricVector, map_sum, map_smul,
      sum_apply, smul_apply, smul_eq_mul,
      c, β, chartGramMatrix_apply]
  · intro i
    filter_upwards [heq, ae_restrict_mem hW] with x hx hxW
    rw [hx]
    exact chartMetricVector_pairing g α hxW.1 _ i

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma chart_vector_add (g : SmoothRiemannianMetric I M) (α x : M)
    (b d : Idx → ℝ) :
    chartMetricVector g α x (b + d) = chartMetricVector g α x b + chartMetricVector g α x d := by
  simp only [chartMetricVector, Matrix.mulVec_add, Pi.add_apply, add_smul,
    Finset.sum_add_distrib]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma chart_vector_smul (g : SmoothRiemannianMetric I M) (α x : M)
    (r : ℝ) (b : Idx → ℝ) :
    chartMetricVector g α x (r • b) = r • chartMetricVector g α x b := by
  simp only [chartMetricVector, Matrix.mulVec_smul, Pi.smul_apply, smul_smul,
    Finset.smul_sum, smul_eq_mul]

private lemma local_gradient_add (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : TensorH1Compl g 0 0) :
    (fun x => (scalarChartGradientOnDomain g α hO hOc hOs (a + b) x : E))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict
        ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)]
      (fun x => (scalarChartGradientOnDomain g α hO hOc hOs a x +
        scalarChartGradientOnDomain g α hO hOc hOs b x : E)) := by
  let D := scalarChartPartial g α hO hOc hOs
  obtain ⟨_, _, _, _, _, _, _, _, hall⟩ :=
    exists_chartMetricVector_riemannianVolume_bounds g α hO hOc hOs
  have hb (i : Idx) : (fun y => D i a y + D i b y) =ᵐ[volume.restrict O]
      (fun y => D i (a + b) y) := by
    filter_upwards [Lp.coeFn_add (D i a) (D i b)] with y hy
    simpa only [map_add, Pi.add_apply] using hy.symm
  have h := (hall (fun i => D i (a + b)) (fun i => D i (a + b))).2.2.2.2.2.2.2.2.2.2.2
    (fun i y => D i a y + D i b y) hb
  filter_upwards [h] with x hx
  exact hx.symm.trans (chart_vector_add g α x
    (fun i => D i a (toEuclidean (extChartAt I α x)))
    (fun i => D i b (toEuclidean (extChartAt I α x))))

private lemma local_gradient_smul (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (r : ℝ) (a : TensorH1Compl g 0 0) :
    (fun x => (scalarChartGradientOnDomain g α hO hOc hOs (r • a) x : E))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict
        ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)]
      (fun x => (r • scalarChartGradientOnDomain g α hO hOc hOs a x : E)) := by
  let D := scalarChartPartial g α hO hOc hOs
  obtain ⟨_, _, _, _, _, _, _, _, hall⟩ :=
    exists_chartMetricVector_riemannianVolume_bounds g α hO hOc hOs
  have hb (i : Idx) : (fun y => r • D i a y) =ᵐ[volume.restrict O]
      (fun y => D i (r • a) y) := by
    filter_upwards [Lp.coeFn_smul r (D i a)] with y hy
    simpa only [map_smul, Pi.smul_apply] using hy.symm
  have h := (hall (fun i => D i (r • a)) (fun i => D i (r • a))).2.2.2.2.2.2.2.2.2.2.2
    (fun i y => r • D i a y) hb
  filter_upwards [h] with x hx
  exact hx.symm.trans (chart_vector_smul g α x r
    (fun i => D i a (toEuclidean (extChartAt I α x))))

/-- Global chartwise gradients are additive up to actual physical a.e. equality. -/
theorem scalarGlobalGradient_add (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (a + b) x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarGlobalGradient g a x + scalarGlobalGradient g b x : E)) := by
  apply Filter.EventuallyEq.symm
  apply scalarGlobalGradient_unique g (a + b)
  intro α O hO hOc hOs
  exact ((scalarGlobalGradient_local g a α hO hOc hOs).add
    (scalarGlobalGradient_local g b α hO hOc hOs)).trans
    (local_gradient_add g α hO hOc hOs a b).symm

/-- Global chartwise gradients respect real scalar multiplication almost everywhere. -/
theorem scalarGlobalGradient_smul (g : SmoothRiemannianMetric I M)
    (r : ℝ) (a : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (r • a) x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (r • scalarGlobalGradient g a x : E)) := by
  apply Filter.EventuallyEq.symm
  apply scalarGlobalGradient_unique g (r • a)
  intro α O hO hOc hOs
  exact ((scalarGlobalGradient_local g a α hO hOc hOs).const_smul r).trans
    (local_gradient_smul g α hO hOc hOs r a).symm

/-- A native compact smooth core recovers its genuine global Riemannian gradient. -/
theorem scalarGlobalGradient_apply_core (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    (fun x => (scalarGlobalGradient g (smoothToTensorH1Compl g 0 0 S) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x : E)) := by
  apply Filter.EventuallyEq.symm
  apply scalarGlobalGradient_unique g (smoothToTensorH1Compl g 0 0 S)
  intro α O hO hOc hOs
  exact (scalarChartGradientOnDomain_apply_core g α hO hOc hOs S).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
