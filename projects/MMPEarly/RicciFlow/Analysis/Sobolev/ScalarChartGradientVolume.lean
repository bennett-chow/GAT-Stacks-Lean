/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarChartGradient
import RicciFlow.Analysis.Sobolev.ScalarChartMetricVolume

/-!
# Physical-volume convergence of local native H¹ gradients

The canonical chart field agrees with genuine gradients on compact smooth cores.
Every native H¹ approximation converges in the actual metric energy on the same
precompact physical chart domain, independently of representatives and sequence.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal Matrix

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev

private lemma tendsto_finite_sq_error {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    (C : ℝ) (b d : ℕ → ι → F) (a : ι → F)
    (hb : ∀ i, Tendsto (fun n => b n i) atTop (𝓝 (a i)))
    (hd : ∀ i, Tendsto (fun n => d n i) atTop (𝓝 (a i))) :
    Tendsto (fun n => C * ∑ i, ‖b n i - d n i‖ ^ 2) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ∑ i, ‖b n i - d n i‖ ^ 2) atTop
      (𝓝 (∑ _i : ι, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ (fun i _ => by simpa using ((hb i).sub (hd i)).norm.pow 2)
  simpa using tendsto_const_nhds.mul hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Eucl" => EuclideanSpace ℝ Idx

/-- The canonical local field expressed at physical points. Its energy assertions are
restricted to the corresponding physical chart domain. -/
def scalarChartGradientOnDomain (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) (x : M) : TangentSpace I x :=
  chartMetricVector g α x
    (fun i => scalarChartPartial g α hO hOc hOs i a (toEuclidean (extChartAt I α x)))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma reconstruct_pairings (g : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ (chartAt H α).source) (v : TangentSpace I x) :
    chartMetricVector g α x (fun i => g.inner x v (chartBasisVecFiber (I := I) α i x)) = v := by
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := hx
  apply metricFlatLinear_injective g x
  apply (chartBasisFamily (I := I) α hbase).ext
  intro i
  rw [chartBasisFamily_apply (I := I) α hbase]
  simp only [metricFlatLinear_apply, chartMetricVector_pairing g α hx]

/-- A native compact smooth core gives its genuine gradient for physical Riemannian volume. -/
theorem scalarChartGradientOnDomain_apply_core
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (S : SmoothCcTensorH1 g 0 0) :
    let z := fun x : M => toEuclidean (extChartAt I α x)
    let W := (chartAt H α).source ∩ z ⁻¹' O
    (fun x => (scalarChartGradientOnDomain g α hO hOc hOs
      (smoothToTensorH1Compl g 0 0 S) x : E))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict W]
        (fun x => (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x : E)) := by
  dsimp only
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let z := fun x : M => toEuclidean (extChartAt I α x)
  let W := (chartAt H α).source ∩ z ⁻¹' O
  let β := fun i => scalarChartPartial g α hO hOc hOs i (smoothToTensorH1Compl g 0 0 S)
  let G := fun x => gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x
  let b' := fun (i : Idx) (y : Eucl) =>
    g.inner (κ y) (G (κ y)) (chartBasisVecFiber (I := I) α i (κ y))
  obtain ⟨_, hW, _, _, _, _, _, _, hall⟩ :=
    exists_chartMetricVector_riemannianVolume_bounds g α hO hOc hOs
  have hb (i : Idx) : b' i =ᵐ[volume.restrict O] (fun y => β i y) := by
    filter_upwards [scalarChartGradient_apply_core g α hO hOc hOs S,
      ae_restrict_mem hO.measurableSet] with y hy hyO
    have hx := Chart.symm_toEuclidean_symm_mem_chartAtSource α (hOs (subset_closure hyO))
    change g.inner (κ y) (G (κ y)) (chartBasisVecFiber (I := I) α i (κ y)) = β i y
    change scalarChartGradient g α hO hOc hOs (smoothToTensorH1Compl g 0 0 S) y = G (κ y) at hy
    rw [← hy]
    exact chartMetricVector_pairing g α hx _ i
  have hr := (hall β β).2.2.2.2.2.2.2.2.2.2.2 b' hb
  filter_upwards [hr, ae_restrict_mem hW] with x hx hxW
  change (scalarChartGradientOnDomain g α hO hOc hOs
    (smoothToTensorH1Compl g 0 0 S) x : E) = G x
  change (chartMetricVector g α x (fun i => b' i (z x)) : E) =
    scalarChartGradientOnDomain g α hO hOc hOs (smoothToTensorH1Compl g 0 0 S) x at hx
  rw [← hx]
  have hκ : κ (z x) = x := by
    simpa only [κ, z, ContinuousLinearEquiv.symm_apply_apply] using
      (extChartAt I α).left_inv (by simpa only [extChartAt_source] using hxW.1)
  dsimp only [b']
  rw [hκ]
  exact reconstruct_pairings g α hxW.1 (G x)


set_option maxHeartbeats 800000 in
-- Elaborating the geometry-first conjunction and both dependent-domain energies exceeds 200000.
/-- Geometry-first physical metric energy bounds, exact chart transport, and whole-sequence
convergence for every native H¹ core approximation, independent of representatives. -/
theorem exists_scalarChartGradientOnDomain_energy_bounds
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let z := fun x : M => toEuclidean (extChartAt I α x)
    let W := (chartAt H α).source ∩ z ⁻¹' O
    let J := fun y : Eucl => chartDensity g α (κ y)
    let A := fun y : Eucl => chartGramMatrix g α (κ y)
    let νO : Measure Eucl := volume.restrict O
    let μW := (riemannianVolumeMeasure (I := I) (M := M) g).restrict W
    let ι := smoothToTensorH1Compl g 0 0
    let β := scalarChartPartial g α hO hOc hOs
    let B := scalarChartPartialCore g α hO hOc hOs
    let V := scalarChartGradient g α hO hOc hOs
    let F := fun (a : TensorH1Compl g 0 0) (x : M) =>
      chartMetricVector g α x (fun i => β i a (z x))
    let G := fun (S : SmoothCcTensorH1 g 0 0) (x : M) =>
      gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x
    let err := fun S a x => g.inner x (G S x - F a x) (G S x - F a x)
    let errO := fun S a y => g.inner (κ y) (G S (κ y) - V a y)
      (G S (κ y) - V a y) * J y
    IsOpen W ∧ MeasurableSet W ∧
    ∃ jMax c : ℝ, 0 < jMax ∧ 0 < c ∧
      (∀ y ∈ closure O, 0 < J y ∧ J y ≤ jMax) ∧
      (∀ y ∈ closure O, ∀ ξ : Idx → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A y *ᵥ ξ)) ∧
      (∀ S : SmoothCcTensorH1 g 0 0,
        (fun x => (F (ι S) x : E)) =ᵐ[μW] (fun x => (G S x : E))) ∧
      ∀ a : TensorH1Compl g 0 0,
        (∀ S : SmoothCcTensorH1 g 0 0,
          Integrable (err S a) μW ∧ Integrable (errO S a) νO ∧
          (∫ x, err S a x ∂μW) = ∫ y, errO S a y ∂νO ∧
          (∫ x, err S a x ∂μW) ≤ (jMax / c) * ∑ i, ‖B i S - β i a‖ ^ 2) ∧
        (∀ S : ℕ → SmoothCcTensorH1 g 0 0,
          Tendsto (fun n => ι (S n)) atTop (𝓝 a) →
          Tendsto (fun n => (jMax / c) * ∑ i, ‖B i (S n) - β i a‖ ^ 2) atTop (𝓝 0) ∧
          Tendsto (fun n => ∫ x, err (S n) a x ∂μW) atTop (𝓝 0)) ∧
        (∀ b' : Idx → Eucl → ℝ, (∀ i, b' i =ᵐ[νO] (fun y => β i a y)) →
          (fun x => (chartMetricVector g α x (fun i => b' i (z x)) : E))
            =ᵐ[μW] (fun x => (F a x : E))) ∧
        (∀ S T : ℕ → SmoothCcTensorH1 g 0 0,
          Tendsto (fun n => ι (S n)) atTop (𝓝 a) →
          Tendsto (fun n => ι (T n)) atTop (𝓝 a) →
          (∀ n, Integrable (fun x => g.inner x (G (S n) x - G (T n) x)
            (G (S n) x - G (T n) x)) μW ∧
            (∫ x, g.inner x (G (S n) x - G (T n) x) (G (S n) x - G (T n) x) ∂μW) ≤
              (jMax / c) * ∑ i, ‖B i (S n) - B i (T n)‖ ^ 2) ∧
          Tendsto (fun n => (jMax / c) * ∑ i, ‖B i (S n) - B i (T n)‖ ^ 2)
            atTop (𝓝 0) ∧
          Tendsto (fun n => ∫ x, g.inner x (G (S n) x - G (T n) x)
            (G (S n) x - G (T n) x) ∂μW) atTop (𝓝 0)) := by
  dsimp only
  obtain ⟨hopen, hW, j, c, hj, hc, hJ, hA, hall⟩ :=
    exists_chartMetricVector_riemannianVolume_bounds g α hO hOc hOs
  obtain ⟨_, _, _, _, _, _, hweight⟩ := exists_chartMetricVector_L2_bounds g α hO hOc hOs
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let z := fun x : M => toEuclidean (extChartAt I α x)
  let W := (chartAt H α).source ∩ z ⁻¹' O
  let μW := (riemannianVolumeMeasure I M g).restrict W
  let J := fun y : Eucl => chartDensity g α (κ y)
  let D := scalarChartPartial g α hO hOc hOs
  let B := scalarChartPartialCore g α hO hOc hOs
  let V := scalarChartGradient g α hO hOc hOs
  let F := scalarChartGradientOnDomain g α hO hOc hOs
  let G := fun (S : SmoothCcTensorH1 g 0 0) (x : M) =>
    gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x
  let ι := smoothToTensorH1Compl g 0 0
  have hp (a b : TensorH1Compl g 0 0) :
      Integrable (fun x => g.inner x (F a x - F b x) (F a x - F b x)) μW ∧
      Integrable (fun y => g.inner (κ y) (V a y - V b y) (V a y - V b y) * J y)
        (volume.restrict O) ∧
      (∫ x, g.inner x (F a x - F b x) (F a x - F b x) ∂μW) =
        ∫ y, g.inner (κ y) (V a y - V b y) (V a y - V b y) * J y ∂volume.restrict O ∧
      (∫ x, g.inner x (F a x - F b x) (F a x - F b x) ∂μW) ≤
        (j / c) * ∑ i, ‖D i a - D i b‖ ^ 2 :=
    ⟨(hall (fun i => D i a) (fun i => D i b)).2.2.2.2.2.2.2.2.1,
      (hweight (fun i => D i a) (fun i => D i b)).2.2.2.2.2.2.2.1,
      (hall (fun i => D i a) (fun i => D i b)).2.2.2.2.2.2.2.2.2.1,
      (hall (fun i => D i a) (fun i => D i b)).2.2.2.2.2.2.2.2.2.2.1⟩
  have hrec (S : SmoothCcTensorH1 g 0 0) :
      (fun x => (F (ι S) x : E)) =ᵐ[μW] (fun x => (G S x : E)) :=
    scalarChartGradientOnDomain_apply_core g α hO hOc hOs S
  have hrecO (S : SmoothCcTensorH1 g 0 0) :
      (fun y => (V (ι S) y : E)) =ᵐ[volume.restrict O] (fun y => (G S (κ y) : E)) :=
    scalarChartGradient_apply_core g α hO hOc hOs S
  have hnon (K : ∀ x : M, TangentSpace I x) :
      0 ≤ ∫ x, g.inner x (K x) (K x) ∂μW :=
    integral_nonneg (fun x => metric_inner_self_nonneg g x (K x))
  have hcore (S : SmoothCcTensorH1 g 0 0) (a : TensorH1Compl g 0 0) :
      Integrable (fun x => g.inner x (G S x - F a x) (G S x - F a x)) μW ∧
      Integrable (fun y => g.inner (κ y) (G S (κ y) - V a y) (G S (κ y) - V a y) * J y)
        (volume.restrict O) ∧
      (∫ x, g.inner x (G S x - F a x) (G S x - F a x) ∂μW) =
        ∫ y, g.inner (κ y) (G S (κ y) - V a y) (G S (κ y) - V a y) * J y
          ∂volume.restrict O ∧
      (∫ x, g.inner x (G S x - F a x) (G S x - F a x) ∂μW) ≤
        (j / c) * ∑ i, ‖B i S - D i a‖ ^ 2 := by
    have heqW : (fun x => g.inner x (F (ι S) x - F a x) (F (ι S) x - F a x))
        =ᵐ[μW] (fun x => g.inner x (G S x - F a x) (G S x - F a x)) := by
      filter_upwards [hrec S] with x hx
      rw [hx]
    have heqO : (fun y => g.inner (κ y) (V (ι S) y - V a y) (V (ι S) y - V a y) * J y)
        =ᵐ[volume.restrict O]
          (fun y => g.inner (κ y) (G S (κ y) - V a y) (G S (κ y) - V a y) * J y) := by
      filter_upwards [hrecO S] with y hy
      rw [hy]
    refine ⟨(hp (ι S) a).1.congr heqW, (hp (ι S) a).2.1.congr heqO, ?_, ?_⟩
    · rw [← integral_congr_ae heqW, ← integral_congr_ae heqO]
      exact (hp (ι S) a).2.2.1
    · rw [← integral_congr_ae heqW]
      simpa only [D, B, ι, scalarChartPartial_apply_core] using (hp (ι S) a).2.2.2
  have hlim {a : TensorH1Compl g 0 0} (S : ℕ → SmoothCcTensorH1 g 0 0)
      (hS : Tendsto (fun n => ι (S n)) atTop (𝓝 a)) (i : Idx) :
      Tendsto (fun n => B i (S n)) atTop (𝓝 (D i a)) := by
    simpa only [D, B, ι, Function.comp_def, scalarChartPartial_apply_core] using
      (D i).continuous.tendsto a |>.comp hS
  refine ⟨hopen, hW, j, c, hj, hc, hJ, hA, hrec, ?_⟩
  intro a
  refine ⟨fun S => hcore S a, ?_, ?_, ?_⟩
  · intro S hS
    have hb := tendsto_finite_sq_error (j / c) (fun n i => B i (S n))
      (fun _ i => D i a) (fun i => D i a) (hlim S hS) (fun _ => tendsto_const_nhds)
    exact ⟨hb, squeeze_zero (fun n => hnon (fun x => G (S n) x - F a x))
      (fun n => (hcore (S n) a).2.2.2) hb⟩
  · exact (hall (fun i => D i a) (fun i => D i a)).2.2.2.2.2.2.2.2.2.2.2
  · intro S T hS hT
    have hst (n : ℕ) :
        Integrable (fun x => g.inner x (G (S n) x - G (T n) x)
          (G (S n) x - G (T n) x)) μW ∧
        (∫ x, g.inner x (G (S n) x - G (T n) x) (G (S n) x - G (T n) x) ∂μW) ≤
          (j / c) * ∑ i, ‖B i (S n) - B i (T n)‖ ^ 2 := by
      have heq : (fun x => g.inner x (F (ι (S n)) x - F (ι (T n)) x)
          (F (ι (S n)) x - F (ι (T n)) x)) =ᵐ[μW]
          (fun x => g.inner x (G (S n) x - G (T n) x) (G (S n) x - G (T n) x)) := by
        filter_upwards [hrec (S n), hrec (T n)] with x hxS hxT
        rw [hxS, hxT]
      refine ⟨(hp (ι (S n)) (ι (T n))).1.congr heq, ?_⟩
      rw [← integral_congr_ae heq]
      simpa only [D, B, ι, scalarChartPartial_apply_core] using
        (hp (ι (S n)) (ι (T n))).2.2.2
    have hb := tendsto_finite_sq_error (j / c) (fun n i => B i (S n))
      (fun n i => B i (T n)) (fun i => D i a) (hlim S hS) (hlim T hT)
    exact ⟨hst, hb, squeeze_zero (fun n => hnon (fun x => G (S n) x - G (T n) x))
      (fun n => (hst n).2) hb⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
