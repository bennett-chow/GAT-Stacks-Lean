/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateInterior
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Local

/-! # Unweighted canonical coordinate weak jets -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Actual unweighted canonical coordinate contractions have uniformly bounded first weak jets. -/
def nativeCanonicalCoordinateFirstJetContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  ∀ V : O,
    let qV := q.restrictOpen V.val
    ∀ (α : V.val) (Ω : Set Eucl) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
      (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α),
    ∀ (a b : ℝ), 0 < a → a < b → b < T →
    ∀ (Ω₀ : Set Eucl), IsOpen Ω₀ → ∀ hΩ₀Ω : closure Ω₀ ⊆ Ω,
    let hcf := native_compact_coordinate_coframe qV α hΩ hΩc hΩs hΩ₀Ω
    let η := hcf.choose
    let ξ := fun i : Fin (Module.finrank ℝ E) =>
      Chart.chartPullback I α (fun y : Eucl => η y * y i)
    let hξ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (ξ i) := fun i => (hcf.choose_spec.2.2.2.2.1 i).1
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω₀)
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    ∃ (B : Fin (Module.finrank ℝ E) → ℝ) (hB : ∀ i, 0 ≤ B i)
      (hb : ∀ i x, Real.sqrt (qV.inner x (gradFun qV (ξ i) x) (gradFun qV (ξ i) x)) ≤ B i),
    ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
    ∃ J : Fin (Module.finrank ℝ E) → List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
      (∑ i, productJetNormSq 1 (J i)) ≤ N ∧ ∀ i,
        HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ Ω₀) (J i []) (J i) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b),
          (fun y => J i [] (r, y)) =ᵐ[volume.restrict Ω₀]
            fun y => vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
              (hc.choose V Z (pt r)) (κ y)) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b),
          MemWkp 2 2 (fun y => J i [] (r, y)) Ω₀)

open private chart_product_slices uncurry_clm_norm nativeMetricFamily from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
open private smallerLp smallerLp_coeFn smallerLp_norm firstJet firstJet_weak
  firstJet_norm_bound product_weak_derivative_congr product_weak_derivative_of_slice
  coefficient_jet_bounded_on_cylinder product_weak_jet_mul productJetMul productJetMul_bound
  from RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private reversedInterval reversed_metric_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

omit [I.Boundaryless] in
private lemma density_chart_smooth (q : SmoothRiemannianMetric I M)
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) (α : M) {O : Set Eucl}
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => riemannianVolumeDensity q (g p.1)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))) (D.regular ×ˢ O) := by
  have hκ : ContMDiffOn 𝓘(ℝ, Eucl) I ∞ (fun y : Eucl =>
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y)) O :=
    (contMDiffOn_extChartAt_symm (I := I) α).comp
      (toEuclidean (E := E)).symm.contDiff.contMDiff.contMDiffOn (by
        intro y hy
        have ht := hOs hy
        rwa [Chart.chartTargetEuclid_eq_preimage_symm] at ht)
  have hd := riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
    (G := nativeMetricFamily D g) hg q
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × Eucl) 𝓘(ℝ, ℝ) ∞
      (Prod.fst : ℝ × Eucl → ℝ) (D.regular ×ˢ O) := contDiff_fst.contMDiff.contMDiffOn
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × Eucl) 𝓘(ℝ, Eucl) ∞
      (Prod.snd : ℝ × Eucl → Eucl) (D.regular ×ˢ O) := contDiff_snd.contMDiff.contMDiffOn
  exact (hd.comp (hf.prodMk (hκ.comp hs (fun _ hp => hp.2)))
    (fun _ hp => ⟨hp.1, mem_univ _⟩)).contDiffOn

set_option maxHeartbeats 1200000 in
-- Retained completed default-limit exhaustion at the native H1/product-L2 interface.
private lemma weighted_first_jet (q : SmoothRiemannianMetric I M)
    {T a b : ℝ} (h0a : 0 ≤ a) (hbT : b ≤ T) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {O₀ : Set Eucl} (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O)
    {S : Set ℝ} (hS : IsOpen S) (habS : Icc a b ⊆ S)
    (w : ℝ × Eucl → ℝ) (hw : ContDiffOn ℝ ∞ w (S ×ˢ O)) :
    let ν := timeMeasure T
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O₀)
    let Q := (chartRestrictionLp q α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 q)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : timeL2 (TensorH1Compl q 0 0) T,
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
      ∀ Dt : Lp ℝ 2 μ₀,
        HasProductWeakDerivative μ₀ (Ioo a b ×ˢ O₀) Dt U none →
        (∀ᵐ r ∂volume.restrict (Icc a b), MemWkp 2 2 (fun y => U (r, y)) O₀) →
        ∃ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
          productJetNormSq 1 J ≤ C * (‖v‖ ^ 2 + ‖Dt‖ ^ 2) ∧
          HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ O₀) (fun p => w p * U p) J ∧
          (∀ᵐ r ∂volume.restrict (Icc a b),
            MemWkp 2 2 (fun y => J [] (r, y)) O₀) := by
  classical
  intro ν μ₀ Q
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  have hfb := coefficient_jet_bounded_on_cylinder hO₀.measurableSet hO₀c
    (hS.prod hO) (prod_mono habS hO₀O) hw
  obtain ⟨Cm, hCm, hmul⟩ := productJetMul_bound w hfb 1
  let P := fun i => scalarChartPartial q α hO hOc hOs i
  let Cj : ℝ := ∑ k ∈ Finset.range 2,
    (Fintype.card (Fin k → JetDirection (Module.finrank ℝ E)) : ℝ)
  let Cg := 1 + ‖Q‖ ^ 2 + ∑ i, ‖P i‖ ^ 2
  have hCj : 0 ≤ Cj := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hsum : 0 ≤ ∑ i, ‖P i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCg : 0 ≤ Cg := add_nonneg (add_nonneg zero_le_one (sq_nonneg _)) hsum
  refine ⟨Cm * Cj * Cg, mul_nonneg (mul_nonneg hCm hCj) hCg, ?_⟩
  intro v U Dt ht hW
  let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    ((P i).compLpL 2 ν v)
  have htmeas : volume.restrict (Icc a b) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Icc h0a hbT) le_rfl
  have hxmeas : volume.restrict O₀ ≤ volume.restrict O :=
    Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl
  have hle : μ₀ ≤ ν.prod (volume.restrict O) := Measure.prod_mono htmeas hxmeas
  let U₀ := smallerLp hle U
  let DU₀ := fun i => smallerLp hle (DU i)
  have hU₀ : U₀ =ᵐ[μ₀] U := smallerLp_coeFn hle U
  have hDU₀ (i) : DU₀ i =ᵐ[μ₀] DU i := smallerLp_coeFn hle (DU i)
  have hpart := (chart_product_slices q α hO hOc hOs v).2.2
  have hslice (i) : ∀ᵐ r ∂volume.restrict (Icc a b),
      _root_.DeGiorgi.HasWeakPartialDeriv i (fun y => DU₀ i (r, y))
        (fun y => U₀ (r, y)) O₀ := by
    filter_upwards [ae_mono htmeas hpart, Measure.ae_ae_of_ae_prod hU₀,
      Measure.ae_ae_of_ae_prod (hDU₀ i)] with r hr hu hd
    exact ((hr i).restrict hO₀ (subset_closure.trans hO₀O)).congr_ae
      (EventuallyEq.symm hu) (EventuallyEq.symm hd)
  let J₀ := firstJet U₀ Dt DU₀
  have hJ₀ : HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ O₀) U₀ J₀ :=
    firstJet_weak U₀ Dt DU₀ (product_weak_derivative_congr ht hU₀.symm EventuallyEq.rfl)
      (fun i => product_weak_derivative_of_slice i (hslice i))
  have hsmall := prod_mono (Ioo_subset_Icc_self.trans habS) (subset_closure.trans hO₀O)
  have hJ := product_weak_jet_mul (isOpen_Ioo.prod hO₀) w (hw.mono hsmall) hfb U₀ J₀ hJ₀
  have hJeq : productJetMul w hfb J₀ [] =ᵐ[μ₀] fun p => w p * U p := by
    filter_upwards [hJ.1, hU₀] with p hp hu
    rw [hp, hu]
  have hUn : ‖U₀‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖v‖ ^ 2 := by
    have hn := (smallerLp_norm hle U).trans (uncurry_clm_norm Q v)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg U₀) hn 2
  have hDn : (∑ i, ‖DU₀ i‖ ^ 2) ≤ (∑ i, ‖P i‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hn := (smallerLp_norm hle (DU i)).trans (uncurry_clm_norm (P i) v)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (DU₀ i)) hn 2
  have hn : ‖U₀‖ ^ 2 + ‖Dt‖ ^ 2 + (∑ i, ‖DU₀ i‖ ^ 2) ≤
      Cg * (‖v‖ ^ 2 + ‖Dt‖ ^ 2) := by
    dsimp only [Cg]
    nlinarith only [hUn, hDn, sq_nonneg ‖v‖,
      mul_nonneg (sq_nonneg ‖Q‖) (sq_nonneg ‖Dt‖), mul_nonneg hsum (sq_nonneg ‖Dt‖)]
  refine ⟨productJetMul w hfb J₀, ?_, ⟨hJeq, hJ.2⟩, ?_⟩
  · calc
      _ ≤ Cm * productJetNormSq 1 J₀ := hmul J₀
      _ ≤ Cm * (Cj * (‖U₀‖ ^ 2 + ‖Dt‖ ^ 2 + ∑ i, ‖DU₀ i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (firstJet_norm_bound 1 U₀ Dt DU₀) hCm
      _ ≤ Cm * (Cj * (Cg * (‖v‖ ^ 2 + ‖Dt‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hCj) hCm
      _ = _ := by ring
  · filter_upwards [hW, ae_restrict_mem measurableSet_Icc,
      Measure.ae_ae_of_ae_prod hJeq] with r hr hrt he
    have hs : ContDiffOn ℝ ∞ (fun y => w (r, y)) O :=
      hw.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨habS hrt, hy⟩)
    have hm := hr.mul_contDiffOn (by norm_num) hO₀ hO hO₀c hO₀O (hs.of_le (by simp))
    exact (MemWkp_congr_ae (by norm_num) hO₀ he).mpr hm

private lemma unweighted_chart_identification (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {c T a b : ℝ} (hT : 0 < T)
    (h0a : 0 ≤ a) (hbT : b ≤ T) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {O₀ : Set Eucl} (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O)
    (v : timeL2 (TensorH1Compl q 0 0) T)
    (z : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    let ν := timeMeasure T
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O₀)
    let Q := (chartRestrictionLp q α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 q)
    let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    ∀ W : Lp ℝ 2 μ₀,
      (W =ᵐ[μ₀] fun p => riemannianVolumeDensity q (g (c - p.1)) (κ p.2) * U p) →
      (∀ᵐ r ∂ν, scalarH1ToL2 q (v r) =ᵐ[riemannianVolumeMeasure I M q]
        fun x => riemannianVolumeDensity (g (c - projIcc 0 T hT.le r)) q x * z r x) →
      ∀ᵐ r ∂volume.restrict (Icc a b),
        (fun y => W (r, y)) =ᵐ[volume.restrict O₀] fun y => z r (κ y) := by
  intro ν μ₀ Q U κ W hW hv
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  have hO₀s := hO₀O.trans (subset_closure.trans hOs)
  have htmeas : volume.restrict (Icc a b) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Icc h0a hbT) le_rfl
  have hxmeas : (volume : Measure Eucl).restrict O₀ ≤ volume.restrict O :=
    Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl
  have hU := (chart_product_slices q α hO hOc hOs v).1
  filter_upwards [Measure.ae_ae_of_ae_prod hW, ae_mono htmeas hU,
    ae_mono htmeas hv, ae_restrict_mem measurableSet_Icc] with r hj hu hz hr
  have hpair := ae_chartInverse_of_ae q α hO₀.measurableSet hO₀c hO₀s hz
  have hrT : r ∈ Icc (0 : ℝ) T := ⟨h0a.trans hr.1, hr.2.trans hbT⟩
  filter_upwards [hj, ae_mono hxmeas hu, hpair] with y hjy huy hpy
  calc
    W (r, y) = riemannianVolumeDensity q (g (c - r)) (κ y) * U (r, y) := hjy
    _ = riemannianVolumeDensity q (g (c - r)) (κ y) *
        (riemannianVolumeDensity (g (c - projIcc 0 T hT.le r)) q (κ y) * z r (κ y)) :=
      congrArg (fun u => riemannianVolumeDensity q (g (c - r)) (κ y) * u) (huy.trans hpy)
    _ = z r (κ y) := by
      simp only [projIcc_of_mem hT.le hrT, ← mul_assoc,
        riemannianVolumeDensity_mul_swap, one_mul]

set_option maxHeartbeats 4800000 in
-- Retained completed default-limit exhaustion normalizing the canonical coordinate witnesses.
/-- The actual unweighted canonical coordinate contractions have first weak jets and H2 slices. -/
theorem native_canonical_coordinate_first_jet {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hsp : nativeCanonicalVectorSpacetimeEquationContract S k hT ht hw) :
    nativeCanonicalCoordinateFirstJetContract S k hT ht := by
  classical
  have hinterior := native_canonical_coordinate_interior S hS k hT hreg ht hw hsp
  unfold nativeCanonicalCoordinateFirstJetContract
  intro q O _σ Test hc pt V qV α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
    hcf η ξ hξ μ₀ κ
  have hi := hinterior V α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
  obtain ⟨B, hB, hb, N₀, hN₀, hZ⟩ := hi
  let g := fun r => (S.family.metric r).restrictOpen V.val
  let Drev := reversedInterval D c
  have hg := reversed_metric_smooth (solutionOnRestrictOpen S V.val)
    (isSolutionOn_restrictOpen S hS V.val) c
  have habS : Icc a b ⊆ Drev.regular := fun r hr =>
    hreg r ⟨h0a.le.trans hr.1, hr.2.trans hbT.le⟩
  let w := fun p : ℝ × Eucl => riemannianVolumeDensity qV (g (c - p.1)) (κ p.2)
  have hws : ContDiffOn ℝ ∞ w (Drev.regular ×ˢ Ω) :=
    density_chart_smooth qV hg α (subset_closure.trans hΩs)
  obtain ⟨C, hC, hweight⟩ := weighted_first_jet qV h0a.le hbT.le α hΩ hΩc hΩs
    hΩ₀ hΩ₀Ω Drev.regular_isOpen habS w hws
  refine ⟨B, hB, hb, C * N₀, mul_nonneg hC hN₀, ?_⟩
  intro Z
  obtain ⟨v, Hess, Dt, hnorm, hcomponents⟩ := hZ Z
  have hjets (i) :
      ∃ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
        productJetNormSq 1 J ≤ C * (‖v i‖ ^ 2 + ‖Dt i‖ ^ 2) ∧
        HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ Ω₀) (J []) J ∧
        (∀ᵐ r ∂volume.restrict (Icc a b),
          (fun y => J [] (r, y)) =ᵐ[volume.restrict Ω₀]
            fun y => vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
              (hc.choose V Z (pt r)) (κ y)) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b),
          MemWkp 2 2 (fun y => J [] (r, y)) Ω₀) := by
    have hvi := hcomponents i
    obtain ⟨Ji, hJn, hJ, hW⟩ := hweight (v i) (Dt i) hvi.2.2.2 hvi.2.2.1
    refine ⟨Ji, hJn, ⟨EventuallyEq.rfl, hJ.2⟩, ?_, hW⟩
    exact unweighted_chart_identification qV g hT h0a.le hbT.le α hΩ hΩc hΩs
      hΩ₀ hΩ₀Ω (v i)
      (fun r => vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
        (hc.choose V Z (pt r))) (Ji []) hJ.1 (hvi.1.mono fun _ hr => hr.1)
  choose J hJn hJw hJid hJH2 using hjets
  refine ⟨J, ?_, fun i => ⟨hJw i, hJid i, hJH2 i⟩⟩
  calc
    _ ≤ ∑ i, C * (‖v i‖ ^ 2 + ‖Dt i‖ ^ 2) := Finset.sum_le_sum fun i _ => hJn i
    _ = C * ∑ i, (‖v i‖ ^ 2 + ‖Dt i‖ ^ 2) := (Finset.mul_sum ..).symm
    _ ≤ C * ∑ i, (‖v i‖ ^ 2 + ‖Dt i‖ ^ 2 + ∑ j, ∑ l, ‖Hess i j l‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
          Finset.sum_nonneg fun l _ => sq_nonneg _)) hC
    _ ≤ C * N₀ := mul_le_mul_of_nonneg_left hnorm hC

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
