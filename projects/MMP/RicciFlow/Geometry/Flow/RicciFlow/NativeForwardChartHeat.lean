/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardMaximum
import RicciFlow.Analysis.Sobolev.ScalarOriginalChartHeatEquation
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDual

/-! # Interior smoothness of the forward Dirichlet path -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- One smooth scalar on the whole inner cylinder, recovering the path at every
interior clock and retaining every spatial essential bound at that clock. -/
def nativeForwardChartSmooth {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) : Prop :=
  let pt := projIcc 0 T hT.le
  let μ := riemannianVolumeMeasure I M (S.family.metric c)
  ∀ (α : M) (O O₀ : Set Eucl), IsOpen O → IsCompact (closure O) →
    closure O ⊆ Chart.chartTargetEuclid (I := I) α → IsOpen O₀ → closure O₀ ⊆ O →
    ∀ a b : ℝ, 0 < a → a < b → b < T →
      ∃ v : ℝ × Eucl → ℝ, ContDiffOn ℝ ∞ v (Ioo a b ×ˢ O₀) ∧
        ∀ t ∈ Ioo a b,
          ((fun y => u (pt t) (scalarHeatChartInverse (I := I) α y)) =ᵐ[volume.restrict O₀]
            fun y => v (t, y)) ∧
          ∀ B : ℝ, (∀ᵐ x ∂μ, |u (pt t) x| ≤ B) → ∀ y ∈ O₀, |v (t, y)| ≤ B

/-- Every weak solution with the physical mass dual has smooth interior slices. -/
def nativeForwardChartHeatContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (V u),
      nativeForwardHeatPath S hT F V u → nativeForwardChartSmooth S hT (c := c) u

variable {D : RealTimeInterval} {c T : ℝ}

open private dual_integrable from
  RicciFlow.Analysis.Parabolic.TimeSobolev.WeakDualTranslation in
private lemma test_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hT : 0 < T) (p : timeH1 (X →L[ℝ] ℝ) T) (b : X)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηT : η T = 0) :
    Integrable (fun r => deriv η r * p.toFun r b + η r * p.deriv r b) (timeMeasure T) ∧
    (∫ r, deriv η r * p.toFun r b + η r * p.deriv r b ∂timeMeasure T) =
      -η 0 * p.toFun 0 b := by
  let f := fun r => η r • b
  have hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) T) := (hη.smul contDiff_const).contDiffOn
  let v := timeH1.ofContDiffOn hT.le f hf
  have hv : EqOn v.toFun f (Icc (0 : ℝ) T) := timeH1.toFun_ofContDiffOn hT.le f hf
  have hl := dual_integrable (memLp_of_continuousOn p.continuousOn_toFun) (Lp.memLp v.deriv)
  have hr := dual_integrable (Lp.memLp p.deriv) (memLp_of_continuousOn v.continuousOn_toFun)
  have he : (fun r => p.toFun r (v.deriv r) + p.deriv r (v.toFun r)) =ᵐ[timeMeasure T]
      fun r => deriv η r * p.toFun r b + η r * p.deriv r b := by
    filter_upwards [timeH1.deriv_ofContDiffOn hT.le f hf, ae_restrict_mem measurableSet_Icc]
      with r hd hm
    have hd' : deriv f r = deriv η r • b :=
      (((hη.differentiable one_ne_zero) r).hasDerivAt.smul_const b).deriv
    change v.deriv r = deriv f r at hd
    rw [hd, hd', hv hm]
    simp only [f, map_smul, smul_eq_mul]
  refine ⟨(hl.add hr).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_add hl hr,
    timeH1.integral_dual_deriv_add_deriv_dual hT.le p v,
    hv (show T ∈ Icc (0 : ℝ) T from ⟨hT.le, le_rfl⟩),
    hv (show 0 ∈ Icc (0 : ℝ) T from ⟨le_rfl, hT.le⟩)]
  simp only [f, hηT, zero_smul, map_zero, map_smul, smul_eq_mul, zero_sub, neg_mul]

private lemma zero_jet {n : ℕ} (m : ℕ) (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) :
    HasProductWeakJet m μ Ω (0 : Lp ℝ 2 μ) (fun _ => 0) := by
  refine ⟨EventuallyEq.rfl, ?_⟩
  intro w _ d φ _ _ _
  have hz (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
      (fun p => (0 : Lp ℝ 2 μ) p * f p) =ᵐ[μ] fun _ => (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with p hp
    rw [hp]
    exact zero_mul _
  refine ⟨(integrable_zero _ _ _).congr (hz _).symm,
    (integrable_zero _ _ _).congr (hz _).symm, ?_⟩
  rw [integral_congr_ae (hz (fun p => fderiv ℝ φ p (jetDirection d))),
    integral_congr_ae (hz φ), integral_zero, neg_zero]

open private scalar_core_ae volume_ac from
  RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual in
private lemma original_tests
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (hu : nativeForwardHeatPath S hT F V u) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - T + t)
    let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
      F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
    let pt := projIcc 0 T hT.le
    let μ := fun t => riemannianVolumeMeasure I M (g (pt t))
    let e := scalarMetricFamilyEnergy q g hb
    let L := Lp ℝ 2 (riemannianVolumeMeasure I M q)
    let j := scalarH1ToL2 q
    ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let b := smoothToTensorH1Compl q 0 0 ⟨SmoothCcTensor.ofScalar q ψ hψ hψc⟩
      let P := fun r => ∫ x, j (V r) x * ψ x ∂μ r
      let Q := fun r => (∫ x, (0 : timeL2 L T) r x * ψ x ∂μ r) - e (pt r) (V r) b -
        ∫ x, metricScalarAt (g (pt r)) x * j (V r) x * ψ x ∂μ r
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η T = 0 →
        Integrable (fun r => deriv η r * P r + η r * Q r) (timeMeasure T) ∧
        (∫ r, deriv η r * P r + η r * Q r ∂timeMeasure T) =
          -η 0 * ∫ x, u (pt 0) x * ψ x ∂riemannianVolumeMeasure I M (g 0) := by
  intro q g hb pt μ e L j ψ hψ hψc b P Q η hη hηT
  obtain ⟨_, ha, p, hp, hd⟩ := hu
  have hp' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
      p.toFun r b = ∫ x, u (pt r) x * ψ x ∂μ r := by
    rw [hp r hr b]
    apply integral_congr_ae
    filter_upwards [scalar_core_ae q g (pt r) ψ hψ hψc] with x hx
    exact congrArg (u (pt r) x * ·) hx
  have he : (fun r => deriv η r * p.toFun r b + η r * p.deriv r b) =ᵐ[timeMeasure T]
      fun r => deriv η r * P r + η r * Q r := by
    filter_upwards [ha, hd, Lp.coeFn_zero L 2 (timeMeasure T),
      ae_restrict_mem measurableSet_Icc] with r hr hdr hzero hm
    have hp0 : p.toFun r b = P r := by
      change u (pt r) = j (V r) at hr
      rw [hp' r hm, hr]
    have hload : (∫ x, (0 : timeL2 L T) r x * ψ x ∂μ r) = 0 := by
      change (0 : timeL2 L T) r = 0 at hzero
      rw [hzero]
      apply integral_eq_zero_of_ae
      filter_upwards [(volume_ac q g (pt r)).ae_eq
        (Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M q))] with x hx
      rw [hx]
      exact zero_mul _
    have hd0 : p.deriv r b = Q r := by
      dsimp only [Q]
      rw [hload, zero_sub, hdr b]
      congr 1
      apply integral_congr_ae
      filter_upwards [scalar_core_ae q g (pt r) ψ hψ hψc] with x hx
      exact congrArg (metricScalarAt (g (pt r)) x * j (V r) x * ·) hx
    rw [hp0, hd0]
  obtain ⟨hi, hid⟩ := test_dual hT p b hη hηT
  refine ⟨hi.congr he, ?_⟩
  rw [← integral_congr_ae he, hid, hp' 0 ⟨le_rfl, hT.le⟩]
  have h0 : (pt 0 : ℝ) = 0 := congrArg Subtype.val
    (projIcc_of_mem hT.le (show 0 ∈ Icc (0 : ℝ) T from ⟨le_rfl, hT.le⟩))
  dsimp only [μ]
  rw [h0]

private lemma every_slice {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) {a b : ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v (Ioo a b ×ˢ O))
    {u : ℝ → Lp ℝ 2 (volume.restrict O)} (hu : Continuous u)
    (ha : ∀ᵐ r ∂volume.restrict (Icc a b), (u r : _ → ℝ) =ᵐ[volume.restrict O]
      fun y => v (r, y)) (t : ℝ) (ht : t ∈ Ioo a b) :
    (u t : _ → ℝ) =ᵐ[volume.restrict O] fun y => v (t, y) := by
  obtain ⟨r, hr, hrt⟩ := mem_closure_iff_seq_limit.mp
    (Measure.dense_of_ae (ae_imp_of_ae_restrict ha) t)
  obtain ⟨φ, hφ, hlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hu.tendsto t).comp hrt)).exists_seq_tendsto_ae
  have ht' := hrt.comp hφ.tendsto_atTop
  have hall (k : ℕ) : ∀ᵐ y ∂volume.restrict O,
      r (φ k) ∈ Icc a b → u (r (φ k)) y = v (r (φ k), y) := by
    by_cases hm : r (φ k) ∈ Icc a b
    · exact (hr (φ k) hm).mono (fun _ h _ => h)
    · exact ae_of_all _ fun _ h => (hm h).elim
  filter_upwards [hlim, ae_all_iff.mpr hall, ae_restrict_mem hO.measurableSet] with y hy he hyO
  have hvt := hv.continuousAt ((isOpen_Ioo.prod hO).mem_nhds
    (show (t, y) ∈ Ioo a b ×ˢ O from ⟨ht, hyO⟩))
  apply tendsto_nhds_unique hy
  apply (hvt.tendsto.comp (ht'.prodMk_nhds (tendsto_const_nhds (x := y)))).congr'
  filter_upwards [ht'.eventually (Icc_mem_nhds ht.1 ht.2)] with k hk
  exact (he k hk).symm

private lemma sharp_on_chart {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsOpen O) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v O)
    {B : ℝ} (ha : ∀ᵐ y ∂volume.restrict O, |v y| ≤ B) : ∀ y ∈ O, |v y| ≤ B := by
  have he : (fun y => min |v y| B) =ᵐ[volume.restrict O] fun y => |v y| :=
    ha.mono fun _ h => min_eq_left h
  have hm := Measure.eqOn_open_of_ae_eq he hO (hv.abs.inf continuousOn_const) hv.abs
  exact fun y hy => min_eq_left_iff.mp (hm hy)

omit [SigmaCompactSpace M] in
private lemma forward_metric (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (hKD : Icc (c - T) c ⊆ D.regular) :
    let g := fun r => S.family.metric (c - T + r)
    MetricFamilySmoothOn (D.timeShift (c - T)) g ∧
    Icc (0 : ℝ) T ⊆ (D.timeShift (c - T)).regular ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t := by
  let Sf := S.timeShift (c - T)
  have hSf : IsSolutionOn Sf := isSolutionOn_timeShift hS (c - T)
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : c - T + t ∈ D.regular :=
    hKD ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  have hgf : Sf.family.metric = fun t => S.family.metric (c - T + t) := by
    funext t
    exact congrArg S.family.metric (add_comm t (c - T))
  have hg : MetricFamilySmoothOn (D.timeShift (c - T))
      (fun t => S.family.metric (c - T + t)) := hgf ▸ hSf.smoothMetric
  have hsub : Icc (0 : ℝ) T ⊆ (D.timeShift (c - T)).regular := by
    intro t ht
    change t + (c - T) ∈ D.regular
    simpa only [add_comm t (c - T)] using hreg t ht
  let g := fun r => S.family.metric (c - T + r)
  have hpde : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t := by
    intro t ht x v w
    have hd := metricDerivAt Sf hSf ⟨t, hsub ht⟩ x v w
    simpa only [g, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, Sf, SolutionOn.timeShift_family_metric,
      SolutionOn.timeShift_base, SolutionFamily.timeShift_metric,
      SolutionOn.family_metric, add_comm] using hd
  exact ⟨hg, hsub, hpde⟩

private lemma zero_chart_jet {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {O : Set (EuclideanSpace ℝ (Fin n))}
    (R : X →L[ℝ] Lp ℝ 2 (volume.restrict O)) (T : ℝ) (m : ℕ) :
    HasProductWeakJet m ((timeMeasure T).prod (volume.restrict O)) (Ioo 0 T ×ˢ O)
      (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (R.compLpL 2 (timeMeasure T) (0 : timeL2 X T))) (fun _ => 0) := by
  rw [map_zero (R.compLpL 2 (timeMeasure T)), map_zero]
  exact zero_jet _ _ _

set_option maxHeartbeats 600000 in
-- The kernel compares Sobolev and product L² instances in the full jet recurrence.
private lemma forward_jet
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (hS : IsSolutionOn S) (hKD : Icc (c - T) c ⊆ D.regular)
    (hu : nativeForwardHeatPath S hT F V u)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T)
    {O₀ : Set Eucl} (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) (m : ℕ) :
    let q := S.family.metric c
    let ν := timeMeasure T
    let μProd := ν.prod ((volume : Measure Eucl).restrict O)
    let ν₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O₀)
    let R := chartRestrictionLp q α hO.measurableSet hOc hOs 2
    let Q := R.comp (scalarH1ToL2 q)
    let U : Lp ℝ 2 μProd := (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
      (Q.compLpL 2 ν V)
    ∃ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 ν₀,
      HasProductWeakJet m ν₀ (Ioo a b ×ˢ O₀) U J := by
  obtain ⟨hg, hsub, hpde⟩ := forward_metric S hS hKD
  have h := scalarWeakBoundaryJetBootstrap (S.family.metric c) hg hT hsub
    (fun t ht => F.metricBound (c - T + t)
      ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩) hpde α hO hOc hOs ha hab hb hO₀ hO₀O m
  intro q ν μProd ν₀ R Q U
  have hz := zero_chart_jet R T m
  have hj := h.choose_spec.2 (u (projIcc 0 T hT.le 0)) 0 V
    (original_tests S hT F V u hu) (fun _ => 0) hz
  have her := hj.choose_spec.choose_spec.1
  exact ⟨hj.choose, her.1, fun w hw => her.2 w (Nat.lt_succ_of_lt hw)⟩


private lemma chart_lift
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (hS : IsSolutionOn S) (hKD : Icc (c - T) c ⊆ D.regular)
    (hu : nativeForwardHeatPath S hT F V u)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T)
    {O₀ : Set Eucl} (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
    let q := S.family.metric c
    let pt := projIcc 0 T hT.le
    let R := chartRestrictionLp q α hO.measurableSet hOc hOs 2
    ∃ v : ℝ × Eucl → ℝ, ContDiffOn ℝ ∞ v (Ioo a b ×ˢ O₀) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), (R (u (pt t)) : Eucl → ℝ) =ᵐ[volume.restrict O₀]
        fun y => v (t, y) := by
  intro q pt R
  let Q := R.comp (scalarH1ToL2 q)
  let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 (timeMeasure T) V)
  obtain ⟨v, hv, he, _⟩ := exists_smoothRepresentative_of_productWeakJets a b O₀ hO₀ U
    (forward_jet S hT F V u hS hKD hu α hO hOc hOs ha hab hb hO₀ hO₀O)
  refine ⟨v, hv, ?_⟩
  have hsub : Icc a b ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha.le hb.le
  have hU := Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) Q V
  filter_upwards [Measure.ae_ae_of_ae_prod he,
    ae_restrict_of_ae_restrict_of_subset hsub hu.2.1,
    ae_restrict_of_ae_restrict_of_subset hsub hU] with t ht hu' hU'
  change u (pt t) = scalarH1ToL2 q (V t) at hu'
  rw [hu']
  have hres := ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hO₀O) hU'
  exact EventuallyEq.trans (EventuallyEq.symm hres) ht

/-- Smoothness of the same physical path, with no exceptional interior clock. -/
theorem native_forward_chart_heat
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardChartHeatContract S := by
  intro hS c T hT hKD F V u hu
  unfold nativeForwardChartSmooth
  intro pt μ α O O₀ hO hOc hOs hO₀ hO₀O a b ha hab hb
  obtain ⟨v, hv, he⟩ := chart_lift S hT F V u hS hKD hu α hO hOc hOs ha hab hb hO₀ hO₀O
  have hu' := (native_forward_dissipation S hS c T hT hKD F V u hu).1
  have hc₀ := hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  have hs₀ := hO₀O.trans (subset_closure.trans hOs)
  let q := S.family.metric c
  let R₀ := chartRestrictionLp q α hO₀.measurableSet hc₀ hs₀ 2
  have hc : Continuous (fun t => R₀ (u (pt t))) :=
    R₀.continuous.comp (hu'.comp (continuous_projIcc (h := hT.le)))
  have hrep (t : ℝ) := chartRestrictionLp_coeFn q α hO₀.measurableSet hc₀ hs₀ 2 (u (pt t))
  have he' : ∀ᵐ t ∂volume.restrict (Icc a b),
      (R₀ (u (pt t)) : Eucl → ℝ) =ᵐ[volume.restrict O₀] fun y => v (t, y) := by
    filter_upwards [he] with t ht
    have heq := chartRestrictionLp_coeFn q α hO.measurableSet hOc hOs 2 (u (pt t))
    exact (hrep t).trans (EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hO₀O) heq.symm) ht)
  refine ⟨v, hv, ?_⟩
  intro t ht
  have heq := (hrep t).symm.trans (every_slice hO₀ hv.continuousOn hc he' t ht)
  refine ⟨heq, ?_⟩
  intro B hB
  apply sharp_on_chart hO₀ (v := fun y => v (t, y))
    (hv.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨ht, hy⟩))
  filter_upwards [heq, ae_chartInverse_of_ae q α hO₀.measurableSet hc₀ hs₀ hB] with y hy h
  rw [← hy]
  exact h

end DifferentialGeometry.PDE.RicciFlow
end
