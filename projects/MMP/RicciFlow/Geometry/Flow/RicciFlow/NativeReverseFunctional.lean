/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTestedPrimitive

/-! # The physical reverse functional and all forward paths -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- A single norm-continuous dual realized by the original reverse heat.
It pairs constantly with every weak forward heat path on the same slab. -/
def nativeConservedFunctional {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (p : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)) →L[ℝ] ℝ) : Prop :=
  let pt := projIcc 0 T hT.le
  let μ := fun t => riemannianVolumeMeasure I M (S.family.metric (c - T + t))
  Continuous p ∧
    (∀ t ∈ Icc (0 : ℝ) T,
      ∀ z : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)),
      Integrable (fun x => F.scalarL2 k (pt (T - t)) x * z x) (μ t) ∧
      p t z = ∫ x, F.scalarL2 k (pt (T - t)) x * z x ∂μ t) ∧
    ∀ V u, nativeForwardHeatPath S hT F V u →
      ∀ t ∈ Icc (0 : ℝ) T, p t (u (pt t)) = p 0 (u (pt 0))

/-- Restriction to the minimal Sobolev space has a genuine time derivative
in the dual, with the positive energy sign in chronological time. -/
def nativeReverseFunctionalContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ F : NativeSlabEvolution (c := c) S hT,
    let q := S.family.metric c
    let μ := riemannianVolumeMeasure I M q
    let g := fun t => S.family.metric (c - T + t)
    let j := scalarH1ToL2 q
    let L := Lp ℝ 2 μ
    ∀ k : L, ∃ p : ℝ → L →L[ℝ] ℝ, nativeConservedFunctional S hT F k p ∧
      let pt := projIcc 0 T hT.le
      let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
        F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
      let e := scalarMetricFamilyEnergy q g hb
      ∃ a : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
        (∀ t ∈ Icc (0 : ℝ) T, ∀ z, a.toFun t z = p t (j z)) ∧
        (∀ᵐ t ∂timeMeasure T, (F.scalarL2 k (pt (T - t)) = j (F.scalarH1 k (T - t))) ∧
          a.deriv t = e (pt t) (F.scalarH1 k (T - t)))

open private reverse_memLp reverse_ae from
  RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassContinuousEnergy
open private reverse_dual_trace energy_transport_congr from
  RicciFlow.Geometry.Flow.RicciFlow.NativeHeatDuality
open private chronological_variation from
  RicciFlow.Geometry.Flow.RicciFlow.NativeForwardDissipation

/-- The chronological adjoint is fixed by the terminal datum. Moving-mass
duality gives conservation against every admitted forward path. -/
theorem native_reverse_functional {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeReverseFunctionalContract S := by
  classical
  intro hS c T hT hKD F q μ g j L k
  let K := Icc (0 : ℝ) T
  let pt := projIcc 0 T hT.le
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let J := scalarL2MetricFamilyMass q g hb
  let e := scalarMetricFamilyEnergy q g hb
  let v := fun t : ℝ => F.scalarL2 k (pt (T - t))
  let p := fun t : ℝ => J (pt t) (v t)
  obtain ⟨R, B, hB, hR, hRc, hRb, hLip, hder⟩ := chronological_variation S hS hT hKD F
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨B, hB⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hv : Continuous v := (F.scalarL2 k).continuous.comp
    (continuous_projIcc.comp (continuous_const.sub continuous_id))
  have hpc : Continuous p := (hJ.comp continuous_projIcc).clm_apply hv
  let gr := fun t => S.family.metric (c - t)
  let hbr := fun t (ht : t ∈ K) =>
    F.metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  let er := scalarMetricFamilyEnergy q gr hbr
  have hr (t : ℝ) (ht : t ∈ K) : T - t ∈ K :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  have hclock (t : ℝ) (ht : t ∈ K) : gr (pt (T - t)) = g (pt t) := by
    simp only [g, gr, pt, projIcc_of_mem hT.le ht, projIcc_of_mem hT.le (hr t ht)]
    congr 1
    ring
  have henergy (t : ℝ) (ht : t ∈ K) : er (pt (T - t)) = e (pt t) :=
    energy_transport_congr q _ _ _ _ (hclock t ht)
  obtain ⟨a₀, _, had, _, hva, hav⟩ := F.scalarWeak k
  obtain ⟨a, ha, hd⟩ := reverse_dual_trace hT a₀
  have hap (t : ℝ) (ht : t ∈ K) (z) : a.toFun t z = p t (j z) := by
    have hi : a₀.toFun (T - t) = a₀.toFun (pt (T - t)) := by
      simp only [pt, projIcc_of_mem hT.le (hr t ht)]
    rw [ha t ht, hi, ← hav, (scalarL2MetricFamilyMass_pair q gr hbr
      (pt (T - t)) (v t) (j z)).2, hclock t ht]
    exact (scalarL2MetricFamilyMass_pair q g hb (pt t) (v t) (j z)).2.symm
  have had' : ∀ᵐ t ∂timeMeasure T, v t = j (F.scalarH1 k (T - t)) ∧
      a.deriv t = e (pt t) (F.scalarH1 k (T - t)) := by
    filter_upwards [reverse_ae (le_rfl : T ≤ T) hva, hd, reverse_ae (le_rfl : T ≤ T) had,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t hv' hd' ha' ht
    refine ⟨hv', ?_⟩
    rw [hd', ha', neg_neg, ← henergy t ht]
  refine ⟨p, ⟨hpc, ?_, ?_⟩, a, hap, had'⟩
  · intro t ht b
    simpa only [p, J, v, pt, projIcc_of_mem hT.le ht] using
      scalarL2MetricFamilyMass_pair q g hb (pt t) (v t) b
  intro V u hpath
  have huc : Continuous u := (native_forward_dissipation S hS c T hT hKD F V u hpath).1
  obtain ⟨_, hu, b, hbval, hbd⟩ := hpath
  let hU := reverse_memLp (le_rfl : T ≤ T) (F.scalarH1 k)
  let U : timeL2 (TensorH1Compl q 0 0) T := hU.toLp (fun t => F.scalarH1 k (T - t))
  have hvu : v =ᵐ[timeMeasure T] fun t => j (U t) := by
    filter_upwards [had', hU.coeFn_toLp] with t ht hu'
    exact ht.1.trans (congrArg j hu'.symm)
  have hma : a.toFun =ᵐ[timeMeasure T] fun t => (J (pt t) (j (U t))).comp j := by
    filter_upwards [hvu, ae_restrict_mem (μ := volume) measurableSet_Icc] with t hv' ht
    ext z
    rw [hap t ht, ← hv']
    rfl
  have hmb : b.toFun =ᵐ[timeMeasure T] fun t => (J (pt t) (j (V t))).comp j := by
    filter_upwards [hu, ae_restrict_mem (μ := volume) measurableSet_Icc] with t hu' ht
    ext z
    rw [hbval t ht z, ← hu']
    exact (scalarL2MetricFamilyMass_pair q g hb (pt t) (u (pt t)) (j z)).2.symm
  have hsym (t : K) (x y : L) : J t x y = J t y x := by
    rw [(scalarL2MetricFamilyMass_pair q g hb t x y).2,
      (scalarL2MetricFamilyMass_pair q g hb t y x).2]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hRs (t : K) (x y : L) : R t x y = R t y x := by
    rw [hR, hR]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => congrArg (_ * ·) (mul_comm _ _))
  have hc (x y : L) : Continuous (fun t => R t x y) :=
    hRc.comp (continuous_id.prodMk (continuous_const (y := (x, y))))
  obtain ⟨_, _, Y, _, _, _, _, hFTC, _, hUnique⟩ :=
    exists_weak_moving_mass_pairing hT j J R hJ hc hB hRb hsym hRs hder V U b a hmb hma
  let Pair := fun t => p t (u (pt t))
  have hPa : Pair =ᵐ[timeMeasure T] fun t => J (pt t) (j (V t)) (j (U t)) := by
    filter_upwards [hu, hvu] with t ht ht'
    dsimp only [Pair, p]
    rw [ht, ht', hsym]
  have hPc : Continuous Pair := hpc.clm_apply (huc.comp continuous_projIcc)
  have heq : EqOn Pair Y K := hUnique Pair hPc.continuousOn hPa
  have hRate : (fun t => b.deriv t (U t) + a.deriv t (V t) -
      R (pt t) (j (V t)) (j (U t))) =ᵐ[timeMeasure T] (fun _ => (0 : ℝ)) := by
    filter_upwards [hbd, had', hU.coeFn_toLp] with t ht ht' hu'
    rw [ht (U t), ht'.2, hR, hu']
    have hmul : (∫ x, metricScalarAt (g (pt t)) x * j (V t) x * j (F.scalarH1 k (T - t)) x
        ∂riemannianVolumeMeasure I M (g (pt t))) =
        ∫ x, metricScalarAt (g (pt t)) x * (j (V t) x * j (F.scalarH1 k (T - t)) x)
          ∂riemannianVolumeMeasure I M (g (pt t)) :=
      integral_congr_ae (ae_of_all _ fun _ => mul_assoc _ _ _)
    rw [hmul, (scalarMetricFamilyForms_symm q g hb (pt t) (F.scalarH1 k (T - t)) (V t)).2]
    ring
  intro t ht
  have h0 : (0 : ℝ) ∈ K := ⟨le_rfl, hT.le⟩
  have hz := hFTC 0 h0 t ht
  rw [intervalIntegral.integral_congr_ae_restrict
    (ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0 ht)) le_rfl) hRate),
    intervalIntegral.integral_zero] at hz
  change Pair t = Pair 0
  rw [heq ht, heq h0]
  linarith

end DifferentialGeometry.PDE.RicciFlow
end
