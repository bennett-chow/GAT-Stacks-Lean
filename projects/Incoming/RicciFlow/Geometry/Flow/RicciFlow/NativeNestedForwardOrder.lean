/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual

/-! # Native forward heat comparison on nested domains -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The actual positive forward operators increase with the original domain.
The smaller datum is the canonical restriction of the larger local L2 datum. -/
def nativeNestedForwardOrderContract
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT) : Prop :=
  let q := S.family.metric c
  let qU := q.restrictOpen U
  let qV := q.restrictOpen V
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
  let R := (exists_unique_scalar_open_L2_restriction qU W).choose
  let E := scalarOpenL2Isometry qU W
  let LU := Lp ℝ 2 (riemannianVolumeMeasure I U qU)
  let LV := Lp ℝ 2 (riemannianVolumeMeasure I V qV)
  ∃ (PU : LU →L[ℝ] LU) (PV : LV →L[ℝ] LV),
    nativeForwardEndpointPairing (solutionOnRestrictOpen S U) hT FU PU ∧
    nativeForwardEndpointPairing (solutionOnRestrictOpen S V) hT FV PV ∧
    (∀ f : LU, (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ f x) →
      ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
        E (Js.symm (PV (Js (R f)))) x ≤ PU f x) ∧
    (∀ (QU : LU →L[ℝ] LU) (QV : LV →L[ℝ] LV),
      nativeForwardEndpointPairing (solutionOnRestrictOpen S U) hT FU QU →
      nativeForwardEndpointPairing (solutionOnRestrictOpen S V) hT FV QV →
      QU = PU ∧ QV = PV)


omit [I.Boundaryless] in
private lemma volume_ac (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) :
    riemannianVolumeMeasure I M h ≪ riemannianVolumeMeasure I M q :=
  Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q h
    (zero_lt_one.trans_le hb.1) (fun x v => (hb.2 x (mem_univ x) v).2))

open private scalar_open_mass from RicciFlow.Analysis.Sobolev.OpenFamilyForms in
private lemma open_cross_mass (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C CW : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (W : TopologicalSpace.Opens M) [SigmaCompactSpace W]
    (hbW : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set W)
      (q.restrictOpen W) ((g t).restrictOpen W) CW) (t : K)
    (a : Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (b : Lp ℝ 2 (riemannianVolumeMeasure I W (q.restrictOpen W))) :
    let R := (exists_unique_scalar_open_L2_restriction q W).choose
    scalarL2MetricFamilyMass q g hb t a (scalarOpenL2Isometry q W b) =
      scalarL2MetricFamilyMass (q.restrictOpen W) (fun r => (g r).restrictOpen W)
        hbW t (R a) b := by
  intro R
  let L := scalarOpenL2Isometry q W
  have he : scalarL2MetricFamilyMass q g hb t a (L b) =
      scalarL2MetricFamilyMass q g hb t (L (R a)) (L b) := by
    rw [(scalarL2MetricFamilyMass_pair q g hb t a (L b)).2,
      (scalarL2MetricFamilyMass_pair q g hb t (L (R a)) (L b)).2]
    apply integral_congr_ae
    have hac := volume_ac q (g t) (hb t t.property)
    filter_upwards [hac.ae_eq
      ((exists_unique_scalar_open_L2_restriction q W).choose_spec.1.2.2.2.2.1 a),
      hac.ae_le (scalarOpenL2Isometry_zero_off q W b)] with x hx hz
    change L (R a) x = (W : Set M).indicator (a : M → ℝ) x at hx
    rw [hx]
    by_cases hmem : x ∈ W
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem, hz hmem]
      simp only [mul_zero]
  exact he.trans (scalar_open_mass q g hb W hbW t (R a) b)

open private scalar_mass from RicciFlow.Analysis.Sobolev.NestedLocalFamilyForms in
private lemma nested_cross_mass (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {CU CV : ℝ}
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (hbU : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set U)
      (q.restrictOpen U) ((g t).restrictOpen U) CU)
    (hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V)
      (q.restrictOpen V) ((g t).restrictOpen V) CV) (t : K) :
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let R := (exists_unique_scalar_open_L2_restriction (q.restrictOpen U) W).choose
    ∀ (a : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)))
      (b : Lp ℝ 2 (riemannianVolumeMeasure I V (q.restrictOpen V))),
    scalarL2MetricFamilyMass (q.restrictOpen U) (fun r => (g r).restrictOpen U)
        hbU t a (scalarOpenL2Isometry (q.restrictOpen U) W (Js.symm b)) =
      scalarL2MetricFamilyMass (q.restrictOpen V) (fun r => (g r).restrictOpen V)
        hbV t (Js (R a)) b := by
  intro W _σW Js R a b
  have hbW : ∀ r ∈ K, MetricUniformEquivalentOn (univ : Set W)
      ((q.restrictOpen U).restrictOpen W) (((g r).restrictOpen U).restrictOpen W) CU :=
    fun r hr => ⟨(hbU r hr).1, fun x _ v => (hbU r hr).2 x.val (mem_univ _) v⟩
  rw [open_cross_mass (q.restrictOpen U) (fun r => (g r).restrictOpen U)
    hbU W hbW t a (Js.symm b)]
  have he := scalar_mass q g K hVU hbV hbW t (R a) (Js.symm b)
  change scalarL2MetricFamilyMass (q.restrictOpen V) (fun r => (g r).restrictOpen V)
    hbV t (Js (R a)) (Js (Js.symm b)) = _ at he
  rw [Js.apply_symm_apply] at he
  exact he.symm

open private selected_local_comparison from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily in
private lemma nested_backward_order
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT) :
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let R := (exists_unique_scalar_open_L2_restriction qU W).choose
    let L := scalarOpenL2Isometry qU W
    ∀ k : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ k x) →
    ∀ t : Icc (0 : ℝ) T,
      ∀ᵐ x ∂riemannianVolumeMeasure I U ((S.family.metric (c - t)).restrictOpen U),
        L (Js.symm (FV.scalarL2 (Js (R k)) t)) x ≤ FU.scalarL2 k t x := by
  intro q qU W _σW Js R L k hk t
  let Z : ∀ x : M, TangentSpace I x := fun _ => 0
  have hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) :=
    (Bundle.contMDiff_zeroSection (IB := I) (F := E) (n := ∞) ℝ
      (TangentSpace I : M → Type _)).continuous.measurable
  have hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1 :=
    ae_of_all _ fun x => by simp [Z]
  have hc := (selected_local_comparison S hS hT hKD hVU FU FV Z hZ hunit k hk).2.1 t
  let gU := ((S.family.metric (c - t)).restrictOpen U)
  have hn := (VectorPhysicalNorm.exists_unique_physical_vector_norm gU).choose_spec.1.2.2.1
  have hs := (volume_ac qU gU (FU.metricBound (c - t)
    ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)).ae_eq
      (Lp.coeFn_sub (FU.scalarL2 k t) (L (Js.symm (FV.scalarL2 (Js (R k)) t))))
  have hp : ∀ᵐ x ∂riemannianVolumeMeasure I U gU,
      0 ≤ (@Sub.sub (Lp ℝ 2 (riemannianVolumeMeasure I U qU)) _
        (FU.scalarL2 k t) (L (Js.symm (FV.scalarL2 (Js (R k)) t)))) x :=
    (hn _).2.and hc |>.mono fun _ hx => hx.1.trans hx.2
  filter_upwards [hp, hs] with x hx he
  exact sub_nonneg.mp (hx.trans (le_of_eq he))

open private real_l2_pair nonnegative_of_positive_pairings from
  RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator in
/-- Actual native forward heat is monotone under enlargement of its original domain. -/
theorem exists_native_nested_forward_order
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT) :
    nativeNestedForwardOrderContract S hT hVU FU FV := by
  classical
  unfold nativeNestedForwardOrderContract
  intro q qU qV W _σW Js R L LU LV
  obtain ⟨PU, hPU, _hposU, _horderU, huniqU, _⟩ := exists_native_positive_forward_operator
    (solutionOnRestrictOpen S U) (isSolutionOn_restrictOpen S hS U) hT hKD FU
  obtain ⟨PV, hPV, _hposV, _horderV, huniqV, _⟩ := exists_native_positive_forward_operator
    (solutionOnRestrictOpen S V) (isSolutionOn_restrictOpen S hS V) hT hKD FV
  change LU →L[ℝ] LU at PU
  change LV →L[ℝ] LV at PV
  refine ⟨PU, PV, hPU, hPV, ?_, fun QU QV hQU hQV => ⟨huniqU QU hQU, huniqV QV hQV⟩⟩
  let g := fun r => S.family.metric (c - r)
  let gU := fun r => (g r).restrictOpen U
  let gV := fun r => (g r).restrictOpen V
  have hbU : ∀ r ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set U)
      qU (gU r) FU.metricConstant :=
    fun r hr => FU.metricBound (c - r) ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩
  have hbV : ∀ r ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V)
      qV (gV r) FV.metricConstant :=
    fun r hr => FV.metricBound (c - r) ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩
  let tT : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  have hR : R = L.toContinuousLinearMap.adjoint :=
    (exists_unique_scalar_open_L2_restriction qU W).choose_spec.1.2.2.1
  have hAdj (b : LV) (h : LU) : ⟪L (Js.symm b), h⟫_ℝ = ⟪b, Js (R h)⟫_ℝ := by
    rw [real_inner_comm h (L (Js.symm b)), real_inner_comm (Js (R h)) b,
      Js.inner_map_eq_flip, hR, ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hcross (a : LU) (b : LV) :
      (∫ x, a x * L (Js.symm b) x ∂riemannianVolumeMeasure I U (gU tT)) =
        ∫ x, Js (R a) x * b x ∂riemannianVolumeMeasure I V (gV tT) := by
    rw [← (scalarL2MetricFamilyMass_pair qU gU hbU tT a (L (Js.symm b))).2,
      ← (scalarL2MetricFamilyMass_pair qV gV hbV tT (Js (R a)) b).2]
    exact nested_cross_mass q g hVU hbU hbV tT a b
  intro f hf
  have hp : ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
      0 ≤ (@Sub.sub LU _ (PU f) (L (Js.symm (PV (Js (R f)))))) x := by
    apply nonnegative_of_positive_pairings
    intro h hh
    refine le_trans ?_ (le_of_eq (inner_sub_left (𝕜 := ℝ) (PU f)
      (L (Js.symm (PV (Js (R f))))) h).symm)
    apply sub_nonneg.mpr
    rw [hAdj, real_l2_pair, real_l2_pair]
    have heV := (hPV (Js (R f)) (Js (R h))).2.2
    have heU := (hPU f h).2.2
    change (∫ x, PV (Js (R f)) x * Js (R h) x ∂riemannianVolumeMeasure I V qV) =
      ∫ x, Js (R f) x * FV.scalarL2 (Js (R h)) tT x
        ∂riemannianVolumeMeasure I V (gV tT) at heV
    change (∫ x, PU f x * h x ∂riemannianVolumeMeasure I U qU) =
      ∫ x, f x * FU.scalarL2 h tT x ∂riemannianVolumeMeasure I U (gU tT) at heU
    rw [heV, heU]
    refine (le_of_eq (hcross f (FV.scalarL2 (Js (R h)) tT)).symm).trans ?_
    apply integral_mono_ae
      (scalarL2MetricFamilyMass_pair qU gU hbU tT f
        (L (Js.symm (FV.scalarL2 (Js (R h)) tT)))).1
      (hPU f h).2.1
    filter_upwards [(volume_ac qU (gU tT) (hbU tT tT.property)).ae_le hf,
      nested_backward_order S hS hT hKD hVU FU FV h hh tT] with x hfx hx
    exact mul_le_mul_of_nonneg_left hx hfx
  filter_upwards [hp, Lp.coeFn_sub (PU f) (L (Js.symm (PV (Js (R f)))))] with x hx he
  exact sub_nonneg.mp (hx.trans (le_of_eq he))

end DifferentialGeometry.PDE.RicciFlow
end
