/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeIndependentSourceComparison
import RicciFlow.Geometry.Flow.RicciFlow.CommonAmbientEvolutions
import RicciFlow.Geometry.Metric.Family.CompactSlabConnections
import RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowVectorDomination

/-! # One native evolution family on all relatively compact open domains -/
noncomputable section
open DifferentialGeometry.Geometry.VectorField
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

/-- Bounded linear scalar and vector evolutions on one actual flow slab.
The constants are local to this carrier; the operators are selected before the source. -/
structure NativeSlabEvolution
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T) where
  metricConstant : ℝ
  connectionConstant : ℝ
  curvatureConstant : ℝ
  metricConstant_ge_one : 1 ≤ metricConstant
  connectionConstant_nonneg : 0 ≤ connectionConstant
  curvatureConstant_ge_one : 1 ≤ curvatureConstant
  metricBound : ∀ t ∈ Icc (c - T) c,
    MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
      (S.family.metric t) metricConstant
  connectionBound : ∀ t ∈ Icc (c - T) c,
    VectorConnectionBound (S.family.metric c) (S.family.metric t) connectionConstant
  ricciBound : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
    |ricciTensor (S.family.metric t) x v v| ≤
      curvatureConstant * (S.family.metric t).inner x v v
  scalarBound : ∀ t ∈ Icc (c - T) c, ∀ x : M,
    |metricScalarAt (S.family.metric t) x| ≤ curvatureConstant
  vectorL2 : TensorL2 1 0 (S.family.metric c) →L[ℝ]
    C(Icc (0 : ℝ) T, TensorL2 1 0 (S.family.metric c))
  vectorH1 : TensorL2 1 0 (S.family.metric c) →L[ℝ]
    timeL2 (TensorH1Compl (S.family.metric c) 1 0) T
  scalarL2 : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)) →L[ℝ]
    C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
  scalarH1 : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)) →L[ℝ]
    timeL2 (TensorH1Compl (S.family.metric c) 0 0) T
  vectorWeak : ∀ u,
    HasNativeVectorWeakEvolution (S.family.metric c) (fun t => S.family.metric (c - t)) hT
      (fun t ht => metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
      (fun t ht => connectionBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
      (fun t ht => ricciBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
      u (vectorH1 u) (vectorL2 u)
  scalarWeak : ∀ u,
    HasNativeScalarWeakEvolution (S.family.metric c) (fun t => S.family.metric (c - t)) hT
      (fun t ht => metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
      u (scalarH1 u) (scalarL2 u)

/-- The three sharp comparisons for fixed native local families and a local L2 source.
The smaller source is its actual canonical restriction; no global integrability is required. -/
def nativeSelectedLocalSourceComparison
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT) : Prop :=
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let q := S.family.metric c
  let qU := (solutionOnRestrictOpen S U).family.metric c
  let gU := fun t => (solutionOnRestrictOpen S U).family.metric (c - t)
  let Jv := (exists_unique_native_nested_vector_transport q hVU).choose
  let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
  let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
  let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
  let Lv := (exists_unique_native_vector_open_extension qU W).choose
  let Ls := scalarOpenL2Isometry qU W
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  let hbU := FU.metricBound
  let hAU := FU.connectionBound
  let rev := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
  let bU := fun t ht => hbU (c - t) (rev t ht)
  let aU := fun t ht => hAU (c - t) (rev t ht)
  let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv qU (gU t) (bU t t.property)
  let N := fun t : Icc (0 : ℝ) T =>
    (VectorPhysicalNorm.exists_unique_physical_vector_norm (gU t)).choose
  let PvU := FU.vectorL2
  let QvU := FU.vectorH1
  let PsU := FU.scalarL2
  let QsU := FU.scalarH1
  let PvV := FV.vectorL2
  let QvV := FV.vectorH1
  let PsV := FV.scalarL2
  let QsV := FV.scalarH1
  ∀ (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
  let MU := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
  let MV := (exists_unique_native_source_open_extension q V Z hZ hunit).choose_spec.1.2.choose
  let rW0 := (exists_unique_scalar_open_L2_restriction qU W).choose
  ∀ k : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
    (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ k x) →
    let kV := Js (rW0 k)
    let avU := QvU (MU k)
    let vvU := PvU (MU k)
    let asU := QsU k
    let vsU := PsU k
    let avV := QvV (MV kV)
    let vvV := PvV (MV kV)
    let asV := QsV kV
    let vsV := PsV kV
    (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
      N t (Ft t (vvU t - Lv (Jv.symm (vvV t)))) x ≤ (vsU t - Ls (Js.symm (vsV t))) x) ∧
    (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U (gU t),
      N t (Ft t (vvU t - Lv (Jv.symm (vvV t)))) x ≤ (vsU t - Ls (Js.symm (vsV t))) x) ∧
    (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U (gU (pt r)),
      N (pt r) (TensorH1ComplToTensorL2 (gU (pt r)) 1 0
        (vectorH1MetricEquiv qU (gU (pt r)) (bU (pt r) (pt r).property)
          (aU (pt r) (pt r).property)
          (avU r - vectorOpenH1Isometry qU W (Kv.symm (avV r))))) x ≤
      scalarH1ToL2 (gU (pt r))
        (scalarH1MetricEquiv qU (gU (pt r)) (bU (pt r) (pt r).property)
          (asU r - scalarOpenH1Isometry qU W (Ks.symm (asV r)))) x)

/-- A single source-independent operator choice on every relatively compact open,
with all nested sharp comparisons for local L2 sources.
No common bound over the opens is asserted. -/
def nativeCoherentProperFamilyContract
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T) : Prop :=
  let O := {U : TopologicalSpace.Opens M // IsCompact (closure (U : Set M))}
  ∃ F : ∀ U : O,
    let : SigmaCompactSpace U.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.val.isOpen)
    NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U.val) hT,
    ∀ (U V : O) (hVU : V.val ≤ U.val),
    let : SigmaCompactSpace U.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.val.isOpen)
    let : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
    nativeSelectedLocalSourceComparison S hT hVU (F U) (F V)

private lemma slab_evolution_of_bounds
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B R : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hC : 1 ≤ C) (hB : 0 ≤ B) (hR1 : 1 ≤ R)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ R * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ R) :
    Nonempty (NativeSlabEvolution (c := c) S hT) := by
  obtain ⟨Pv, Qv, Ps, Qs, N, h⟩ :=
    exists_common_ambient_evolutions S hS hT (zero_le_one.trans hR1) hKD hb hA hR hSc
  obtain ⟨Lv, Pv0, Qv0, Ps0, Qs0, _, _, hv, _, hs, _⟩ := h ⊥
  refine ⟨⟨C, B, R, hC, hB, hR1, hb, hA, hR, hSc, Pv, Qv, Ps, Qs, ?_, ?_⟩⟩
  · obtain ⟨A, _, hu⟩ := hv
    intro u
    obtain ⟨_, p, hm, hd, hi, ha, ht, _⟩ := hu u
    exact ⟨p, hm, hd, hi, ha, ht⟩
  · obtain ⟨A, _, hu⟩ := hs.1
    intro u
    obtain ⟨_, p, hm, hd, hi, ha, ht, _⟩ := hu u
    exact ⟨p, hm, hd, hi, ha, ht⟩

open private native_uniform_open_vector_bounds from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowVectorDomination in
private lemma proper_slab_evolution
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (U : TopologicalSpace.Opens M) (hU : IsCompact (closure (U : Set M))) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    Nonempty (NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT) := by
  intro _σU
  obtain ⟨C, hC, hbC⟩ := hS.smoothMetric.exists_uniform_open_metric_curvature_bounds
    isCompact_Icc hKD hU (S.family.metric c)
  obtain ⟨_, B, _, hB, hbB⟩ := native_uniform_open_vector_bounds hS.smoothMetric
    isCompact_Icc hKD hU (S.family.metric c)
  have hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set U) ((S.family.metric c).restrictOpen U)
        ((S.family.metric t).restrictOpen U) C :=
    fun t ht => ⟨hC, fun x _ v => (hbC U subset_closure t ht x).1 v⟩
  have hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound ((S.family.metric c).restrictOpen U)
        ((S.family.metric t).restrictOpen U) B :=
    fun t ht => (hbB U subset_closure t ht).2
  have hR : ∀ t ∈ Icc (c - T) c, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor ((S.family.metric t).restrictOpen U) x v v| ≤
        C * ((S.family.metric t).restrictOpen U).inner x v v :=
    fun t ht x v => (hbC U subset_closure t ht x).2.1 v
  have hSc : ∀ t ∈ Icc (c - T) c, ∀ x : U,
      |metricScalarAt ((S.family.metric t).restrictOpen U) x| ≤ C :=
    fun t ht x => (hbC U subset_closure t ht x).2.2
  exact slab_evolution_of_bounds (solutionOnRestrictOpen S U)
    (isSolutionOn_restrictOpen S hS U) hT hKD hC hB hC hb hA hR hSc

private lemma scalar_extension_nonnegative (q : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (v : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)))
    (hv : ∀ᵐ x ∂riemannianVolumeMeasure I U (q.restrictOpen U), 0 ≤ v x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarOpenL2Isometry q U v x := by
  have he := scalarOpenL2Isometry_coe_of_ae q U v (fun x => max (v x) 0)
    (hv.mono fun x hx => (max_eq_left hx).symm)
  filter_upwards [he] with x hx
  rw [hx]
  by_cases hmem : x ∈ U
  · rw [show x = (↑(⟨x, hmem⟩ : U) : M) from rfl,
      Subtype.val_injective.extend_apply]
    exact le_max_right _ _
  · have hz : (Subtype.val : U → M).extend (fun x => max (v x) 0) 0 x = 0 := by
      apply Function.extend_apply'
      rintro ⟨y, rfl⟩
      exact hmem y.property
    rw [hz]

set_option maxHeartbeats 600000 in
-- Converts the fixed native operators and canonical restrictions on the two actual carriers.
private lemma selected_local_comparison
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT) :
    nativeSelectedLocalSourceComparison S hT hVU FU FV := by
  unfold nativeSelectedLocalSourceComparison
  intro W _σW q qU gU Jv Js Kv Ks Lv Ls ν pt hbU hAU rev bU aU Ft N
    PvU QvU PsU QsU PvV QvV PsV QsV Z hZ hunit MU MV rW0 k hk
    kV avU vvU asU vsU avV vvV asV vsV
  let kg := scalarOpenL2Isometry q U k
  let rU0 := (exists_unique_scalar_open_L2_restriction q U).choose
  let rV0 := (exists_unique_scalar_open_L2_restriction q V).choose
  have hkg : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ kg x :=
    scalar_extension_nonnegative q U k hk
  have hu : rU0 kg = k :=
    (exists_unique_scalar_open_L2_restriction q U).choose_spec.1.2.2.2.1 k
  have hv : rV0 kg = kV := by
    rw [← (native_nested_source_order q hVU).1 kg, hu]
    rfl
  have h := native_independent_source_comparison S hS hT hKD hVU
    (zero_le_one.trans FU.curvatureConstant_ge_one)
    (zero_le_one.trans FV.curvatureConstant_ge_one)
    FU.metricBound FU.connectionBound FU.ricciBound FU.scalarBound
    FV.metricBound FV.connectionBound FV.ricciBound FV.scalarBound Z hZ hunit kg hkg
    (QvU (MU (rU0 kg))) (PvU (MU (rU0 kg))) (QsU (rU0 kg)) (PsU (rU0 kg))
    (QvV (MV (rV0 kg))) (PvV (MV (rV0 kg))) (QsV (rV0 kg)) (PsV (rV0 kg))
    (FU.vectorWeak _) (FU.scalarWeak _) (FV.vectorWeak _) (FV.scalarWeak _)
  simp only [hu, hv] at h
  exact h

/-- Choose the actual local evolution operators once, before every pair, source and test. -/
theorem exists_native_coherent_proper_evolution_family
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) :
    nativeCoherentProperFamilyContract (c := c) S hT := by
  classical
  unfold nativeCoherentProperFamilyContract
  intro O
  have he (U : O) := proper_slab_evolution S hS hT hKD U.val U.property
  let F := fun U : O => Classical.choice (he U)
  refine ⟨F, ?_⟩
  intro U V hVU _σU _σV
  exact selected_local_comparison S hS hT hKD hVU (F U) (F V)

end DifferentialGeometry.PDE.RicciFlow
end
