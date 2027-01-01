/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NestedLocalMetricTransport
import RicciFlow.Analysis.Sobolev.NestedFamilyForms
import RicciFlow.Analysis.Sobolev.OpenCurvatureForms
import RicciFlow.Analysis.Sobolev.NestedVectorH1Transport
import RicciFlow.Analysis.Sobolev.NestedScalarH1Transport
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
import RicciFlow.Analysis.Sobolev.VectorPhysicalNorm

/-! # Native moving forms from independent local bounds -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

def nativeNestedLocalFamilyFormsContract
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (K : Set ℝ) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let gV := fun t => (g t).restrictOpen V
    let gW := fun t => ((g t).restrictOpen U).restrictOpen W
    let Jv := (exists_unique_native_nested_vector_transport q hVU).choose
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    ∀ {CV CW BV BW RV RW : ℝ}
      (hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hbW : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (hAV : ∀ t ∈ K, VectorConnectionBound qV (gV t) BV)
      (hAW : ∀ t ∈ K, VectorConnectionBound qW (gW t) BW)
      (hRV : ∀ t ∈ K, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ RV * (gV t).inner x v v)
      (hRW : ∀ t ∈ K, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ RW * (gW t).inner x v v),
    (∀ (t : K) (a b : TensorH1Compl qW 1 0),
      vectorMetricFamilyMass qV gV hbV hAV t (Kv a) (Kv b) =
        vectorMetricFamilyMass qW gW hbW hAW t a b ∧
      vectorMetricFamilyEnergy qV gV hbV hAV t (Kv a) (Kv b) =
        vectorMetricFamilyEnergy qW gW hbW hAW t a b ∧
      vectorMetricFamilyRicci qV gV hbV hAV hRV t (Kv a) (Kv b) =
        vectorMetricFamilyRicci qW gW hbW hAW hRW t a b ∧
      vectorMetricFamilyFlux qV gV hbV hAV hRV t (Kv a) (Kv b) =
        vectorMetricFamilyFlux qW gW hbW hAW hRW t a b) ∧
    (∀ (t : K) (a b : TensorH1Compl qW 0 0),
      scalarMetricFamilyMass qV gV hbV t (Ks a) (Ks b) =
        scalarMetricFamilyMass qW gW hbW t a b ∧
      scalarMetricFamilyEnergy qV gV hbV t (Ks a) (Ks b) =
        scalarMetricFamilyEnergy qW gW hbW t a b) ∧
    (∀ (t : K) (a b : TensorL2 1 0 qW),
      vectorL2FamilyMass qV gV hbV t (Jv a) (Jv b) =
        vectorL2FamilyMass qW gW hbW t a b) ∧
    (∀ (t : K) (a b : Lp ℝ 2 (riemannianVolumeMeasure I W qW)),
      scalarL2MetricFamilyMass qV gV hbV t (Js a) (Js b) =
        scalarL2MetricFamilyMass qW gW hbW t a b)

omit [SigmaCompactSpace M] in
private lemma ricci_open_pair (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (x : U) (v w : E) :
    ricciTensor (g.restrictOpen U) x v w = ricciTensor g x.val v w := by
  exact (DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen g U x v w).trans
    (congrArg₂ (fun a b => ricciTensor g x.val a b)
      (mfderiv_subtype_val_apply U x v) (mfderiv_subtype_val_apply U x w))

private lemma ricci_transport (g : SmoothRiemannianMetric I M)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let gV := g.restrictOpen V
    let gW := (g.restrictOpen U).restrictOpen W
    let J := (exists_unique_native_nested_vector_transport g hVU).choose
    ∀ {RV RW : ℝ}
      (hRV : ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor gV x v v| ≤ RV * gV.inner x v v)
      (hRW : ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor gW x v v| ≤ RW * gW.inner x v v)
      (a b : TensorL2 1 0 gW),
      vectorL2RicciForm gV hRV (J a) (J b) = vectorL2RicciForm gW hRW a b := by
  intro _σU _σV W _σW gV gW J RV RW hRV hRW a b
  let F := flatNestedDiffeo (I := I) hVU
  have hc (x : V) (v w : E) : ricciTensor gV x v w = ricciTensor gW (F x) v w :=
    (ricci_open_pair g V x v w).trans
      ((ricci_open_pair (g.restrictOpen U) W (F x) v w).trans
        (ricci_open_pair g U (F x).val v w)).symm
  have he := vectorL2RicciForm_unique gW hRW
    ((vectorL2RicciForm gV hRV).bilinearComp J.toContinuousLinearEquiv.toContinuousLinearMap
      J.toContinuousLinearEquiv.toContinuousLinearMap)
    (by
    intro X Y
    change vectorL2RicciForm gV hRV (J (compactTangentTensorEquiv gW X))
      (J (compactTangentTensorEquiv gW Y)) = _
    obtain ⟨XV, hXV, heX⟩ :=
      (exists_unique_native_nested_vector_transport g hVU).choose_spec.1.1 X
    obtain ⟨YV, hYV, heY⟩ :=
      (exists_unique_native_nested_vector_transport g hVU).choose_spec.1.1 Y
    rw [heX, heY, (vectorL2RicciForm_core gV hRV XV YV).2]
    calc
      (∫ x, ricciTensor gV x (XV.val x) (YV.val x) ∂riemannianVolumeMeasure I V gV) =
          ∫ x : V, ricciTensor gW (F x) (X.val (F x)) (Y.val (F x))
            ∂riemannianVolumeMeasure I V gV := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          (congrArg₂ (fun v w => ricciTensor gV x v w) (hXV x) (hYV x)).trans
            (hc x _ _)
      _ = ∫ x : W, ricciTensor gW x (X.val x) (Y.val x)
          ∂riemannianVolumeMeasure I W gW :=
        (exists_unique_native_nested_scalar_transport g hVU).2.1.integral_comp
          F.toHomeomorph.measurableEmbedding (fun x => ricciTensor gW x (X.val x) (Y.val x))
    )
  exact congrArg (fun A => A a b) he

omit [I.Boundaryless] in
private lemma volume_ac (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) :
    (riemannianVolumeMeasure I M h).AbsolutelyContinuous (riemannianVolumeMeasure I M q) :=
  Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q h
    (zero_lt_one.trans_le hb.1) (fun x v => (hb.2 x (mem_univ x) v).2))

private lemma vector_forms
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (K : Set ℝ) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let gV := fun t => (g t).restrictOpen V
    let gW := fun t => ((g t).restrictOpen U).restrictOpen W
    let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    ∀ {CV CW BV BW RV RW : ℝ}
      (hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hbW : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (hAV : ∀ t ∈ K, VectorConnectionBound qV (gV t) BV)
      (hAW : ∀ t ∈ K, VectorConnectionBound qW (gW t) BW)
      (hRV : ∀ t ∈ K, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ RV * (gV t).inner x v v)
      (hRW : ∀ t ∈ K, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ RW * (gW t).inner x v v),
    ∀ (t : K) (a b : TensorH1Compl qW 1 0),
      vectorMetricFamilyMass qV gV hbV hAV t (Kv a) (Kv b) =
        vectorMetricFamilyMass qW gW hbW hAW t a b ∧
      vectorMetricFamilyEnergy qV gV hbV hAV t (Kv a) (Kv b) =
        vectorMetricFamilyEnergy qW gW hbW hAW t a b ∧
      vectorMetricFamilyRicci qV gV hbV hAV hRV t (Kv a) (Kv b) =
        vectorMetricFamilyRicci qW gW hbW hAW hRW t a b ∧
      vectorMetricFamilyFlux qV gV hbV hAV hRV t (Kv a) (Kv b) =
        vectorMetricFamilyFlux qW gW hbW hAW hRW t a b := by
  intro _σU _σV W _σW qV qW gV gW Kv CV CW BV BW RV RW hbV hbW hAV hAW hRV hRW
  have hv (t : K) := native_nested_local_metric_transport q (g t) hVU
    (hbV t t.property) (hbW t t.property) (hAV t t.property) (hAW t t.property)
  intro t a b
  let HV := vectorH1MetricEquiv qV (gV t) (hbV t t.property) (hAV t t.property)
  let HW := vectorH1MetricEquiv qW (gW t) (hbW t t.property) (hAW t t.property)
  let Jg := (exists_unique_native_nested_vector_transport (g t) hVU).choose
  let Kg := (exists_unique_native_nested_vector_H1_transport (g t) hVU).choose
  have hs (u : TensorH1Compl qW 1 0) : HV (Kv u) = Kg (HW u) := (hv t).2.1 u
  have hj (u : TensorH1Compl (gW t) 1 0) :
      TensorH1ComplToTensorL2 (gV t) 1 0 (Kg u) =
        Jg (TensorH1ComplToTensorL2 (gW t) 1 0 u) :=
    (exists_unique_native_nested_vector_H1_transport (g t) hVU).choose_spec.1.1 u
  have hm : vectorMetricFamilyMass qV gV hbV hAV t (Kv a) (Kv b) =
      vectorMetricFamilyMass qW gW hbW hAW t a b := by
    change ⟪TensorH1ComplToTensorL2 (gV t) 1 0 (HV (Kv a)),
      TensorH1ComplToTensorL2 (gV t) 1 0 (HV (Kv b))⟫_ℝ =
      ⟪TensorH1ComplToTensorL2 (gW t) 1 0 (HW a),
        TensorH1ComplToTensorL2 (gW t) 1 0 (HW b)⟫_ℝ
    exact (congrArg₂ (fun x y => ⟪TensorH1ComplToTensorL2 (gV t) 1 0 x,
      TensorH1ComplToTensorL2 (gV t) 1 0 y⟫_ℝ) (hs a) (hs b)).trans
        ((congrArg₂ (fun x y => ⟪x, y⟫_ℝ) (hj (HW a)) (hj (HW b))).trans
          (Jg.inner_map_map _ _))
  have he : vectorMetricFamilyEnergy qV gV hbV hAV t (Kv a) (Kv b) =
      vectorMetricFamilyEnergy qW gW hbW hAW t a b := by
    change vectorH1Energy (gV t) (HV (Kv a)) (HV (Kv b)) =
      vectorH1Energy (gW t) (HW a) (HW b)
    change ⟪HV (Kv a), HV (Kv b)⟫_ℝ -
      ⟪TensorH1ComplToTensorL2 (gV t) 1 0 (HV (Kv a)),
        TensorH1ComplToTensorL2 (gV t) 1 0 (HV (Kv b))⟫_ℝ =
      ⟪HW a, HW b⟫_ℝ - ⟪TensorH1ComplToTensorL2 (gW t) 1 0 (HW a),
        TensorH1ComplToTensorL2 (gW t) 1 0 (HW b)⟫_ℝ
    exact congrArg₂ (· - ·)
      ((congrArg₂ (fun x y => ⟪x, y⟫_ℝ) (hs a) (hs b)).trans (Kg.inner_map_map _ _)) hm
  have hr : vectorMetricFamilyRicci qV gV hbV hAV hRV t (Kv a) (Kv b) =
      vectorMetricFamilyRicci qW gW hbW hAW hRW t a b := by
    change vectorL2RicciForm (gV t) (hRV t t.property)
      (TensorH1ComplToTensorL2 (gV t) 1 0 (HV (Kv a)))
      (TensorH1ComplToTensorL2 (gV t) 1 0 (HV (Kv b))) = _
    have hp (u : TensorH1Compl qW 1 0) :
        TensorH1ComplToTensorL2 (gV t) 1 0 (HV (Kv u)) =
          Jg (TensorH1ComplToTensorL2 (gW t) 1 0 (HW u)) :=
      (congrArg (TensorH1ComplToTensorL2 (gV t) 1 0) (hs u)).trans (hj (HW u))
    exact (congrArg₂ (fun x y => vectorL2RicciForm (gV t) (hRV t t.property) x y)
      (hp a) (hp b)).trans
        (ricci_transport (g t) hVU (hRV t t.property) (hRW t t.property) _ _)
  refine ⟨hm, he, hr, ?_⟩
  change vectorMetricFamilyRicci qV gV hbV hAV hRV t (Kv a) (Kv b) -
    vectorMetricFamilyEnergy qV gV hbV hAV t (Kv a) (Kv b) =
    vectorMetricFamilyRicci qW gW hbW hAW hRW t a b -
      vectorMetricFamilyEnergy qW gW hbW hAW t a b
  rw [hr, he]

private lemma scalar_forms
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (K : Set ℝ) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let gV := fun t => (g t).restrictOpen V
    let gW := fun t => ((g t).restrictOpen U).restrictOpen W
    let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    ∀ {CV CW BV BW : ℝ}
      (hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hbW : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (_hAV : ∀ t ∈ K, VectorConnectionBound qV (gV t) BV)
      (_hAW : ∀ t ∈ K, VectorConnectionBound qW (gW t) BW),
    ∀ (t : K) (a b : TensorH1Compl qW 0 0),
      scalarMetricFamilyMass qV gV hbV t (Ks a) (Ks b) =
        scalarMetricFamilyMass qW gW hbW t a b ∧
      scalarMetricFamilyEnergy qV gV hbV t (Ks a) (Ks b) =
        scalarMetricFamilyEnergy qW gW hbW t a b := by
  intro _σU _σV W _σW qV qW gV gW Ks CV CW BV BW hbV hbW hAV hAW
  have hv (t : K) := native_nested_local_metric_transport q (g t) hVU
    (hbV t t.property) (hbW t t.property) (hAV t t.property) (hAW t t.property)
  intro t a b
  let SV := scalarH1MetricEquiv qV (gV t) (hbV t t.property)
  let SW := scalarH1MetricEquiv qW (gW t) (hbW t t.property)
  let Lg := (exists_unique_native_nested_scalar_transport (g t) hVU).2.2.2.choose
  let Kg := (exists_unique_native_nested_scalar_H1_transport (g t) hVU).choose
  have hs (u : TensorH1Compl qW 0 0) : SV (Ks u) = Kg (SW u) := (hv t).2.2.1 u
  have hj (u : TensorH1Compl (gW t) 0 0) :
      scalarH1ToL2 (gV t) (Kg u) = Lg (scalarH1ToL2 (gW t) u) :=
    (exists_unique_native_nested_scalar_H1_transport (g t) hVU).choose_spec.1.1 u
  constructor
  · change ⟪scalarH1ToL2 (gV t) (SV (Ks a)), scalarH1ToL2 (gV t) (SV (Ks b))⟫_ℝ =
      ⟪scalarH1ToL2 (gW t) (SW a), scalarH1ToL2 (gW t) (SW b)⟫_ℝ
    exact (congrArg₂ (fun x y => ⟪scalarH1ToL2 (gV t) x, scalarH1ToL2 (gV t) y⟫_ℝ)
      (hs a) (hs b)).trans
        ((congrArg₂ (fun x y => ⟪x, y⟫_ℝ) (hj (SW a)) (hj (SW b))).trans
          (Lg.inner_map_map _ _))
  · change scalarMinimalEnergy (gV t) (SV (Ks a)) (SV (Ks b)) =
      scalarMinimalEnergy (gW t) (SW a) (SW b)
    exact (congrArg₂ (fun x y => scalarMinimalEnergy (gV t) x y) (hs a) (hs b)).trans
      ((exists_unique_native_nested_scalar_H1_transport (g t) hVU).choose_spec.1.2.2.2.2.1
        (SW a) (SW b))

private lemma vector_mass
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (K : Set ℝ) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let gV := fun t => (g t).restrictOpen V
    let gW := fun t => ((g t).restrictOpen U).restrictOpen W
    let Jv := (exists_unique_native_nested_vector_transport q hVU).choose
    ∀ {CV CW BV BW : ℝ}
      (hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hbW : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (_hAV : ∀ t ∈ K, VectorConnectionBound qV (gV t) BV)
      (_hAW : ∀ t ∈ K, VectorConnectionBound qW (gW t) BW),
    ∀ (t : K) (a b : TensorL2 1 0 qW),
      vectorL2FamilyMass qV gV hbV t (Jv a) (Jv b) =
        vectorL2FamilyMass qW gW hbW t a b := by
  intro _σU _σV W _σW qV qW gV gW Jv CV CW BV BW hbV hbW hAV hAW
  have hv (t : K) := native_nested_local_metric_transport q (g t) hVU
    (hbV t t.property) (hbW t t.property) (hAV t t.property) (hAW t t.property)
  intro t a b
  let Jg := (exists_unique_native_nested_vector_transport (g t) hVU).choose
  change ⟪vectorL2MetricEquiv qV (gV t) (hbV t t.property) (Jv a),
    vectorL2MetricEquiv qV (gV t) (hbV t t.property) (Jv b)⟫_ℝ = _
  exact (congrArg₂ (fun x y => ⟪x, y⟫_ℝ) ((hv t).1 a) ((hv t).1 b)).trans
    (Jg.inner_map_map _ _)

private lemma scalar_mass
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (K : Set ℝ) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let gV := fun t => (g t).restrictOpen V
    let gW := fun t => ((g t).restrictOpen U).restrictOpen W
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    ∀ {CV CW : ℝ}
      (hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hbW : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW),
    ∀ (t : K) (a b : Lp ℝ 2 (riemannianVolumeMeasure I W qW)),
      scalarL2MetricFamilyMass qV gV hbV t (Js a) (Js b) =
        scalarL2MetricFamilyMass qW gW hbW t a b := by
  intro _σU _σV W _σW qV qW gV gW Js CV CW hbV hbW t a b
  let F := flatNestedDiffeo (I := I) hVU
  have hj (u : Lp ℝ 2 (riemannianVolumeMeasure I W qW)) :
      Js u =ᵐ[riemannianVolumeMeasure I V (gV t)] fun x => u (F x) :=
    (volume_ac qV (gV t) (hbV t t.property)).ae_eq
      ((exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose_spec.1.1 u)
  rw [(scalarL2MetricFamilyMass_pair qV gV hbV t (Js a) (Js b)).2,
    (scalarL2MetricFamilyMass_pair qW gW hbW t a b).2]
  calc
    (∫ x : V, Js a x * Js b x ∂riemannianVolumeMeasure I V (gV t)) =
        ∫ x : V, a (F x) * b (F x) ∂riemannianVolumeMeasure I V (gV t) := by
      apply integral_congr_ae
      filter_upwards [hj a, hj b] with x hx hy
      rw [hx, hy]
    _ = ∫ x : W, a x * b x ∂riemannianVolumeMeasure I W (gW t) :=
      (exists_unique_native_nested_scalar_transport (g t) hVU).2.1.integral_comp
        F.toHomeomorph.measurableEmbedding (fun x => a x * b x)

/-- All native moving forms commute with nested transport using only local bounds. -/
theorem native_nested_local_family_forms
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (K : Set ℝ) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedLocalFamilyFormsContract q g K hVU := by
  unfold nativeNestedLocalFamilyFormsContract
  intro _σU _σV W _σW qV qW gV gW Jv Js Kv Ks CV CW BV BW RV RW hbV hbW hAV hAW hRV hRW
  refine ⟨vector_forms q g K hVU hbV hbW hAV hAW hRV hRW,
    scalar_forms q g K hVU hbV hbW hAV hAW,
    vector_mass q g K hVU hbV hbW hAV hAW,
    scalar_mass q g K hVU hbV hbW⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
