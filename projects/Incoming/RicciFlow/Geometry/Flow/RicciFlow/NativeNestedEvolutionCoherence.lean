/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NestedWeakTransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeEvolutionUniqueness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeOperatorH1

/-! # Native coherence of direct and nested weak evolutions -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

def nativeNestedEvolutionCoherenceContract
    (S : SolutionOn (I := I) (M := M) D) (_hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (_hKR : 0 ≤ KR) (_hKS : 0 ≤ KS)
    (_hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (_hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (_hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (_hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (_hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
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
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∃ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) C)
      (hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qV (gV t) B)
      (hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KR * (gV t).inner x v v)
      (_hScV : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : V, |metricScalarAt (gV t) x| ≤ KS)
       (hbW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) C)
      (hAW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qW (gW t) B)
      (hRW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ KR * (gW t).inner x v v)
      (_hScW : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : W, |metricScalarAt (gW t) x| ≤ KS),
    (∀ (uW : TensorL2 1 0 qW) (aW : timeL2 (TensorH1Compl qW 1 0) T)
      (vW : C(Icc (0 : ℝ) T, TensorL2 1 0 qW))
      (pW : timeH1 (TensorH1Compl qW 1 0 →L[ℝ] ℝ) T),
      pW.toFun =ᵐ[ν] (fun t => vectorMetricFamilyMass qW gW hbW hAW (pt t) (aW t)) →
      pW.deriv =ᵐ[ν] (fun t => vectorMetricFamilyFlux qW gW hbW hAW hRW (pt t) (aW t)) →
      pW.initial = (innerSL ℝ uW).comp (TensorH1ComplToTensorL2 qW 1 0) →
      (fun t => vW (pt t)) =ᵐ[ν] (fun t => (TensorH1ComplToTensorL2 qW 1 0) (aW t)) →
      (∀ t z, vectorL2FamilyMass qW gW hbW t (vW t) ((TensorH1ComplToTensorL2 qW 1 0) z) =
        pW.toFun t z) →
      ∀ (aV : timeL2 (TensorH1Compl qV 1 0) T)
      (vV : C(Icc (0 : ℝ) T, TensorL2 1 0 qV))
      (pV : timeH1 (TensorH1Compl qV 1 0 →L[ℝ] ℝ) T),
      pV.toFun =ᵐ[ν] (fun t => vectorMetricFamilyMass qV gV hbV hAV (pt t) (aV t)) →
      pV.deriv =ᵐ[ν] (fun t => vectorMetricFamilyFlux qV gV hbV hAV hRV (pt t) (aV t)) →
      pV.initial = (innerSL ℝ (Jv uW)).comp (TensorH1ComplToTensorL2 qV 1 0) →
      (fun t => vV (pt t)) =ᵐ[ν] (fun t => (TensorH1ComplToTensorL2 qV 1 0) (aV t)) →
      (∀ t z, vectorL2FamilyMass qV gV hbV t (vV t) ((TensorH1ComplToTensorL2 qV 1 0) z) =
        pV.toFun t z) →
      (∀ t, vV t = Jv (vW t)) ∧
      aV = Kv.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν aW) ∧
    (∀ (uW : Lp ℝ 2 (riemannianVolumeMeasure I W qW)) (aW : timeL2 (TensorH1Compl qW 0 0) T)
      (vW : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW)))
      (pW : timeH1 (TensorH1Compl qW 0 0 →L[ℝ] ℝ) T),
      pW.toFun =ᵐ[ν] (fun t => scalarMetricFamilyMass qW gW hbW (pt t) (aW t)) →
      pW.deriv =ᵐ[ν] (fun t => -scalarMetricFamilyEnergy qW gW hbW (pt t) (aW t)) →
      pW.initial = (innerSL ℝ uW).comp (scalarH1ToL2 qW) →
      (fun t => vW (pt t)) =ᵐ[ν] (fun t => (scalarH1ToL2 qW) (aW t)) →
      (∀ t z, scalarL2MetricFamilyMass qW gW hbW t (vW t) ((scalarH1ToL2 qW) z) =
        pW.toFun t z) →
      ∀ (aV : timeL2 (TensorH1Compl qV 0 0) T)
      (vV : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I V qV)))
      (pV : timeH1 (TensorH1Compl qV 0 0 →L[ℝ] ℝ) T),
      pV.toFun =ᵐ[ν] (fun t => scalarMetricFamilyMass qV gV hbV (pt t) (aV t)) →
      pV.deriv =ᵐ[ν] (fun t => -scalarMetricFamilyEnergy qV gV hbV (pt t) (aV t)) →
      pV.initial = (innerSL ℝ (Js uW)).comp (scalarH1ToL2 qV) →
      (fun t => vV (pt t)) =ᵐ[ν] (fun t => (scalarH1ToL2 qV) (aV t)) →
      (∀ t z, scalarL2MetricFamilyMass qV gV hbV t (vV t) ((scalarH1ToL2 qV) z) =
        pV.toFun t z) →
      (∀ t, vV t = Js (vW t)) ∧
      aV = Ks.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν aW)

private structure WeakTransportData
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (T C B KR KS : ℝ) (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    [SigmaCompactSpace (nestedOpen (U := U) (V := V))] : Prop where
  hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) (q.restrictOpen V) ((fun t
    => (g t).restrictOpen V) t) C
  hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound (q.restrictOpen V) ((fun t => (g
    t).restrictOpen V) t) B
  hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x), |ricciTensor ((fun t => (g
    t).restrictOpen V) t) x v v| ≤ KR * ((fun t => (g t).restrictOpen V) t).inner x v v
  hScV : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : V, |metricScalarAt ((fun t => (g t).restrictOpen V) t) x| ≤ KS
  hbW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set (nestedOpen (U := U) (V := V)))
    ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) ((fun t => ((g
    t).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) t) C
  hAW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound ((q.restrictOpen U).restrictOpen (nestedOpen (U
    := U) (V := V))) ((fun t => ((g t).restrictOpen U).restrictOpen (nestedOpen (U := U) (V :=
    V))) t) B
  hRW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : (nestedOpen (U := U) (V := V))) (v : TangentSpace I x),
    |ricciTensor ((fun t => ((g t).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) t)
    x v v| ≤ KR * ((fun t => ((g t).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V)))
    t).inner x v v
  hScW : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : (nestedOpen (U := U) (V := V)), |metricScalarAt ((fun t => ((g
    t).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) t) x| ≤ KS
  vector :
    let W := nestedOpen (U := U) (V := V)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let gV := fun t => (g t).restrictOpen V
    let gW := fun t => ((g t).restrictOpen U).restrictOpen W
    let Jv := (exists_unique_native_nested_vector_transport q hVU).choose
    let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ (u : TensorL2 1 0 qW) (a : timeL2 (TensorH1Compl qW 1 0) T)
      (v : C(Icc (0 : ℝ) T, TensorL2 1 0 qW))
      (p : timeH1 (TensorH1Compl qW 1 0 →L[ℝ] ℝ) T),
      p.toFun =ᵐ[ν] (fun t => vectorMetricFamilyMass qW gW hbW hAW (pt t) (a t)) →
      p.deriv =ᵐ[ν] (fun t => vectorMetricFamilyFlux qW gW hbW hAW hRW (pt t) (a t)) →
      p.initial = (innerSL ℝ u).comp (TensorH1ComplToTensorL2 qW 1 0) →
      (fun t => v (pt t)) =ᵐ[ν] (fun t => (TensorH1ComplToTensorL2 qW 1 0) (a t)) →
      (∀ t z, vectorL2FamilyMass qW gW hbW t (v t) ((TensorH1ComplToTensorL2 qW 1 0) z) =
        p.toFun t z) →
      let aV := Kv.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν a
      let vV : C(Icc (0 : ℝ) T, TensorL2 1 0 qV) :=
        ⟨fun t => Jv (v t), Jv.continuous.comp v.continuous⟩
      let B : (TensorH1Compl qW 1 0 →L[ℝ] ℝ) →L[ℝ]
          (TensorH1Compl qV 1 0 →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ
          Kv.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let pV := timeOpH1 (fun _ : ℝ => B) (contDiffOn_const (c := B)) p
      (∀ t ∈ Icc (0 : ℝ) T, pV.toFun t =
        (p.toFun t).comp Kv.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∧
      (pV.deriv =ᵐ[ν] fun t =>
        (p.deriv t).comp Kv.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∧
      pV.initial = p.initial.comp Kv.symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
      (pV.toFun =ᵐ[ν] fun t => vectorMetricFamilyMass qV gV hbV hAV (pt t) (aV t)) ∧
      (pV.deriv =ᵐ[ν] fun t => vectorMetricFamilyFlux qV gV hbV hAV hRV (pt t) (aV t)) ∧
      pV.initial = (innerSL ℝ (Jv u)).comp (TensorH1ComplToTensorL2 qV 1 0) ∧
      ((fun t => vV (pt t)) =ᵐ[ν] fun t => (TensorH1ComplToTensorL2 qV 1 0) (aV t)) ∧
      (∀ t z, vectorL2FamilyMass qV gV hbV t (vV t) ((TensorH1ComplToTensorL2 qV 1 0) z) =
        pV.toFun t z)
  scalar :
    let W := nestedOpen (U := U) (V := V)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let gV := fun t => (g t).restrictOpen V
    let gW := fun t => ((g t).restrictOpen U).restrictOpen W
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I W qW)) (a : timeL2 (TensorH1Compl qW 0 0) T)
      (v : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW)))
      (p : timeH1 (TensorH1Compl qW 0 0 →L[ℝ] ℝ) T),
      p.toFun =ᵐ[ν] (fun t => scalarMetricFamilyMass qW gW hbW (pt t) (a t)) →
      p.deriv =ᵐ[ν] (fun t => -scalarMetricFamilyEnergy qW gW hbW (pt t) (a t)) →
      p.initial = (innerSL ℝ u).comp (scalarH1ToL2 qW) →
      (fun t => v (pt t)) =ᵐ[ν] (fun t => (scalarH1ToL2 qW) (a t)) →
      (∀ t z, scalarL2MetricFamilyMass qW gW hbW t (v t) ((scalarH1ToL2 qW) z) =
        p.toFun t z) →
      let aV := Ks.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν a
      let vV : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I V qV)) :=
        ⟨fun t => Js (v t), Js.continuous.comp v.continuous⟩
      let B : (TensorH1Compl qW 0 0 →L[ℝ] ℝ) →L[ℝ]
          (TensorH1Compl qV 0 0 →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ
          Ks.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let pV := timeOpH1 (fun _ : ℝ => B) (contDiffOn_const (c := B)) p
      (∀ t ∈ Icc (0 : ℝ) T, pV.toFun t =
        (p.toFun t).comp Ks.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∧
      (pV.deriv =ᵐ[ν] fun t =>
        (p.deriv t).comp Ks.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∧
      pV.initial = p.initial.comp Ks.symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
      (pV.toFun =ᵐ[ν] fun t => scalarMetricFamilyMass qV gV hbV (pt t) (aV t)) ∧
      (pV.deriv =ᵐ[ν] fun t => -scalarMetricFamilyEnergy qV gV hbV (pt t) (aV t)) ∧
      pV.initial = (innerSL ℝ (Js u)).comp (scalarH1ToL2 qV) ∧
      ((fun t => vV (pt t)) =ᵐ[ν] fun t => (scalarH1ToL2 qV) (aV t)) ∧
      (∀ t z, scalarL2MetricFamilyMass qV gV hbV t (vV t) ((scalarH1ToL2 qV) z) =
        pV.toFun t z)

private lemma native_weak_data
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T C B KR KS : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    WeakTransportData q g T C B KR KS hT hVU := by
  intro _σU _σV W _σW
  obtain ⟨hbV, hAV, hRV, hScV, hbW, hAW, hRW, hScW, hv, hs⟩ :=
    exists_native_nested_weak_transport q g hT hb hA hR hSc hVU
  exact ⟨hbV, hAV, hRV, hScV, hbW, hAW, hRW, hScW, hv, hs⟩

private def nativeVectorCoherenceStatement
    (S : SolutionOn (I := I) (M := M) D) (_hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (_hKR : 0 ≤ KR) (_hKS : 0 ≤ KS)
    (_hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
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
    let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ d : WeakTransportData q g T C B KR KS hT hVU,
    ∀ (uW : TensorL2 1 0 qW) (aW : timeL2 (TensorH1Compl qW 1 0) T)
      (vW : C(Icc (0 : ℝ) T, TensorL2 1 0 qW))
      (pW : timeH1 (TensorH1Compl qW 1 0 →L[ℝ] ℝ) T),
      pW.toFun =ᵐ[ν] (fun t => vectorMetricFamilyMass qW gW d.hbW d.hAW (pt t) (aW t)) →
      pW.deriv =ᵐ[ν] (fun t => vectorMetricFamilyFlux qW gW d.hbW d.hAW d.hRW (pt t) (aW t)) →
      pW.initial = (innerSL ℝ uW).comp (TensorH1ComplToTensorL2 qW 1 0) →
      (fun t => vW (pt t)) =ᵐ[ν] (fun t => (TensorH1ComplToTensorL2 qW 1 0) (aW t)) →
      (∀ t z, vectorL2FamilyMass qW gW d.hbW t (vW t) ((TensorH1ComplToTensorL2 qW 1 0) z) =
        pW.toFun t z) →
      ∀ (aV : timeL2 (TensorH1Compl qV 1 0) T)
      (vV : C(Icc (0 : ℝ) T, TensorL2 1 0 qV))
      (pV : timeH1 (TensorH1Compl qV 1 0 →L[ℝ] ℝ) T),
      pV.toFun =ᵐ[ν] (fun t => vectorMetricFamilyMass qV gV d.hbV d.hAV (pt t) (aV t)) →
      pV.deriv =ᵐ[ν] (fun t => vectorMetricFamilyFlux qV gV d.hbV d.hAV d.hRV (pt t) (aV t)) →
      pV.initial = (innerSL ℝ (Jv uW)).comp (TensorH1ComplToTensorL2 qV 1 0) →
      (fun t => vV (pt t)) =ᵐ[ν] (fun t => (TensorH1ComplToTensorL2 qV 1 0) (aV t)) →
      (∀ t z, vectorL2FamilyMass qV gV d.hbV t (vV t) ((TensorH1ComplToTensorL2 qV 1 0) z) =
        pV.toFun t z) →
      (∀ t, vV t = Jv (vW t)) ∧
      aV = Kv.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν aW

private lemma native_vector_coherence
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeVectorCoherenceStatement S hS (C := C) (B := B) (KR := KR) (KS := KS)
      hT hKR hKS hreg hVU := by
  unfold nativeVectorCoherenceStatement
  intro q g _σU _σV W _σW qV qW gV gW Jv Kv ν pt d
    uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV
  let aT := Kv.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν aW
  let Dm : (TensorH1Compl qW 1 0 →L[ℝ] ℝ) →L[ℝ]
      (TensorH1Compl qV 1 0 →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ
      Kv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let pT := timeOpH1 (fun _ : ℝ => Dm) (contDiffOn_const (c := Dm)) pW
  obtain ⟨_hval, _hder, _hinit, hmT, hfT, hiT, haT, hpT⟩ :=
    d.vector uW aW vW pW hmW hfW hiW haW hpW
  have he := native_vector_mass_trace_unique (solutionOnRestrictOpen S V)
    (isSolutionOn_restrictOpen S hS V) hT hKR hKS hreg d.hbV d.hAV d.hRV d.hScV
    aV aT pV pT hmV hmT hfV hfT (hiV.trans hiT.symm)
    vV (fun t => Jv (vW t)) vV.continuous (Jv.continuous.comp vW.continuous) hpV hpT
  refine ⟨fun t => congrFun he t, ?_⟩
  apply Lp.ext
  filter_upwards [haV, haT] with t hVt hTt
  apply vectorH1ToTensorL2_injective qV
  exact hVt.symm.trans ((congrFun he (pt t)).trans hTt)

private def nativeScalarCoherenceStatement
    (S : SolutionOn (I := I) (M := M) D) (_hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (_hKR : 0 ≤ KR) (_hKS : 0 ≤ KS)
    (_hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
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
    let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ d : WeakTransportData q g T C B KR KS hT hVU,
    ∀ (uW : Lp ℝ 2 (riemannianVolumeMeasure I W qW)) (aW : timeL2 (TensorH1Compl qW 0 0) T)
      (vW : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW)))
      (pW : timeH1 (TensorH1Compl qW 0 0 →L[ℝ] ℝ) T),
      pW.toFun =ᵐ[ν] (fun t => scalarMetricFamilyMass qW gW d.hbW (pt t) (aW t)) →
      pW.deriv =ᵐ[ν] (fun t => -scalarMetricFamilyEnergy qW gW d.hbW (pt t) (aW t)) →
      pW.initial = (innerSL ℝ uW).comp (scalarH1ToL2 qW) →
      (fun t => vW (pt t)) =ᵐ[ν] (fun t => (scalarH1ToL2 qW) (aW t)) →
      (∀ t z, scalarL2MetricFamilyMass qW gW d.hbW t (vW t) ((scalarH1ToL2 qW) z) =
        pW.toFun t z) →
      ∀ (aV : timeL2 (TensorH1Compl qV 0 0) T)
      (vV : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I V qV)))
      (pV : timeH1 (TensorH1Compl qV 0 0 →L[ℝ] ℝ) T),
      pV.toFun =ᵐ[ν] (fun t => scalarMetricFamilyMass qV gV d.hbV (pt t) (aV t)) →
      pV.deriv =ᵐ[ν] (fun t => -scalarMetricFamilyEnergy qV gV d.hbV (pt t) (aV t)) →
      pV.initial = (innerSL ℝ (Js uW)).comp (scalarH1ToL2 qV) →
      (fun t => vV (pt t)) =ᵐ[ν] (fun t => (scalarH1ToL2 qV) (aV t)) →
      (∀ t z, scalarL2MetricFamilyMass qV gV d.hbV t (vV t) ((scalarH1ToL2 qV) z) =
        pV.toFun t z) →
      (∀ t, vV t = Js (vW t)) ∧
      aV = Ks.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν aW

private lemma native_scalar_coherence
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeScalarCoherenceStatement S hS (C := C) (B := B) (KR := KR) (KS := KS)
      hT hKR hKS hreg hVU := by
  unfold nativeScalarCoherenceStatement
  intro q g _σU _σV W _σW qV qW gV gW Js Ks ν pt d
    uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV
  let aT := Ks.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν aW
  let Dm : (TensorH1Compl qW 0 0 →L[ℝ] ℝ) →L[ℝ]
      (TensorH1Compl qV 0 0 →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ
      Ks.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let pT := timeOpH1 (fun _ : ℝ => Dm) (contDiffOn_const (c := Dm)) pW
  obtain ⟨_hval, _hder, _hinit, hmT, hfT, hiT, haT, hpT⟩ :=
    d.scalar uW aW vW pW hmW hfW hiW haW hpW
  have he := native_reversed_scalar_mass_trace_unique (solutionOnRestrictOpen S V)
    (isSolutionOn_restrictOpen S hS V) hT hKS hreg d.hbV d.hScV
    aV aT pV pT hmV hmT hfV hfT (hiV.trans hiT.symm)
    vV (fun t => Js (vW t)) vV.continuous (Js.continuous.comp vW.continuous) hpV hpT
  refine ⟨fun t => congrFun he t, ?_⟩
  apply Lp.ext
  filter_upwards [haV, haT] with t hVt hTt
  apply scalarH1ToL2_injective qV
  exact hVt.symm.trans ((congrFun he (pt t)).trans hTt)

private lemma coherence_from_data
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    WeakTransportData (S.family.metric c) (fun t => S.family.metric (c - t))
      T C B KR KS hT hVU →
    nativeNestedEvolutionCoherenceContract S hS hT hKR hKS hreg hb hA hR hSc hVU := by
  intro _σU _σV W _σW d
  dsimp only [nativeNestedEvolutionCoherenceContract]
  refine ⟨d.hbV, d.hAV, d.hRV, d.hScV, d.hbW, d.hAW, d.hRW, d.hScW, ?_, ?_⟩
  · intro uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV
    exact native_vector_coherence S hS (C := C) (B := B) hT hKR hKS hreg hVU d
      uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV
  · intro uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV
    exact native_scalar_coherence S hS (C := C) (B := B) hT hKR hKS hreg hVU d
      uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV

/-- Native direct and nested scalar/vector evolutions agree for the same
actual initial data and reversed proper clock. -/
theorem exists_native_nested_evolution_coherence
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedEvolutionCoherenceContract S hS hT hKR hKS hreg hb hA hR hSc hVU := by
  exact coherence_from_data S hS hT hKR hKS hreg hb hA hR hSc hVU
    (native_weak_data (S.family.metric c) (fun t => S.family.metric (c - t))
      hT hb hA hR hSc hVU)

end DifferentialGeometry.PDE.RicciFlow
