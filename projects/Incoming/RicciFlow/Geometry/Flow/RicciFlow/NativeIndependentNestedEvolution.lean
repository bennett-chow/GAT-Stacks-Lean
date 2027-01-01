/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NestedLocalFamilyForms
import RicciFlow.Geometry.Flow.RicciFlow.NativeEvolutionUniqueness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeOperatorH1

/-! # Native weak transport and coherence using independent local bounds -/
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

def nativeIndependentNestedWeakContract
    (S : SolutionOn (I := I) (M := M) D) (_hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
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
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ {CV BV KRV CW BW KRW KS : ℝ} (_hRV0 : 0 ≤ KRV) (_hKS0 : 0 ≤ KS),
      ∀ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qV (gV t) BV)
      (hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KRV * (gV t).inner x v v)
      (_hScV : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : V, |metricScalarAt (gV t) x| ≤ KS)
      (hbW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (hAW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qW (gW t) BW)
      (hRW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ KRW * (gW t).inner x v v),
    ((∀ (u : TensorL2 1 0 qW) (a : timeL2 (TensorH1Compl qW 1 0) T)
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
        pV.toFun t z)) ∧
    (∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I W qW)) (a : timeL2 (TensorH1Compl qW 0 0) T)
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
        pV.toFun t z)))

def nativeIndependentNestedCoherenceContract
    (S : SolutionOn (I := I) (M := M) D) (_hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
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
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ {CV BV KRV CW BW KRW KS : ℝ} (_hRV0 : 0 ≤ KRV) (_hKS0 : 0 ≤ KS),
      ∀ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qV (gV t) BV)
      (hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KRV * (gV t).inner x v v)
      (_hScV : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : V, |metricScalarAt (gV t) x| ≤ KS)
      (hbW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (hAW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qW (gW t) BW)
      (hRW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ KRW * (gW t).inner x v v),
    ((∀ (uW : TensorL2 1 0 qW) (aW : timeL2 (TensorH1Compl qW 1 0) T)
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
      aV = Ks.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν aW))

/-- Full native weak transport and evolution coherence with independent local bounds. -/
def nativeIndependentNestedEvolutionContract
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
  nativeIndependentNestedWeakContract S hS hT hreg hVU ∧
    nativeIndependentNestedCoherenceContract S hS hT hreg hVU

private lemma vector_l2_diagram
    (q : SmoothRiemannianMetric I M)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let J := (exists_unique_native_nested_vector_transport q hVU).choose
    let K := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    ∀ a, (TensorH1ComplToTensorL2 qV 1 0) (K a) = J ((TensorH1ComplToTensorL2 qW 1 0) a) := by
  exact (exists_unique_native_nested_vector_H1_transport q hVU).choose_spec.1.1

private lemma scalar_l2_diagram
    (q : SmoothRiemannianMetric I M)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let J := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let K := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    ∀ a, (scalarH1ToL2 qV) (K a) = J ((scalarH1ToL2 qW) a) := by
  exact (exists_unique_native_nested_scalar_H1_transport q hVU).choose_spec.1.1

private structure NestedFormsData
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (K : Set ℝ) (CV BV RV CW BW RW : ℝ)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    [SigmaCompactSpace (nestedOpen (U := U) (V := V))] : Prop where
  hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V) (q.restrictOpen V) ((fun t => (g
    t).restrictOpen V) t) CV
  hAV : ∀ t ∈ K, VectorConnectionBound (q.restrictOpen V) ((fun t => (g t).restrictOpen V) t) BV
  hRV : ∀ t ∈ K, ∀ (x : V) (v : TangentSpace I x), |ricciTensor ((fun t => (g t).restrictOpen V)
    t) x v v| ≤ RV * ((fun t => (g t).restrictOpen V) t).inner x v v
  hbW : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set (nestedOpen (U := U) (V := V)))
    ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) ((fun t => ((g
    t).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) t) CW
  hAW : ∀ t ∈ K, VectorConnectionBound ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V :=
    V))) ((fun t => ((g t).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) t) BW
  hRW : ∀ t ∈ K, ∀ (x : (nestedOpen (U := U) (V := V))) (v : TangentSpace I x), |ricciTensor ((fun
    t => ((g t).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) t) x v v| ≤ RW *
    ((fun t => ((g t).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) t).inner x v v
  vector : ∀ (t : K) (a b : TensorH1Compl ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V
    := V))) 1 0), vectorMetricFamilyMass (q.restrictOpen V) (fun t => (g t).restrictOpen V) hbV
    hAV t ((exists_unique_native_nested_vector_H1_transport q hVU).choose a)
    ((exists_unique_native_nested_vector_H1_transport q hVU).choose b) = vectorMetricFamilyMass
    ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) (fun t => ((g t).restrictOpen
    U).restrictOpen (nestedOpen (U := U) (V := V))) hbW hAW t a b ∧ vectorMetricFamilyEnergy
    (q.restrictOpen V) (fun t => (g t).restrictOpen V) hbV hAV t
    ((exists_unique_native_nested_vector_H1_transport q hVU).choose a)
    ((exists_unique_native_nested_vector_H1_transport q hVU).choose b) = vectorMetricFamilyEnergy
    ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) (fun t => ((g t).restrictOpen
    U).restrictOpen (nestedOpen (U := U) (V := V))) hbW hAW t a b ∧ vectorMetricFamilyRicci
    (q.restrictOpen V) (fun t => (g t).restrictOpen V) hbV hAV hRV t
    ((exists_unique_native_nested_vector_H1_transport q hVU).choose a)
    ((exists_unique_native_nested_vector_H1_transport q hVU).choose b) = vectorMetricFamilyRicci
    ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) (fun t => ((g t).restrictOpen
    U).restrictOpen (nestedOpen (U := U) (V := V))) hbW hAW hRW t a b ∧ vectorMetricFamilyFlux
    (q.restrictOpen V) (fun t => (g t).restrictOpen V) hbV hAV hRV t
    ((exists_unique_native_nested_vector_H1_transport q hVU).choose a)
    ((exists_unique_native_nested_vector_H1_transport q hVU).choose b) = vectorMetricFamilyFlux
    ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) (fun t => ((g t).restrictOpen
    U).restrictOpen (nestedOpen (U := U) (V := V))) hbW hAW hRW t a b
  scalar : ∀ (t : K) (a b : TensorH1Compl ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V
    := V))) 0 0), scalarMetricFamilyMass (q.restrictOpen V) (fun t => (g t).restrictOpen V) hbV t
    ((exists_unique_native_nested_scalar_H1_transport q hVU).choose a)
    ((exists_unique_native_nested_scalar_H1_transport q hVU).choose b) = scalarMetricFamilyMass
    ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) (fun t => ((g t).restrictOpen
    U).restrictOpen (nestedOpen (U := U) (V := V))) hbW t a b ∧ scalarMetricFamilyEnergy
    (q.restrictOpen V) (fun t => (g t).restrictOpen V) hbV t
    ((exists_unique_native_nested_scalar_H1_transport q hVU).choose a)
    ((exists_unique_native_nested_scalar_H1_transport q hVU).choose b) = scalarMetricFamilyEnergy
    ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) (fun t => ((g t).restrictOpen
    U).restrictOpen (nestedOpen (U := U) (V := V))) hbW t a b
  vectorL2 : ∀ (t : K) (a b : TensorL2 1 0 ((q.restrictOpen U).restrictOpen (nestedOpen (U := U)
    (V := V)))), vectorL2FamilyMass (q.restrictOpen V) (fun t => (g t).restrictOpen V) hbV t
    ((exists_unique_native_nested_vector_transport q hVU).choose a)
    ((exists_unique_native_nested_vector_transport q hVU).choose b) = vectorL2FamilyMass
    ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) (fun t => ((g t).restrictOpen
    U).restrictOpen (nestedOpen (U := U) (V := V))) hbW t a b
  scalarL2 : ∀ (t : K) (a b : Lp ℝ 2 (riemannianVolumeMeasure I (nestedOpen (U := U) (V := V))
    ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))))), scalarL2MetricFamilyMass
    (q.restrictOpen V) (fun t => (g t).restrictOpen V) hbV t
    ((exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose a)
    ((exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose b) =
    scalarL2MetricFamilyMass ((q.restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) (fun
    t => ((g t).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) hbW t a b

private lemma native_forms_data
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
    let _Jv := (exists_unique_native_nested_vector_transport q hVU).choose
    let _Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let _Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let _Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    ∀ {CV CW BV BW RV RW : ℝ}
      (_hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (_hbW : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (_hAV : ∀ t ∈ K, VectorConnectionBound qV (gV t) BV)
      (_hAW : ∀ t ∈ K, VectorConnectionBound qW (gW t) BW)
      (_hRV : ∀ t ∈ K, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ RV * (gV t).inner x v v)
      (_hRW : ∀ t ∈ K, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ RW * (gW t).inner x v v),
    NestedFormsData q g K CV BV RV CW BW RW hVU := by
  intro _σU _σV W _σW qV qW gV gW Jv Js Kv Ks CV CW BV BW RV RW hbV hbW hAV hAW hRV hRW
  obtain ⟨hv, hs, hlv, hls⟩ :=
    native_nested_local_family_forms q g K hVU hbV hbW hAV hAW hRV hRW
  exact ⟨hbV, hAV, hRV, hbW, hAW, hRW, hv, hs, hlv, hls⟩

private def nativeVectorWeakStatement
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T CV BV RV CW BW RW : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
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
    ∀ d : NestedFormsData q g (Icc (0 : ℝ) T) CV BV RV CW BW RW hVU,
    ∀ (u : TensorL2 1 0 qW) (a : timeL2 (TensorH1Compl qW 1 0) T)
      (v : C(Icc (0 : ℝ) T, TensorL2 1 0 qW))
      (p : timeH1 (TensorH1Compl qW 1 0 →L[ℝ] ℝ) T),
      p.toFun =ᵐ[ν] (fun t => vectorMetricFamilyMass qW gW d.hbW d.hAW (pt t) (a t)) →
      p.deriv =ᵐ[ν] (fun t => vectorMetricFamilyFlux qW gW d.hbW d.hAW d.hRW (pt t) (a t)) →
      p.initial = (innerSL ℝ u).comp (TensorH1ComplToTensorL2 qW 1 0) →
      (fun t => v (pt t)) =ᵐ[ν] (fun t => (TensorH1ComplToTensorL2 qW 1 0) (a t)) →
      (∀ t z, vectorL2FamilyMass qW gW d.hbW t (v t) ((TensorH1ComplToTensorL2 qW 1 0) z) =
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
      (pV.toFun =ᵐ[ν] fun t => vectorMetricFamilyMass qV gV d.hbV d.hAV (pt t) (aV t)) ∧
      (pV.deriv =ᵐ[ν] fun t => vectorMetricFamilyFlux qV gV d.hbV d.hAV d.hRV (pt t) (aV t)) ∧
      pV.initial = (innerSL ℝ (Jv u)).comp (TensorH1ComplToTensorL2 qV 1 0) ∧
      ((fun t => vV (pt t)) =ᵐ[ν] fun t => (TensorH1ComplToTensorL2 qV 1 0) (aV t)) ∧
      (∀ t z, vectorL2FamilyMass qV gV d.hbV t (vV t) ((TensorH1ComplToTensorL2 qV 1 0) z) =
        pV.toFun t z)

private lemma native_vector_weak_transport
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T CV BV RV CW BW RW : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeVectorWeakStatement q g (CV := CV) (BV := BV) (RV := RV)
      (CW := CW) (BW := BW) (RW := RW) hT hVU := by
  unfold nativeVectorWeakStatement
  intro _σU _σV W _σW qV qW gV gW Jv Kv ν pt d
  have hj : ∀ a, (TensorH1ComplToTensorL2 qV 1 0) (Kv a) =
      Jv ((TensorH1ComplToTensorL2 qW 1 0) a) :=
    vector_l2_diagram q hVU
  have hm (t : Icc (0 : ℝ) T) (a b : TensorH1Compl qW 1 0) :
      vectorMetricFamilyMass qV gV d.hbV d.hAV t (Kv a) (Kv b) =
        vectorMetricFamilyMass qW gW d.hbW d.hAW t a b := (d.vector t a b).1
  have hf (t : Icc (0 : ℝ) T) (a b : TensorH1Compl qW 1 0) :
      vectorMetricFamilyFlux qV gV d.hbV d.hAV d.hRV t (Kv a) (Kv b) =
        vectorMetricFamilyFlux qW gW d.hbW d.hAW d.hRW t a b := (d.vector t a b).2.2.2
  intro u a v p hpm hpf hpi hva hpt aV vV Dm pV
  have hpV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      pV.toFun t = (p.toFun t).comp Kv.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    timeOpH1_toFun (fun _ : ℝ => Dm) (contDiffOn_const (c := Dm)) p ht
  have hdV : pV.deriv =ᵐ[ν] fun t =>
      (p.deriv t).comp Kv.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    change (timeOpH1 (fun _ : ℝ => Dm) (contDiffOn_const (c := Dm)) p).deriv =ᵐ[timeMeasure T]
      (fun t => Dm (p.deriv t))
    simpa only [deriv_const, zero_apply, zero_add] using
      timeOpH1_deriv_ae (fun _ : ℝ => Dm) (contDiffOn_const (c := Dm)) p
  have haV : aV =ᵐ[ν] fun t => Kv (a t) :=
    Kv.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL a
  have hji (z : TensorH1Compl qV 1 0) :
      (TensorH1ComplToTensorL2 qV 1 0) z = Jv ((TensorH1ComplToTensorL2 qW 1 0) (Kv.symm z)) := by
    simpa only [Kv.apply_symm_apply] using hj (Kv.symm z)
  refine ⟨hpV, hdV, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hpm, haV, ae_restrict_mem measurableSet_Icc] with t hmt hat ht
    apply ContinuousLinearMap.ext
    intro z
    rw [hpV t ht, ContinuousLinearMap.comp_apply, hmt, hat]
    change vectorMetricFamilyMass qW gW d.hbW d.hAW (pt t) (a t) (Kv.symm z) =
      vectorMetricFamilyMass qV gV d.hbV d.hAV (pt t) (Kv (a t)) z
    simpa only [Kv.apply_symm_apply] using (hm (pt t) (a t) (Kv.symm z)).symm
  · filter_upwards [hdV, hpf, haV] with t hdt hft hat
    apply ContinuousLinearMap.ext
    intro z
    rw [hdt, ContinuousLinearMap.comp_apply, hft, hat]
    change vectorMetricFamilyFlux qW gW d.hbW d.hAW d.hRW (pt t) (a t) (Kv.symm z) =
      vectorMetricFamilyFlux qV gV d.hbV d.hAV d.hRV (pt t) (Kv (a t)) z
    simpa only [Kv.apply_symm_apply] using (hf (pt t) (a t) (Kv.symm z)).symm
  · apply ContinuousLinearMap.ext
    intro z
    change p.initial (Kv.symm z) = ⟪Jv u, (TensorH1ComplToTensorL2 qV 1 0) z⟫_ℝ
    rw [hpi, ContinuousLinearMap.comp_apply, hji, Jv.inner_map_map]
    rfl
  · filter_upwards [hva, haV] with t hvt hat
    change Jv (v (pt t)) = (TensorH1ComplToTensorL2 qV 1 0) (aV t)
    rw [hvt, hat, hj]
  · intro t z
    change vectorL2FamilyMass qV gV d.hbV t (Jv (v t))
      ((TensorH1ComplToTensorL2 qV 1 0) z) = pV.toFun t z
    rw [hji, d.vectorL2, hpt, hpV t t.property]
    rfl


private def nativeScalarWeakStatement
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T CV BV RV CW BW RW : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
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
    ∀ d : NestedFormsData q g (Icc (0 : ℝ) T) CV BV RV CW BW RW hVU,
    ∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I W qW)) (a : timeL2 (TensorH1Compl qW 0 0) T)
      (v : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW)))
      (p : timeH1 (TensorH1Compl qW 0 0 →L[ℝ] ℝ) T),
      p.toFun =ᵐ[ν] (fun t => scalarMetricFamilyMass qW gW d.hbW (pt t) (a t)) →
      p.deriv =ᵐ[ν] (fun t => -scalarMetricFamilyEnergy qW gW d.hbW (pt t) (a t)) →
      p.initial = (innerSL ℝ u).comp (scalarH1ToL2 qW) →
      (fun t => v (pt t)) =ᵐ[ν] (fun t => (scalarH1ToL2 qW) (a t)) →
      (∀ t z, scalarL2MetricFamilyMass qW gW d.hbW t (v t) ((scalarH1ToL2 qW) z) =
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
      (pV.toFun =ᵐ[ν] fun t => scalarMetricFamilyMass qV gV d.hbV (pt t) (aV t)) ∧
      (pV.deriv =ᵐ[ν] fun t => -scalarMetricFamilyEnergy qV gV d.hbV (pt t) (aV t)) ∧
      pV.initial = (innerSL ℝ (Js u)).comp (scalarH1ToL2 qV) ∧
      ((fun t => vV (pt t)) =ᵐ[ν] fun t => (scalarH1ToL2 qV) (aV t)) ∧
      (∀ t z, scalarL2MetricFamilyMass qV gV d.hbV t (vV t) ((scalarH1ToL2 qV) z) =
        pV.toFun t z)

private lemma native_scalar_weak_transport
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T CV BV RV CW BW RW : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeScalarWeakStatement q g (CV := CV) (BV := BV) (RV := RV)
      (CW := CW) (BW := BW) (RW := RW) hT hVU := by
  unfold nativeScalarWeakStatement
  intro _σU _σV W _σW qV qW gV gW Js Ks ν pt d
  have hj : ∀ a, (scalarH1ToL2 qV) (Ks a) = Js ((scalarH1ToL2 qW) a) :=
    scalar_l2_diagram q hVU
  have hm (t : Icc (0 : ℝ) T) (a b : TensorH1Compl qW 0 0) :
      scalarMetricFamilyMass qV gV d.hbV t (Ks a) (Ks b) =
        scalarMetricFamilyMass qW gW d.hbW t a b := (d.scalar t a b).1
  have hf (t : Icc (0 : ℝ) T) (a b : TensorH1Compl qW 0 0) :
      -scalarMetricFamilyEnergy qV gV d.hbV t (Ks a) (Ks b) =
        -scalarMetricFamilyEnergy qW gW d.hbW t a b := congrArg Neg.neg (d.scalar t a b).2
  intro u a v p hpm hpf hpi hva hpt aV vV Dm pV
  have hpV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      pV.toFun t = (p.toFun t).comp Ks.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    timeOpH1_toFun (fun _ : ℝ => Dm) (contDiffOn_const (c := Dm)) p ht
  have hdV : pV.deriv =ᵐ[ν] fun t =>
      (p.deriv t).comp Ks.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    change (timeOpH1 (fun _ : ℝ => Dm) (contDiffOn_const (c := Dm)) p).deriv =ᵐ[timeMeasure T]
      (fun t => Dm (p.deriv t))
    simpa only [deriv_const, zero_apply, zero_add] using
      timeOpH1_deriv_ae (fun _ : ℝ => Dm) (contDiffOn_const (c := Dm)) p
  have haV : aV =ᵐ[ν] fun t => Ks (a t) :=
    Ks.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL a
  have hji (z : TensorH1Compl qV 0 0) :
      (scalarH1ToL2 qV) z = Js ((scalarH1ToL2 qW) (Ks.symm z)) := by
    simpa only [Ks.apply_symm_apply] using hj (Ks.symm z)
  refine ⟨hpV, hdV, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hpm, haV, ae_restrict_mem measurableSet_Icc] with t hmt hat ht
    apply ContinuousLinearMap.ext
    intro z
    rw [hpV t ht, ContinuousLinearMap.comp_apply, hmt, hat]
    change scalarMetricFamilyMass qW gW d.hbW (pt t) (a t) (Ks.symm z) =
      scalarMetricFamilyMass qV gV d.hbV (pt t) (Ks (a t)) z
    simpa only [Ks.apply_symm_apply] using (hm (pt t) (a t) (Ks.symm z)).symm
  · filter_upwards [hdV, hpf, haV] with t hdt hft hat
    apply ContinuousLinearMap.ext
    intro z
    rw [hdt, ContinuousLinearMap.comp_apply, hft, hat]
    change -scalarMetricFamilyEnergy qW gW d.hbW (pt t) (a t) (Ks.symm z) =
      -scalarMetricFamilyEnergy qV gV d.hbV (pt t) (Ks (a t)) z
    simpa only [Ks.apply_symm_apply] using
      (hf (pt t) (a t) (Ks.symm z)).symm
  · apply ContinuousLinearMap.ext
    intro z
    change p.initial (Ks.symm z) = ⟪Js u, (scalarH1ToL2 qV) z⟫_ℝ
    rw [hpi, ContinuousLinearMap.comp_apply, hji, Js.inner_map_map]
    rfl
  · filter_upwards [hva, haV] with t hvt hat
    change Js (v (pt t)) = (scalarH1ToL2 qV) (aV t)
    rw [hvt, hat, hj]
  · intro t z
    change scalarL2MetricFamilyMass qV gV d.hbV t (Js (v t)) ((scalarH1ToL2 qV) z) = pV.toFun t z
    rw [hji, d.scalarL2, hpt, hpV t t.property]
    rfl



private def localVectorWeakContract
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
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
    let _Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let _Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ {CV BV KRV CW BW KRW KS : ℝ} (_hRV0 : 0 ≤ KRV) (_hKS0 : 0 ≤ KS),
      ∀ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qV (gV t) BV)
      (hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KRV * (gV t).inner x v v)
      (_hScV : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : V, |metricScalarAt (gV t) x| ≤ KS)
      (hbW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (hAW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qW (gW t) BW)
      (hRW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ KRW * (gW t).inner x v v),
    (∀ (u : TensorL2 1 0 qW) (a : timeL2 (TensorH1Compl qW 1 0) T)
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
        pV.toFun t z))


private def localScalarWeakContract
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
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
    let _Jv := (exists_unique_native_nested_vector_transport q hVU).choose
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let _Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ {CV BV KRV CW BW KRW KS : ℝ} (_hRV0 : 0 ≤ KRV) (_hKS0 : 0 ≤ KS),
      ∀ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (_hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qV (gV t) BV)
      (_hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KRV * (gV t).inner x v v)
      (_hScV : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : V, |metricScalarAt (gV t) x| ≤ KS)
      (hbW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (_hAW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qW (gW t) BW)
      (_hRW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ KRW * (gW t).inner x v v),
    (∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I W qW)) (a : timeL2 (TensorH1Compl qW 0 0) T)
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
        pV.toFun t z))


private def localVectorCoherenceContract
    (S : SolutionOn (I := I) (M := M) D) (_hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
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
    let _Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let _Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ {CV BV KRV CW BW KRW KS : ℝ} (_hRV0 : 0 ≤ KRV) (_hKS0 : 0 ≤ KS),
      ∀ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qV (gV t) BV)
      (hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KRV * (gV t).inner x v v)
      (_hScV : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : V, |metricScalarAt (gV t) x| ≤ KS)
      (hbW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (hAW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qW (gW t) BW)
      (hRW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ KRW * (gW t).inner x v v),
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
      aV = Kv.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν aW)


private def localScalarCoherenceContract
    (S : SolutionOn (I := I) (M := M) D) (_hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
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
    let _Jv := (exists_unique_native_nested_vector_transport q hVU).choose
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let _Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ {CV BV KRV CW BW KRW KS : ℝ} (_hRV0 : 0 ≤ KRV) (_hKS0 : 0 ≤ KS),
      ∀ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (_hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qV (gV t) BV)
      (_hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KRV * (gV t).inner x v v)
      (_hScV : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : V, |metricScalarAt (gV t) x| ≤ KS)
      (hbW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW)
      (_hAW : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qW (gW t) BW)
      (_hRW : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : W) (v : TangentSpace I x),
        |ricciTensor (gW t) x v v| ≤ KRW * (gW t).inner x v v),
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


private lemma independent_vector_weak
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    localVectorWeakContract q g hT hVU := by
  unfold localVectorWeakContract
  intro _σU _σV W _σW qV qW gV gW Jv Js Kv Ks ν pt
    CV BV RV CW BW RW KS _hRV0 _hKS0 hbV hAV hRV _hScV hbW hAW hRW
  have d := native_forms_data q g (Icc (0 : ℝ) T) hVU
    hbV hbW hAV hAW hRV hRW
  intro u a v p hm hf hi ha hp
  exact native_vector_weak_transport q g (CV := CV) (BV := BV) (RV := RV)
    (CW := CW) (BW := BW) (RW := RW) hT hVU d u a v p hm hf hi ha hp


private lemma independent_scalar_weak
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    localScalarWeakContract q g hT hVU := by
  unfold localScalarWeakContract
  intro _σU _σV W _σW qV qW gV gW Jv Js Kv Ks ν pt
    CV BV RV CW BW RW KS _hRV0 _hKS0 hbV hAV hRV _hScV hbW hAW hRW
  have d := native_forms_data q g (Icc (0 : ℝ) T) hVU
    hbV hbW hAV hAW hRV hRW
  intro u a v p hm hf hi ha hp
  exact native_scalar_weak_transport q g (CV := CV) (BV := BV) (RV := RV)
    (CW := CW) (BW := BW) (RW := RW) hT hVU d u a v p hm hf hi ha hp


private lemma independent_vector_coherence
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    localVectorCoherenceContract S hS hT hreg hVU := by
  unfold localVectorCoherenceContract
  intro q g _σU _σV W _σW qV qW gV gW Jv Js Kv Ks ν pt
    CV BV RV CW BW RW KS hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
  have hw := independent_vector_weak q g hT hVU hRV0 hKS0
    hbV hAV hRV hScV hbW hAW hRW
  intro uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV
  let aT := Kv.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν aW
  let Dm : (TensorH1Compl qW 1 0 →L[ℝ] ℝ) →L[ℝ]
      (TensorH1Compl qV 1 0 →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ
      Kv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let pT := timeOpH1 (fun _ : ℝ => Dm) (contDiffOn_const (c := Dm)) pW
  obtain ⟨_hval, _hder, _hinit, hmT, hfT, hiT, haT, hpT⟩ :=
    hw uW aW vW pW hmW hfW hiW haW hpW
  have he := native_vector_mass_trace_unique (solutionOnRestrictOpen S V)
    (isSolutionOn_restrictOpen S hS V) hT hRV0 hKS0 hreg hbV hAV hRV hScV
    aV aT pV pT hmV hmT hfV hfT (hiV.trans hiT.symm)
    vV (fun t => Jv (vW t)) vV.continuous (Jv.continuous.comp vW.continuous) hpV hpT
  refine ⟨fun t => congrFun he t, ?_⟩
  apply Lp.ext
  filter_upwards [haV, haT] with t hVt hTt
  apply vectorH1ToTensorL2_injective qV
  exact hVt.symm.trans ((congrFun he (pt t)).trans hTt)


private lemma independent_scalar_coherence
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    localScalarCoherenceContract S hS hT hreg hVU := by
  unfold localScalarCoherenceContract
  intro q g _σU _σV W _σW qV qW gV gW Jv Js Kv Ks ν pt
    CV BV RV CW BW RW KS hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
  have hw := independent_scalar_weak q g hT hVU hRV0 hKS0
    hbV hAV hRV hScV hbW hAW hRW
  intro uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV
  let aT := Ks.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 ν aW
  let Dm : (TensorH1Compl qW 0 0 →L[ℝ] ℝ) →L[ℝ]
      (TensorH1Compl qV 0 0 →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ
      Ks.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let pT := timeOpH1 (fun _ : ℝ => Dm) (contDiffOn_const (c := Dm)) pW
  obtain ⟨_hval, _hder, _hinit, hmT, hfT, hiT, haT, hpT⟩ :=
    hw uW aW vW pW hmW hfW hiW haW hpW
  have he := native_reversed_scalar_mass_trace_unique (solutionOnRestrictOpen S V)
    (isSolutionOn_restrictOpen S hS V) hT hKS0 hreg hbV hScV
    aV aT pV pT hmV hmT hfV hfT (hiV.trans hiT.symm)
    vV (fun t => Js (vW t)) vV.continuous (Js.continuous.comp vW.continuous) hpV hpT
  refine ⟨fun t => congrFun he t, ?_⟩
  apply Lp.ext
  filter_upwards [haV, haT] with t hVt hTt
  apply scalarH1ToL2_injective qV
  exact hVt.symm.trans ((congrFun he (pt t)).trans hTt)



private lemma independent_weak
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeIndependentNestedWeakContract S hS hT hreg hVU := by
  unfold nativeIndependentNestedWeakContract
  intro q g _σU _σV W _σW qV qW gV gW Jv Js Kv Ks ν pt
    CV BV RV CW BW RW KS hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
  have hv := independent_vector_weak q g hT hVU
    (CV := CV) (BV := BV) (KRV := RV) (CW := CW) (BW := BW) (KRW := RW) (KS := KS)
    hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
  have hs := independent_scalar_weak q g hT hVU
    (CV := CV) (BV := BV) (KRV := RV) (CW := CW) (BW := BW) (KRW := RW) (KS := KS)
    hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
  exact ⟨hv, hs⟩


private lemma coherence_from_parts
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (hvec : localVectorCoherenceContract S hS hT hreg hVU)
    (hsca : localScalarCoherenceContract S hS hT hreg hVU) :
    nativeIndependentNestedCoherenceContract S hS hT hreg hVU := by
  dsimp only [nativeIndependentNestedCoherenceContract]
  intro CV BV RV CW BW RW KS hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
  have hv := hvec
    (CV := CV) (BV := BV) (KRV := RV) (CW := CW) (BW := BW) (KRW := RW) (KS := KS)
    hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
  have hs := hsca
    (CV := CV) (BV := BV) (KRV := RV) (CW := CW) (BW := BW) (KRW := RW) (KS := KS)
    hRV0 hKS0 hbV hAV hRV hScV hbW hAW hRW
  constructor
  · intro uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV
    exact hv uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV
  · intro uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV
    exact hs uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV


private lemma independent_coherence
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeIndependentNestedCoherenceContract S hS hT hreg hVU :=
  coherence_from_parts S hS hT hreg hVU
    (independent_vector_coherence S hS hT hreg hVU)
    (independent_scalar_coherence S hS hT hreg hVU)

/-- Canonical nested transport preserves full native weak solutions and identifies
independent local constructions at every time and in time-integrated H1. -/
theorem native_independent_nested_evolution_coherence
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeIndependentNestedEvolutionContract S hS hT hreg hVU :=
  ⟨independent_weak S hS hT hreg hVU, independent_coherence S hS hT hreg hVU⟩

end DifferentialGeometry.PDE.RicciFlow
