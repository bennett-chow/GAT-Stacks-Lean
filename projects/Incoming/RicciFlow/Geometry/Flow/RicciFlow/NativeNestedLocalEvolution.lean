/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedEvolutionCoherence
import RicciFlow.Geometry.Flow.RicciFlow.NativeEvolutionBoundIndependence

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

def nativeNestedLocalEvolutionContract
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
    ∀ {CV BV KRV CW BW KRW : ℝ},
      ∀ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qV (gV t) BV)
      (hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KRV * (gV t).inner x v v)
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

private structure LocalCoherenceData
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
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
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
      (∀ t, vV t = Jv (vW t)))
  scalar :
    let W := nestedOpen (U := U) (V := V)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let gV := fun t => (g t).restrictOpen V
    let gW := fun t => ((g t).restrictOpen U).restrictOpen W
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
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
      (∀ t, vV t = Js (vW t)))


private lemma native_local_data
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
    LocalCoherenceData (S.family.metric c) (fun t => S.family.metric (c - t))
      T C B KR KS hT hVU := by
  intro _σU _σV W _σW
  have h0 := exists_native_nested_evolution_coherence
    (c := c) (T := T) (C := C) (B := B) (KR := KR) (KS := KS)
    S hS hT hKR hKS hreg hb hA hR hSc hVU
  let hbV := h0.choose
  have h1 := h0.choose_spec
  let hAV := h1.choose
  have h2 := h1.choose_spec
  let hRV := h2.choose
  have h3 := h2.choose_spec
  let hScV := h3.choose
  have h4 := h3.choose_spec
  let hbW := h4.choose
  have h5 := h4.choose_spec
  let hAW := h5.choose
  have h6 := h5.choose_spec
  let hRW := h6.choose
  have h7 := h6.choose_spec
  let hScW := h7.choose
  have h8 := h7.choose_spec
  refine ⟨hbV, hAV, hRV, hScV, hbW, hAW, hRW, hScW, ?_, ?_⟩
  · intro W' qV qW gV gW Jv ν pt uW aW vW pW hmW hfW hiW haW hpW
      aV vV pV hmV hfV hiV haV hpV
    exact (h8.1 uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV).1
  · intro W' qV qW gV gW Js ν pt uW aW vW pW hmW hfW hiW haW hpW
      aV vV pV hmV hfV hiV haV hpV
    exact (h8.2 uW aW vW pW hmW hfW hiW haW hpW aV vV pV hmV hfV hiV haV hpV).1

private lemma rebound_vector
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T C₀ C₁ B₀ B₁ R₀ R₁ : ℝ} (hT : 0 < T)
    (hb₀ : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g t) C₀)
    (hb₁ : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g t) C₁)
    (hA₀ : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound q (g t) B₀)
    (hA₁ : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound q (g t) B₁)
    (hR₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ R₀ * (g t).inner x v v)
    (hR₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ R₁ * (g t).inner x v v) :
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ (u : TensorL2 1 0 q) (a : timeL2 (TensorH1Compl q 1 0) T)
      (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T),
      (p.toFun =ᵐ[ν] (fun t => vectorMetricFamilyMass q g hb₁ hA₁ (pt t) (a t))) ∧
      (p.deriv =ᵐ[ν] (fun t => vectorMetricFamilyFlux q g hb₁ hA₁ hR₁ (pt t) (a t))) ∧
      p.initial = (innerSL ℝ u).comp (TensorH1ComplToTensorL2 q 1 0) ∧
      ((fun t => v (pt t)) =ᵐ[ν] (fun t => (TensorH1ComplToTensorL2 q 1 0) (a t))) ∧
      (∀ t z, vectorL2FamilyMass q g hb₁ t (v t) ((TensorH1ComplToTensorL2 q 1 0) z) =
        p.toFun t z) →
      (p.toFun =ᵐ[ν] (fun t => vectorMetricFamilyMass q g hb₀ hA₀ (pt t) (a t))) ∧
      (p.deriv =ᵐ[ν] (fun t => vectorMetricFamilyFlux q g hb₀ hA₀ hR₀ (pt t) (a t))) ∧
      p.initial = (innerSL ℝ u).comp (TensorH1ComplToTensorL2 q 1 0) ∧
      ((fun t => v (pt t)) =ᵐ[ν] (fun t => (TensorH1ComplToTensorL2 q 1 0) (a t))) ∧
      (∀ t z, vectorL2FamilyMass q g hb₀ t (v t) ((TensorH1ComplToTensorL2 q 1 0) z) =
        p.toFun t z) := by
  intro ν pt u a v p hp
  have hf := native_metric_family_forms_independent q g hb₀ hb₁ hA₀ hA₁ hR₀ hR₁
  have hm (t) := (hf t).1
  have hd (t) := (hf t).2.2.2.1
  have hl (t) := (hf t).2.2.2.2.2.2.1
  exact ⟨by simpa only [hm] using hp.1, by simpa only [hd] using hp.2.1,
    hp.2.2.1, hp.2.2.2.1, by simpa only [hl] using hp.2.2.2.2⟩

private lemma local_vector
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR KS : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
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
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ _d : LocalCoherenceData q g T C B KR KS hT hVU,
    ∀ {CV BV KRV CW BW KRW : ℝ},
      ∀ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hAV : ∀ t ∈ Icc (0 : ℝ) T, VectorConnectionBound qV (gV t) BV)
      (hRV : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : V) (v : TangentSpace I x),
        |ricciTensor (gV t) x v v| ≤ KRV * (gV t).inner x v v)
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
      (∀ t, vV t = Jv (vW t))) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let : SigmaCompactSpace (nestedOpen (U := U) (V := V)) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (nestedOpen (U := U) (V := V)).isOpen)
  dsimp only
  intro d CV BV KRV CW BW KRW hbV hAV hRV hbW hAW hRW uW aW vW pW hpmW hpdW hpiW hpaW hptW aV vV
    pV hpmV hpdV hpiV hpaV hptV
  have hw := rebound_vector (((S.family.metric c).restrictOpen U).restrictOpen (nestedOpen (U :=
    U) (V := V))) (fun t => ((S.family.metric (c - t)).restrictOpen U).restrictOpen (nestedOpen (U
    := U) (V := V))) hT d.hbW hbW d.hAW hAW d.hRW hRW uW aW vW pW
    ⟨hpmW, hpdW, hpiW, hpaW, hptW⟩
  have hv' := rebound_vector ((S.family.metric c).restrictOpen V) (fun t => (S.family.metric (c -
    t)).restrictOpen V) hT d.hbV hbV d.hAV hAV d.hRV hRV
    (((exists_unique_native_nested_vector_transport (S.family.metric c) hVU).choose) uW) aV vV pV
    ⟨hpmV, hpdV, hpiV, hpaV, hptV⟩
  exact d.vector uW aW vW pW hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2
    aV vV pV hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2.1 hv'.2.2.2.2

private lemma local_scalar
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR KS : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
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
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∀ _d : LocalCoherenceData q g T C B KR KS hT hVU,
    ∀ {CV CW : ℝ},
      ∀ (hbV : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set V) qV (gV t) CV)
      (hbW : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set W) qW (gW t) CW) ,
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
      (∀ t, vV t = Js (vW t)))
 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let : SigmaCompactSpace (nestedOpen (U := U) (V := V)) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (nestedOpen (U := U) (V := V)).isOpen)
  dsimp only
  intro d CV CW hbV hbW
  have formsV := native_metric_family_forms_independent ((S.family.metric c).restrictOpen V) (fun
    t => (S.family.metric (c - t)).restrictOpen V) d.hbV hbV d.hAV d.hAV d.hRV d.hRV
  have formsW := native_metric_family_forms_independent (((S.family.metric c).restrictOpen
    U).restrictOpen (nestedOpen (U := U) (V := V))) (fun t => ((S.family.metric (c -
    t)).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) d.hbW hbW d.hAW d.hAW d.hRW
      d.hRW
  have smV (t) := (formsV t).2.2.2.2.1
  have seV (t) := (formsV t).2.2.2.2.2.1
  have slV (t) := (formsV t).2.2.2.2.2.2.2
  have smW (t) := (formsW t).2.2.2.2.1
  have seW (t) := (formsW t).2.2.2.2.2.1
  have slW (t) := (formsW t).2.2.2.2.2.2.2
  intro uW aW vW pW hpmW hpdW hpiW hpaW hptW aV vV pV hpmV hpdV hpiV hpaV hptV
  exact d.scalar uW aW vW pW
    (by
      change pW.toFun =ᵐ[(timeMeasure T)] (fun t => scalarMetricFamilyMass (((S.family.metric
        c).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) (fun t =>
        ((S.family.metric (c - t)).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V)))
        d.hbW ((projIcc 0 T hT.le) t) (aW t))
      simpa only [smW] using hpmW)
    (by
      change pW.deriv =ᵐ[(timeMeasure T)] (fun t => -scalarMetricFamilyEnergy (((S.family.metric
        c).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) (fun t =>
        ((S.family.metric (c - t)).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V)))
        d.hbW ((projIcc 0 T hT.le) t) (aW t))
      simpa only [seW] using hpdW) hpiW hpaW
    (by
      change ∀ t z, scalarL2MetricFamilyMass (((S.family.metric c).restrictOpen U).restrictOpen
        (nestedOpen (U := U) (V := V))) (fun t => ((S.family.metric (c - t)).restrictOpen
        U).restrictOpen (nestedOpen (U := U) (V := V))) d.hbW t (vW t) (scalarH1ToL2
        (((S.family.metric c).restrictOpen U).restrictOpen (nestedOpen (U := U) (V := V))) z) =
        pW.toFun t z
      simpa only [slW] using hptW) aV vV pV
    (by
      change pV.toFun =ᵐ[(timeMeasure T)] (fun t => scalarMetricFamilyMass ((S.family.metric
        c).restrictOpen V) (fun t => (S.family.metric (c - t)).restrictOpen V) d.hbV ((projIcc 0 T
        hT.le) t) (aV t))
      simpa only [smV] using hpmV)
    (by
      change pV.deriv =ᵐ[(timeMeasure T)] (fun t => -scalarMetricFamilyEnergy ((S.family.metric
        c).restrictOpen V) (fun t => (S.family.metric (c - t)).restrictOpen V) d.hbV ((projIcc 0 T
        hT.le) t) (aV t))
      simpa only [seV] using hpdV) hpiV hpaV
    (by
      change ∀ t z, scalarL2MetricFamilyMass ((S.family.metric c).restrictOpen V) (fun t =>
        (S.family.metric (c - t)).restrictOpen V) d.hbV t (vV t) (scalarH1ToL2 ((S.family.metric
        c).restrictOpen V) z) = pV.toFun t z
      simpa only [slV] using hptV)

/-- Native coherence allows independently obtained local bounds. -/
theorem native_nested_local_evolution_coherence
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
    nativeNestedLocalEvolutionContract S hS hT hKR hKS hreg hb hA hR hSc hVU := by
  unfold nativeNestedLocalEvolutionContract
  intro q g _σU _σV W _σW qV qW gV gW Jv Js Kv Ks ν pt CV BV KRV CW BW KRW
    hbV hAV hRV hbW hAW hRW
  have d := native_local_data (c := c) (T := T) (C := C) (B := B) (KR := KR) (KS := KS)
    S hS hT hKR hKS hreg hb hA hR hSc hVU
  constructor
  · intro uW aW vW pW hpmW hpdW hpiW hpaW hptW aV vV pV hpmV hpdV hpiV hpaV hptV
    have hc := local_vector (c := c) (T := T) (C := C) (B := B) (KR := KR) (KS := KS)
      S hT hVU d (CV := CV) (BV := BV) (KRV := KRV) (CW := CW) (BW := BW) (KRW := KRW)
      hbV hAV hRV hbW hAW hRW
      uW aW vW pW hpmW hpdW hpiW hpaW hptW aV vV pV hpmV hpdV hpiV hpaV hptV
    refine ⟨hc, ?_⟩
    apply Lp.ext
    have hcomp := Kv.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL aW
    filter_upwards [hpaV, hpaW, hcomp] with t hvt hwt hkt
    apply vectorH1ToTensorL2_injective qV
    rw [hkt]
    have hj : ∀ u : TensorH1Compl qW 1 0,
        (TensorH1ComplToTensorL2 qV 1 0) (Kv u) = Jv ((TensorH1ComplToTensorL2 qW 1 0) u) :=
      (exists_unique_native_nested_vector_H1_transport q hVU).choose_spec.1.1
    exact (hvt.symm.trans ((hc (pt t)).trans (congrArg Jv hwt))).trans (hj (aW t)).symm
  · intro uW aW vW pW hpmW hpdW hpiW hpaW hptW aV vV pV hpmV hpdV hpiV hpaV hptV
    have hc := local_scalar (c := c) (T := T) (C := C) (B := B) (KR := KR) (KS := KS)
      S hT hVU d (CV := CV) (CW := CW) hbV hbW
      uW aW vW pW hpmW hpdW hpiW hpaW hptW aV vV pV hpmV hpdV hpiV hpaV hptV
    refine ⟨hc, ?_⟩
    apply Lp.ext
    have hcomp := Ks.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL aW
    filter_upwards [hpaV, hpaW, hcomp] with t hvt hwt hkt
    apply scalarH1ToL2_injective qV
    rw [hkt]
    have hj : ∀ u : TensorH1Compl qW 0 0,
        (scalarH1ToL2 qV) (Ks u) = Js ((scalarH1ToL2 qW) u) :=
      (exists_unique_native_nested_scalar_H1_transport q hVU).choose_spec.1.1
    exact (hvt.symm.trans ((hc (pt t)).trans (congrArg Js hwt))).trans (hj (aW t)).symm

end DifferentialGeometry.PDE.RicciFlow
