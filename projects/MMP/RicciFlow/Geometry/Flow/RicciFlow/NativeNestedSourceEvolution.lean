/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeComparedNestedEvolutions
import RicciFlow.Analysis.Sobolev.NestedWeightedSource
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import RicciFlow.Analysis.Sobolev.NativeSourceOpenExtension
import RicciFlow.Analysis.Integration.L2.ScalarOpenRestriction

/-! # Nested evolution comparison from the original common source -/
noncomputable section
open DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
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

open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.L2.VectorPhysicalNorm

private def vectorPacket {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (_U : TopologicalSpace.Opens M) :=
    let q := S.family.metric c
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let jv := TensorH1ComplToTensorL2 q 1 0
    let ev := vectorMetricFamilyEnergy q g hbRev hARev
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    fun
    (Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q))
    (Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T) =>
∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 q,
  ‖Qv u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
  p.toFun =ᵐ[ν] (fun t => mv (pt t) (Qv u t)) ∧
  p.deriv =ᵐ[ν] (fun t => fv (pt t) (Qv u t)) ∧
  p.initial = (innerSL ℝ u).comp jv ∧
  (fun t => (Pv u) (pt t)) =ᵐ[ν] (fun t => jv (Qv u t)) ∧
  (∀ t z, vectorL2FamilyMass q g hbRev t ((Pv u) t) (jv z) = p.toFun t z) ∧
  (Pv u) ⟨0, le_rfl, hT.le⟩ = u ∧
  Integrable (fun t => ev (pt t) (Qv u t) (Qv u t)) ν ∧
  (∀ t : Icc (0 : ℝ) T,
      ‖Ft t ((Pv u) t)‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..(t : ℝ), ev (pt r) (Qv u r) (Qv u r)) ≤
        ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ)))

private def smallVectorPacket {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (U : TopologicalSpace.Opens M) :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let jv := TensorH1ComplToTensorL2 q 1 0
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let ev := vectorMetricFamilyEnergy q g hbRev hARev
    let Jv := vectorOpenH1Isometry q U
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    fun
    (Lv : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q)
    (PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU))
    (QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T) =>
∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 qU,
  ‖QvU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
∃ p : timeH1 (TensorH1Compl qU 1 0 →L[ℝ] ℝ) T,
  (∀ᵐ t ∂ν, ∀ z, p.toFun t z = mv (pt t) (Jv (QvU u t)) (Jv z)) ∧
  (∀ᵐ t ∂ν, ∀ z, p.deriv t z = fv (pt t) (Jv (QvU u t)) (Jv z)) ∧
  (∀ z, p.initial z = ⟪Lv u, jv (Jv z)⟫_ℝ) ∧
  (fun t => (PvU u) (pt t)) =ᵐ[ν] (fun t => jvU (QvU u t)) ∧
  (∀ t z, vectorL2FamilyMass q g hbRev t (Lv ((PvU u) t)) (jv (Jv z)) = p.toFun t z) ∧
  (PvU u) ⟨0, le_rfl, hT.le⟩ = u ∧
  Integrable (fun t => ev (pt t) (Jv (QvU u t)) (Jv (QvU u t))) ν ∧
  (∀ t : Icc (0 : ℝ) T,
    ‖Ft t (Lv ((PvU u) t))‖ ^ 2 +
        2 * (∫ r in (0 : ℝ)..(t : ℝ), ev (pt r) (Jv (QvU u r)) (Jv (QvU u r))) ≤
      ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ)))

private def scalarPacket {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (_hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (_hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (U : TopologicalSpace.Opens M) :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let K := Icc (c - T) c
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let js := scalarH1ToL2 q
    let jsU := scalarH1ToL2 qU
    let Ls := scalarOpenL2Isometry q U
    let smass := scalarL2MetricFamilyMass q g hbRev
    let Js := scalarOpenH1Isometry q U
    let ms := scalarMetricFamilyMass q g hbRev
    let es := scalarMetricFamilyEnergy q g hbRev
    fun
      (Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
      (Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] timeL2 (TensorH1Compl q 0 0) T)
      (PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)))
      (QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] timeL2 (TensorH1Compl qU 0 0) T) =>
(∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    ‖Qs u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
  ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
    p.toFun =ᵐ[ν] (fun t => ms (pt t) (Qs u t)) ∧
    p.deriv =ᵐ[ν] (fun t => -es (pt t) (Qs u t)) ∧
    p.initial = (innerSL ℝ u).comp js ∧
    (fun t => (Ps u) (pt t)) =ᵐ[ν] (fun t => js (Qs u t)) ∧
    (∀ t z, smass t ((Ps u) t) (js z) = p.toFun t z) ∧
    (Ps u) ⟨0, le_rfl, hT.le⟩ = u ∧
    Integrable (fun t => es (pt t) (Qs u t) (Qs u t)) ν ∧
    (∀ t : Icc (0 : ℝ) T,
        smass t ((Ps u) t) ((Ps u) t) +
          2 * (∫ r in (0 : ℝ)..(t : ℝ), es (pt r) (Qs u r) (Qs u r)) ≤
          ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ)))) ∧
(∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
    ‖QsU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
  ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
    (∀ᵐ t ∂ν, ∀ z, p.toFun t z = ms (pt t) (Js (QsU u t)) (Js z)) ∧
    (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -es (pt t) (Js (QsU u t)) (Js z)) ∧
    (∀ z, p.initial z = ⟪Ls u, js (Js z)⟫_ℝ) ∧
    (fun t => (PsU u) (pt t)) =ᵐ[ν] (fun t => jsU (QsU u t)) ∧
    (∀ t z, smass t (Ls ((PsU u) t)) (js (Js z)) = p.toFun t z) ∧
    (PsU u) ⟨0, le_rfl, hT.le⟩ = u ∧
    Integrable (fun t => es (pt t) (Js (QsU u t)) (Js (QsU u t))) ν ∧
    (∀ t : Icc (0 : ℝ) T,
      smass t (Ls ((PsU u) t)) (Ls ((PsU u) t)) +
          2 * (∫ r in (0 : ℝ)..(t : ℝ), es (pt r) (Js (QsU u r)) (Js (QsU u r))) ≤
        ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ))) ∧
    ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PsU u) t x) ∧
      (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jsU (QsU u t) x))) ∧
(∀ u v, ∃ w : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
  (∀ᵐ t ∂ν, ∀ z,
    w.toFun t (Js z) = ms (pt t) (Qs u t - Js (QsU v t)) (Js z)) ∧
  (∀ᵐ t ∂ν, ∀ z,
    w.deriv t (Js z) = -es (pt t) (Qs u t - Js (QsU v t)) (Js z)) ∧
  (∀ y, w.initial y =
    ⟪u - Ls v, js (Js (Js.toContinuousLinearMap.adjoint y))⟫_ℝ) ∧
  (∀ t z, smass t ((Ps u) t - Ls ((PsU v) t)) (js (Js z)) = w.toFun t (Js z)) ∧
  (Ps u) ⟨0, le_rfl, hT.le⟩ = u ∧
  (PsU v) ⟨0, le_rfl, hT.le⟩ = v ∧
  (fun t => (Ps u) (pt t)) =ᵐ[ν] (fun t => js (Qs u t)) ∧
  (fun t => (PsU v) (pt t)) =ᵐ[ν] (fun t => jsU (QsU v t)) ∧
  ((∀ z, ⟪u - Ls v, js (Js z)⟫_ℝ = 0) → w.initial = 0)) ∧
(∀ v : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
  (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
  (∀ t : Icc (0 : ℝ) T,
    ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ Ls ((PsU v) t) x ∧ Ls ((PsU v) t) x ≤ (Ps (Ls v)) t x) ∧
  (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
    0 ≤ scalarH1ToL2 (g (pt r))
      (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
        (Js (QsU v r))) x ∧
    scalarH1ToL2 (g (pt r))
      (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
        (Js (QsU v r))) x ≤
      scalarH1ToL2 (g (pt r))
        (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
          (Qs (Ls v) r)) x)) ∧
∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I M q))
  (v : Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
  (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
  (∀ᵐ x ∂riemannianVolumeMeasure I M q, Ls v x ≤ u x) →
  (∀ t : Icc (0 : ℝ) T,
    ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ Ls ((PsU v) t) x ∧ Ls ((PsU v) t) x ≤ (Ps u) t x) ∧
  (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
    0 ≤ scalarH1ToL2 (g (pt r))
      (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
        (Js (QsU v r))) x ∧
    scalarH1ToL2 (g (pt r))
      (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
        (Js (QsU v r))) x ≤
      scalarH1ToL2 (g (pt r))
        (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
          (Qs u r)) x)

def nativeNestedSourceEvolutionContract
    (S : SolutionOn (I := I) (M := M) D) {c T C B KR : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let SU := solutionOnRestrictOpen S U
    ∀ (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set U) (SU.family.metric c) (SU.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (SU.family.metric c) (SU.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (SU.family.metric t) x v v| ≤ KR * (SU.family.metric t).inner x v v)
    (_hSc : ∀ t ∈ Icc (c - T) c, ∀ x : U,
      |metricScalarAt (SU.family.metric t) x| ≤ KR),
    let qU := SU.family.metric c
    let qW := qU.restrictOpen W
    let K := Icc (c - T) c
    let gf := SU.family.metric
    let g := fun t => SU.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let jv := TensorH1ComplToTensorL2 qU 1 0
    let jvW := TensorH1ComplToTensorL2 qW 1 0
    let Ls := scalarOpenL2Isometry qU W
    let Jv := vectorOpenH1Isometry qU W
    let Js := scalarOpenH1Isometry qU W
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv qU (g t) (hbRev t t.property)
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∃ Lv : TensorL2 1 0 qW →ₗᵢ[ℝ] TensorL2 1 0 qU,
      ∃ Pv : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
        ∃ Qv : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
          ∃ PvW : TensorL2 1 0 qW →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qW),
            ∃ QvW : TensorL2 1 0 qW →L[ℝ] timeL2 (TensorH1Compl qW 1 0) T,
              ∃ Ps : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
                ∃ Qs : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                    timeL2 (TensorH1Compl qU 0 0) T,
                  ∃ PsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ]
                      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW)),
                    ∃ QsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ]
                        timeL2 (TensorH1Compl qW 0 0) T,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := U),
          (∀ x : U, Y.val x = extendOpenTangentField W X.val x) ∧
          Lv (compactTangentTensorEquiv qW X) = (compactTangentTensorEquiv qU Y : TensorL2 1 0 qU))
            ∧
      (∀ z, jv (Jv z) = Lv (jvW z)) ∧
    vectorPacket SU hT hb hA hR W Pv Qv ∧
    smallVectorPacket SU hT hb hA hR W Lv PvW QvW ∧
    scalarPacket SU hT hb hA hR W Ps Qs PsW QsW ∧
    ∃ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I U (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I U (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) ∧
    (∀ (uv : TensorL2 1 0 qU) (uvW : TensorL2 1 0 qW)
      (us : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
      (usW : Lp ℝ 2 (riemannianVolumeMeasure I W qW)),
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, N tc uv x ≤ us x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I W qW, 0 ≤ usW x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, Ls usW x ≤ us x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU,
        N tc (uv - Lv uvW) x ≤ (us - Ls usW) x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
        N (σ t) (Ft t ((Pv uv) t - Lv ((PvW uvW) t))) x ≤
          ((Ps us) t - Ls ((PsW usW) t)) x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
        N (σ t) (Ft t ((Pv uv) t - Lv ((PvW uvW) t))) x ≤
          ((Ps us) t - Ls ((PsW usW) t)) x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv qU (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (Qv uv r - Jv (QvW uvW r)))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv qU (g (pt r)) (hbRev (pt r) (pt r).property)
              (Qs us r - Js (QsW usW r))) x)) ∧
    ∀ (Z : ∀ x : M, TangentSpace I x)
      (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c),
        (S.family.metric c).inner x (Z x) (Z x) ≤ 1),
    let MU := (exists_unique_native_source_open_extension
      (S.family.metric c) U Z hZ hunit).choose_spec.1.2.choose
    let MW := (exists_unique_native_nested_weighted_source
      (S.family.metric c) hVU Z hZ hunit).choose
    let RU := (exists_unique_scalar_open_L2_restriction (S.family.metric c) U).choose
    let RW := (exists_unique_scalar_open_L2_restriction qU W).choose
    ∀ k : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c), 0 ≤ k x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
        N (σ t) (Ft t ((Pv (MU (RU k))) t - Lv ((PvW (MW (RW (RU k)))) t))) x ≤
          ((Ps (RU k)) t - Ls ((PsW (RW (RU k))) t)) x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
        N (σ t) (Ft t ((Pv (MU (RU k))) t - Lv ((PvW (MW (RW (RU k)))) t))) x ≤
          ((Ps (RU k)) t - Ls ((PsW (RW (RU k))) t)) x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv qU (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (Qv (MU (RU k)) r - Jv (QvW (MW (RW (RU k))) r)))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv qU (g (pt r)) (hbRev (pt r) (pt r).property)
              (Qs (RU k) r - Js (QsW (RW (RU k)) r))) x)

private def comparedNestedStatement {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (U : TopologicalSpace.Opens M) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let K := Icc (c - T) c
    let gf := S.family.metric
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let jv := TensorH1ComplToTensorL2 q 1 0
    let _js := scalarH1ToL2 q
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let _jsU := scalarH1ToL2 qU
    let Ls := scalarOpenL2Isometry q U
    let _ev := vectorMetricFamilyEnergy q g hbRev hARev
    let _smass := scalarL2MetricFamilyMass q g hbRev
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let _mv := vectorMetricFamilyMass q g hbRev hARev
    let _fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let _ms := scalarMetricFamilyMass q g hbRev
    let _es := scalarMetricFamilyEnergy q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∃ Lv : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q,
      ∃ Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
        ∃ Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
          ∃ PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
            ∃ QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
              ∃ Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
                ∃ Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                    timeL2 (TensorH1Compl q 0 0) T,
                  ∃ PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
                    ∃ QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                        timeL2 (TensorH1Compl qU 0 0) T,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          Lv (compactTangentTensorEquiv qU X) = (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) ∧
      (∀ z, jv (Jv z) = Lv (jvU z)) ∧
    vectorPacket S hT hb hA hR U Pv Qv ∧
    smallVectorPacket S hT hb hA hR U Lv PvU QvU ∧
    scalarPacket S hT hb hA hR U Ps Qs PsU QsU ∧
    ∃ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) ∧
    ∀ (uv : TensorL2 1 0 q) (uvU : TensorL2 1 0 qU)
      (us : Lp ℝ 2 (riemannianVolumeMeasure I M q))
      (usU : Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, N tc uv x ≤ us x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ usU x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, Ls usU x ≤ us x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N tc (uv - Lv uvU) x ≤ (us - Ls usU) x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N (σ t) (Ft t ((Pv uv) t - Lv ((PvU uvU) t))) x ≤
          ((Ps us) t - Ls ((PsU usU) t)) x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        N (σ t) (Ft t ((Pv uv) t - Lv ((PvU uvU) t))) x ≤
          ((Ps us) t - Ls ((PsU usU) t)) x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (Qv uv r - Jv (QvU uvU r)))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
              (Qs us r - Js (QsU usU r))) x)

private lemma native_compared_nested_contract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (U : TopologicalSpace.Opens M) :
    comparedNestedStatement S hT hb hA hR U := by
  unfold comparedNestedStatement
  apply exists_native_compared_nested_evolutions (E := E) (I := I) (M := M) (D := D)
    S hS hT hKR hKD hb hA hR hSc U

omit [I.Boundaryless] in
private lemma extension_eq
    (q : SmoothRiemannianMetric I M) (W : TopologicalSpace.Opens M)
    [SigmaCompactSpace W]
    (A B : TensorL2 1 0 (q.restrictOpen W) →ₗᵢ[ℝ] TensorL2 1 0 q)
    (hA : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField W X.val x) ∧
        A (compactTangentTensorEquiv (q.restrictOpen W) X) =
          (compactTangentTensorEquiv q Y : TensorL2 1 0 q))
    (hB : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField W X.val x) ∧
        B (compactTangentTensorEquiv (q.restrictOpen W) X) =
          (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) : A = B := by
  apply LinearIsometry.ext
  have he : (A : TensorL2 1 0 (q.restrictOpen W) → TensorL2 1 0 q) = B :=
    (denseRange_compactTangentTensorL2 (q.restrictOpen W)).equalizer
      A.continuous B.continuous (by
        funext X
        obtain ⟨Y, hY, hAY⟩ := hA X
        obtain ⟨Z, hZ, hBZ⟩ := hB X
        have hy : Y = Z := by
          apply Subtype.ext
          apply ContMDiffSection.ext
          intro x
          exact (hY x).trans (hZ x).symm
        exact hAY.trans (by simpa only [hy, Function.comp_apply] using hBZ.symm))
  intro u
  exact congrFun he u

private lemma nested_initial_data
    (q : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qU := q.restrictOpen U
    let qW := qU.restrictOpen W
    let MU := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
    let MW := (exists_unique_native_nested_weighted_source q hVU Z hZ hunit).choose
    let RU := (exists_unique_scalar_open_L2_restriction q U).choose
    let RW := (exists_unique_scalar_open_L2_restriction qU W).choose
    let Ls := scalarOpenL2Isometry qU W
    ∀ (Lv : TensorL2 1 0 qW →ₗᵢ[ℝ] TensorL2 1 0 qU),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := U),
          (∀ x : U, Y.val x = extendOpenTangentField W X.val x) ∧
          Lv (compactTangentTensorEquiv qW X) =
            (compactTangentTensorEquiv qU Y : TensorL2 1 0 qU)) →
    ∀ (N : TensorL2 1 0 qU → Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
      LipschitzWith 1 N →
      (∀ a : SmoothCcTensor qU 1 0,
        N (a : TensorL2 1 0 qU) =ᵐ[riemannianVolumeMeasure I U qU]
          (fun x => Real.sqrt (qU.inner x (reconstructVectorField qU a x)
            (reconstructVectorField qU a x)))) →
    ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (MU (RU k)) x ≤ RU k x) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I W qW, 0 ≤ RW (RU k) x) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, Ls (RW (RU k)) x ≤ RU k x) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU,
        N (MU (RU k) - Lv (MW (RW (RU k)))) x ≤ (RU k - Ls (RW (RU k))) x) := by
  intro _σU _σV W _σW qU qW MU MW RU RW Ls Lv hLv N hN hNc k hk
  have hRU := (exists_unique_scalar_open_L2_restriction q U).choose_spec.1
  have hkU := (hRU.2.2.2.2.2 k hk).1
  have hRW := (exists_unique_scalar_open_L2_restriction qU W).choose_spec.1
  have hr := hRW.2.2.2.2.2 (RU k) hkU
  have sourceU := exists_unique_native_source_open_extension q U Z hZ hunit
  have hMU := sourceU.choose_spec.1.2.choose_spec.1.1
  have hb := hMU.2.2 N hN hNc
  have nested := exists_unique_native_nested_weighted_source q hVU Z hZ hunit
  have hMW := nested.choose_spec.1
  let LW := (exists_unique_native_vector_open_extension qU W).choose
  have hLW := (exists_unique_native_vector_open_extension qU W).choose_spec.1.1
  have heq : Lv = LW := extension_eq qU W Lv LW hLv hLW
  have hext (u : Lp ℝ 2 (riemannianVolumeMeasure I W qW)) :
      Lv (MW u) = MU (Ls u) := by
    rw [heq]
    exact hMW.2.2.1 u
  have hle : ∀ᵐ x ∂riemannianVolumeMeasure I U qU, Ls (RW (RU k)) x ≤ RU k x :=
    hr.2.mono (fun _ hx => hx.2)
  refine ⟨?_, hr.1, hle, ?_⟩
  · have hu : ∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (MU (RU k)) x ≤ |RU k x| :=
      hb.1 (RU k)
    filter_upwards [hu, hkU] with x hx hn
    exact hx.trans_eq (abs_of_nonneg hn)
  · have hd := hb.2.2 (RU k) (Ls (RW (RU k))) hle
    filter_upwards [hd, Lp.coeFn_sub (RU k) (Ls (RW (RU k)))] with x hx hs
    rw [hext, hs, Pi.sub_apply]
    exact hx

private def nativeNestedSource
    (q : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1) :=
  (exists_unique_native_nested_weighted_source q hVU Z hZ hunit).choose

private lemma compare_original_sources
    (q : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qU := q.restrictOpen U
    let qW := qU.restrictOpen W
    let MU := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
    let MW := nativeNestedSource q hVU Z hZ hunit
    let RU := (exists_unique_scalar_open_L2_restriction q U).choose
    let RW := (exists_unique_scalar_open_L2_restriction qU W).choose
    let Ls := scalarOpenL2Isometry qU W
    ∀ (Lv : TensorL2 1 0 qW →ₗᵢ[ℝ] TensorL2 1 0 qU),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := U),
          (∀ x : U, Y.val x = extendOpenTangentField W X.val x) ∧
          Lv (compactTangentTensorEquiv qW X) =
            (compactTangentTensorEquiv qU Y : TensorL2 1 0 qU)) →
    ∀ (N : TensorL2 1 0 qU → Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
      LipschitzWith 1 N →
      (∀ a : SmoothCcTensor qU 1 0,
        N (a : TensorL2 1 0 qU) =ᵐ[riemannianVolumeMeasure I U qU]
          (fun x => Real.sqrt (qU.inner x (reconstructVectorField qU a x)
            (reconstructVectorField qU a x)))) →
    ∀ (Result : TensorL2 1 0 qU → TensorL2 1 0 qW →
        Lp ℝ 2 (riemannianVolumeMeasure I U qU) →
        Lp ℝ 2 (riemannianVolumeMeasure I W qW) → Prop),
      (∀ u v a b,
        (∀ᵐ x ∂riemannianVolumeMeasure I U qU, N u x ≤ a x) →
        (∀ᵐ x ∂riemannianVolumeMeasure I W qW, 0 ≤ b x) →
        (∀ᵐ x ∂riemannianVolumeMeasure I U qU, Ls b x ≤ a x) →
        (∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (u - Lv v) x ≤ (a - Ls b) x) →
        Result u v a b) →
    ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
      Result (MU (RU k)) (MW (RW (RU k))) (RU k) (RW (RU k)) := by
  intro _σU _σV W _σW qU qW MU MW RU RW Ls Lv hLv N hN hNc Result hcompare k hk
  have hi := nested_initial_data q hVU Z hZ hunit Lv hLv N hN hNc k hk
  exact hcompare (MU (RU k)) (MW (RW (RU k))) (RU k) (RW (RU k))
    hi.1 hi.2.1 hi.2.2.1 hi.2.2.2

private def evolutionComparison
    (S : SolutionOn (I := I) (M := M) D) {c T C B : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (_hVU : V ≤ U) :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let SU := solutionOnRestrictOpen S U
    fun (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set U) (SU.family.metric c) (SU.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (SU.family.metric c) (SU.family.metric t) B) =>
    let qU := SU.family.metric c
    let qW := qU.restrictOpen W
    let K := Icc (c - T) c
    let gf := SU.family.metric
    let g := fun t => SU.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let Ls := scalarOpenL2Isometry qU W
    let Jv := vectorOpenH1Isometry qU W
    let Js := scalarOpenH1Isometry qU W
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv qU (g t) (hbRev t t.property)
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    fun (Lv : TensorL2 1 0 qW →ₗᵢ[ℝ] TensorL2 1 0 qU) =>
      fun (Pv : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU)) =>
        fun (Qv : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T) =>
          fun (PvW : TensorL2 1 0 qW →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qW)) =>
            fun (QvW : TensorL2 1 0 qW →L[ℝ] timeL2 (TensorH1Compl qW 1 0) T) =>
              fun (Ps : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU))) =>
                fun (Qs : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                    timeL2 (TensorH1Compl qU 0 0) T) =>
                  fun (PsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ]
                      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW))) =>
                    fun (QsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ]
                        timeL2 (TensorH1Compl qW 0 0) T) =>
    fun (N : ∀ t : K, TensorL2 1 0 (gf t) →
      Lp ℝ 2 (riemannianVolumeMeasure I U (gf t))) =>
    fun (uv : TensorL2 1 0 qU) (uvW : TensorL2 1 0 qW)
      (us : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
      (usW : Lp ℝ 2 (riemannianVolumeMeasure I W qW)) =>
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
        N (σ t) (Ft t ((Pv uv) t - Lv ((PvW uvW) t))) x ≤
          ((Ps us) t - Ls ((PsW usW) t)) x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
        N (σ t) (Ft t ((Pv uv) t - Lv ((PvW uvW) t))) x ≤
          ((Ps us) t - Ls ((PsW usW) t)) x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv qU (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (Qv uv r - Jv (QvW uvW r)))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv qU (g (pt r)) (hbRev (pt r) (pt r).property)
              (Qs us r - Js (QsW usW r))) x)

private def commonSourceResult
    (S : SolutionOn (I := I) (M := M) D) {c T C B : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let SU := solutionOnRestrictOpen S U
    fun (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set U) (SU.family.metric c) (SU.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (SU.family.metric c) (SU.family.metric t) B) =>
    let qU := SU.family.metric c
    let qW := qU.restrictOpen W
    let K := Icc (c - T) c
    let gf := SU.family.metric
    fun (Lv : TensorL2 1 0 qW →ₗᵢ[ℝ] TensorL2 1 0 qU) =>
      fun (Pv : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU)) =>
        fun (Qv : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T) =>
          fun (PvW : TensorL2 1 0 qW →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qW)) =>
            fun (QvW : TensorL2 1 0 qW →L[ℝ] timeL2 (TensorH1Compl qW 1 0) T) =>
              fun (Ps : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU))) =>
                fun (Qs : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                    timeL2 (TensorH1Compl qU 0 0) T) =>
                  fun (PsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ]
                      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW))) =>
                    fun (QsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ]
                        timeL2 (TensorH1Compl qW 0 0) T) =>
    fun (N : ∀ t : K, TensorL2 1 0 (gf t) →
      Lp ℝ 2 (riemannianVolumeMeasure I U (gf t))) =>
    ∀ (Z : ∀ x : M, TangentSpace I x)
      (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c),
        (S.family.metric c).inner x (Z x) (Z x) ≤ 1),
    let MU := (exists_unique_native_source_open_extension
      (S.family.metric c) U Z hZ hunit).choose_spec.1.2.choose
    let MW := nativeNestedSource (S.family.metric c) hVU Z hZ hunit
    let RU := (exists_unique_scalar_open_L2_restriction (S.family.metric c) U).choose
    let RW := (exists_unique_scalar_open_L2_restriction qU W).choose
    ∀ k : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c), 0 ≤ k x) →
      evolutionComparison S hT hVU hb hA Lv Pv Qv PvW QvW Ps Qs PsW QsW N
        (MU (RU k)) (MW (RW (RU k))) (RU k) (RW (RU k))

private def factoredComparisonContract
    (S : SolutionOn (I := I) (M := M) D) {c T C B : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let SU := solutionOnRestrictOpen S U
    ∀ (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set U) (SU.family.metric c) (SU.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (SU.family.metric c) (SU.family.metric t) B),
    let qU := SU.family.metric c
    let qW := qU.restrictOpen W
    let K := Icc (c - T) c
    let gf := SU.family.metric
    let Ls := scalarOpenL2Isometry qU W
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∀ Lv : TensorL2 1 0 qW →ₗᵢ[ℝ] TensorL2 1 0 qU,
      ∀ Pv : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
        ∀ Qv : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
          ∀ PvW : TensorL2 1 0 qW →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qW),
            ∀ QvW : TensorL2 1 0 qW →L[ℝ] timeL2 (TensorH1Compl qW 1 0) T,
              ∀ Ps : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
                ∀ Qs : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                    timeL2 (TensorH1Compl qU 0 0) T,
                  ∀ PsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ]
                      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW)),
                    ∀ QsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ]
                        timeL2 (TensorH1Compl qW 0 0) T,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := U),
          (∀ x : U, Y.val x = extendOpenTangentField W X.val x) ∧
          Lv (compactTangentTensorEquiv qW X) = (compactTangentTensorEquiv qU Y : TensorL2 1 0 qU))
            →
    ∀ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I U (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I U (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) →
    (∀ (uv : TensorL2 1 0 qU) (uvW : TensorL2 1 0 qW)
      (us : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
      (usW : Lp ℝ 2 (riemannianVolumeMeasure I W qW)),
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, N tc uv x ≤ us x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I W qW, 0 ≤ usW x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, Ls usW x ≤ us x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU,
        N tc (uv - Lv uvW) x ≤ (us - Ls usW) x) →
      evolutionComparison S hT hVU hb hA Lv Pv Qv PvW QvW Ps Qs PsW QsW N uv uvW us usW) →
    commonSourceResult S hT hVU hb hA Lv Pv Qv PvW QvW Ps Qs PsW QsW N

private lemma common_source_comparison
    (S : SolutionOn (I := I) (M := M) D) {c T C B : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    factoredComparisonContract (c := c) (C := C) (B := B) S hT hVU := by
  unfold factoredComparisonContract
  intro _σU _σV W _σW SU hb hA qU qW K gf Ls tc
    Lv Pv Qv PvW QvW Ps Qs PsW QsW hLv N hN hcompare
  unfold commonSourceResult
  intro Z hZ hunit MU MW RU RW k hk
  exact compare_original_sources (S.family.metric c) hVU Z hZ hunit
    Lv hLv (N tc) (hN tc).1 (hN tc).2
    (evolutionComparison S hT hVU hb hA Lv Pv Qv PvW QvW Ps Qs PsW QsW N)
    hcompare k hk

private def factoredSourceContract
    (S : SolutionOn (I := I) (M := M) D) {c T C B KR : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let SU := solutionOnRestrictOpen S U
    ∀ (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set U) (SU.family.metric c) (SU.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (SU.family.metric c) (SU.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (SU.family.metric t) x v v| ≤ KR * (SU.family.metric t).inner x v v)
    (_hSc : ∀ t ∈ Icc (c - T) c, ∀ x : U,
      |metricScalarAt (SU.family.metric t) x| ≤ KR),
    let qU := SU.family.metric c
    let qW := qU.restrictOpen W
    let K := Icc (c - T) c
    let gf := SU.family.metric
    let jv := TensorH1ComplToTensorL2 qU 1 0
    let jvW := TensorH1ComplToTensorL2 qW 1 0
    let Ls := scalarOpenL2Isometry qU W
    let Jv := vectorOpenH1Isometry qU W
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∃ Lv : TensorL2 1 0 qW →ₗᵢ[ℝ] TensorL2 1 0 qU,
      ∃ Pv : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
        ∃ Qv : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
          ∃ PvW : TensorL2 1 0 qW →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qW),
            ∃ QvW : TensorL2 1 0 qW →L[ℝ] timeL2 (TensorH1Compl qW 1 0) T,
              ∃ Ps : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
                ∃ Qs : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                    timeL2 (TensorH1Compl qU 0 0) T,
                  ∃ PsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ]
                      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I W qW)),
                    ∃ QsW : Lp ℝ 2 (riemannianVolumeMeasure I W qW) →L[ℝ]
                        timeL2 (TensorH1Compl qW 0 0) T,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := U),
          (∀ x : U, Y.val x = extendOpenTangentField W X.val x) ∧
          Lv (compactTangentTensorEquiv qW X) = (compactTangentTensorEquiv qU Y : TensorL2 1 0 qU))
            ∧
      (∀ z, jv (Jv z) = Lv (jvW z)) ∧
    vectorPacket SU hT hb hA hR W Pv Qv ∧
    smallVectorPacket SU hT hb hA hR W Lv PvW QvW ∧
    scalarPacket SU hT hb hA hR W Ps Qs PsW QsW ∧
    ∃ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I U (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I U (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) ∧
    (∀ (uv : TensorL2 1 0 qU) (uvW : TensorL2 1 0 qW)
      (us : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
      (usW : Lp ℝ 2 (riemannianVolumeMeasure I W qW)),
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, N tc uv x ≤ us x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I W qW, 0 ≤ usW x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, Ls usW x ≤ us x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU,
        N tc (uv - Lv uvW) x ≤ (us - Ls usW) x) →
      evolutionComparison S hT hVU hb hA Lv Pv Qv PvW QvW Ps Qs PsW QsW N uv uvW us usW) ∧
    commonSourceResult S hT hVU hb hA Lv Pv Qv PvW QvW Ps Qs PsW QsW N

private lemma source_contract_eq
    (S : SolutionOn (I := I) (M := M) D) {c T C B KR : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedSourceEvolutionContract (c := c) (C := C) (B := B) (KR := KR) S hT hVU =
      factoredSourceContract (c := c) (C := C) (B := B) (KR := KR) S hT hVU := rfl

private lemma build_factored_source
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    factoredSourceContract (c := c) (C := C) (B := B) (KR := KR) S hT hVU := by
  unfold factoredSourceContract
  intro _σU _σV W _σW SU hb hA hR hSc
  dsimp only
  have h0 := native_compared_nested_contract (c := c) (T := T) (C := C) (B := B) (KR := KR)
    SU (isSolutionOn_restrictOpen S hS U) hT hKR hKD hb hA hR hSc W
  let Lv := h0.choose
  have h1 := h0.choose_spec
  let Pv := h1.choose
  have h2 := h1.choose_spec
  let Qv := h2.choose
  have h3 := h2.choose_spec
  let PvW := h3.choose
  have h4 := h3.choose_spec
  let QvW := h4.choose
  have h5 := h4.choose_spec
  let Ps := h5.choose
  have h6 := h5.choose_spec
  let Qs := h6.choose
  have h7 := h6.choose_spec
  let PsW := h7.choose
  have h8 := h7.choose_spec
  let QsW := h8.choose
  have h9 := h8.choose_spec
  have hLv := h9.1
  have hcomm := h9.2.1
  have hv := h9.2.2.1
  have hvW := h9.2.2.2.1
  have hs := h9.2.2.2.2.1
  let N := h9.2.2.2.2.2.choose
  have hn := h9.2.2.2.2.2.choose_spec
  have hN := hn.1
  have hcompare := hn.2
  refine ⟨Lv, Pv, Qv, PvW, QvW, Ps, Qs, PsW, QsW, hLv, hcomm, hv, hvW, hs,
    N, hN, hcompare, ?_⟩
  exact @common_source_comparison E _ _ _ H _ I _ M _ _ _ _ _ D
    S c T C B hT U V hVU hb hA
    Lv Pv Qv PvW QvW Ps Qs PsW QsW hLv N hN hcompare

/-- The original measurable weighted source satisfies native nested evolution comparison. -/
theorem exists_native_nested_source_evolution
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedSourceEvolutionContract (c := c) (C := C) (B := B) (KR := KR) S hT hVU := by
  rw [source_contract_eq]
  exact build_factored_source S hS hT hKR hKD hVU

end DifferentialGeometry.PDE.RicciFlow
