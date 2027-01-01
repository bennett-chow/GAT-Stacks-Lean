/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCommonSourceComparison
import RicciFlow.Geometry.Flow.RicciFlow.NativeEvolutionUniqueness
import RicciFlow.Analysis.Sobolev.NativeSourceOpenExtension
import RicciFlow.Analysis.Integration.L2.ScalarOpenRestriction

/-! # One ambient evolution family for all smaller open domains -/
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

private def commonEvolutionStatement : Prop := ∀
    (S : SolutionOn (I := I) (M := M) D) (_ : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (_ : 0 ≤ KR)
    (_ : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (_ : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (U : TopologicalSpace.Opens M),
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
    (∀ (uv : TensorL2 1 0 q) (uvU : TensorL2 1 0 qU)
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
              (Qs us r - Js (QsU usU r))) x)) ∧
    ∀ (Z : ∀ x : M, TangentSpace I x)
      (_hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (_hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
    let ZU : ∀ x : U, TangentSpace I x := fun x => Z (x : M)
    ∃! R : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)),
      ((∀ k, (R k : U → ℝ) =ᵐ[riemannianVolumeMeasure I U (q.restrictOpen U)]
        (fun x : U => k (x : M))) ∧
      ‖R‖ ≤ 1 ∧
      R = (scalarOpenL2Isometry q U).toContinuousLinearMap.adjoint ∧
      (∀ v, R (scalarOpenL2Isometry q U v) = v) ∧
      (∀ k, (scalarOpenL2Isometry q U (R k) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M q]
        (U : Set M).indicator (k : M → ℝ)) ∧
      ∀ k, (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
        (∀ᵐ x ∂riemannianVolumeMeasure I U (q.restrictOpen U), 0 ≤ R k x) ∧
        (∀ᵐ x ∂riemannianVolumeMeasure I M q,
          0 ≤ scalarOpenL2Isometry q U (R k) x ∧ scalarOpenL2Isometry q U (R k) x ≤ k x)) ∧
    (∃! W : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] TensorL2 1 0 q,
      ((∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := M)),
        Integrable (fun x => k x * q.inner x (Z x) (V.val x))
          (riemannianVolumeMeasure I M q) ∧
        ⟪W k, (compactTangentTensorEquiv q V : TensorL2 1 0 q)⟫_ℝ =
          ∫ x, k x * q.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M q) ∧
      ‖W‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor q 1 0,
          N (S : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
            (fun x => Real.sqrt (q.inner x (reconstructVectorField q S x)
              (reconstructVectorField q S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
          N (W k - W l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I M q, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k - W l) x ≤ k x - l x)) ∧
    (∃! WU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] TensorL2 1 0 qU,
      ((∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := U)),
        Integrable (fun x => k x * qU.inner x (ZU x) (V.val x))
          (riemannianVolumeMeasure I U qU) ∧
        ⟪WU k, (compactTangentTensorEquiv qU V : TensorL2 1 0 qU)⟫_ℝ =
          ∫ x, k x * qU.inner x (ZU x) (V.val x) ∂riemannianVolumeMeasure I U qU) ∧
      ‖WU‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 qU → Lp ℝ 2 (riemannianVolumeMeasure I U qU),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor qU 1 0,
          N (S : TensorL2 1 0 qU) =ᵐ[riemannianVolumeMeasure I U qU]
            (fun x => Real.sqrt (qU.inner x (reconstructVectorField qU S x)
              (reconstructVectorField qU S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (WU k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
          N (WU k - WU l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I U qU, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (WU k - WU l) x ≤ k x - l x)) ∧
(∀ (L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
      ∀ k : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
        L (WU k) = W (scalarOpenL2Isometry q U k)) ∧
(∀ (L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
      ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
        (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
        ∀ N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q),
          LipschitzWith 1 N →
          (∀ S : SmoothCcTensor q 1 0,
            N (S : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
              (fun x => Real.sqrt (q.inner x (reconstructVectorField q S x)
                (reconstructVectorField q S x)))) →
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k) x ≤ k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ R k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, scalarOpenL2Isometry q U (R k) x ≤ k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I M q,
            N (W k - L (WU (R k))) x ≤ (k - scalarOpenL2Isometry q U (R k)) x)) ∧
    ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N (σ t) (Ft t ((Pv (W k)) t - Lv ((PvU (WU (R k))) t))) x ≤
          ((Ps k) t - Ls ((PsU (R k)) t)) x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        N (σ t) (Ft t ((Pv (W k)) t - Lv ((PvU (WU (R k))) t))) x ≤
          ((Ps k) t - Ls ((PsU (R k)) t)) x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (Qv (W k) r - Jv (QvU (WU (R k)) r)))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
              (Qs k r - Js (QsU (R k) r))) x)))

private lemma common_data : commonEvolutionStatement (I := I) (M := M) (D := D) := by
  intro S hS c T C B KR hT hKR hKD hb hA hR hSc U
  exact exists_native_common_source_comparison S hS hT hKR hKD hb hA hR hSc U

private lemma ambient_vector_unique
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
    (U V : TopologicalSpace.Opens M)
    (P₁ P₂ : TensorL2 1 0 (S.family.metric c) →L[ℝ]
      C(Icc (0 : ℝ) T, TensorL2 1 0 (S.family.metric c)))
    (Q₁ Q₂ : TensorL2 1 0 (S.family.metric c) →L[ℝ]
      timeL2 (TensorH1Compl (S.family.metric c) 1 0) T)
    (h₁ : vectorPacket S hT hb hA hR U P₁ Q₁)
    (h₂ : vectorPacket S hT hb hA hR V P₂ Q₂) : P₁ = P₂ ∧ Q₁ = Q₂ := by
  let rev (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : c - t ∈ Icc (c - T) c :=
    ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  apply native_vector_evolution_operators_unique S hS hT hKR hKR
    (fun t ht => hKD (rev t ht)) (fun t ht => hb (c - t) (rev t ht))
    (fun t ht => hA (c - t) (rev t ht)) (fun t ht => hR (c - t) (rev t ht))
    (fun t ht => hSc (c - t) (rev t ht)) P₁ P₂ Q₁ Q₂
  · intro u
    obtain ⟨_A, _hA, hw⟩ := h₁
    obtain ⟨_hbound, p, hm, hd, hi, ha, ht, _⟩ := hw u
    exact ⟨p, hm, hd, hi, ha, ht⟩
  · intro u
    obtain ⟨_A, _hA, hw⟩ := h₂
    obtain ⟨_hbound, p, hm, hd, hi, ha, ht, _⟩ := hw u
    exact ⟨p, hm, hd, hi, ha, ht⟩

private lemma ambient_scalar_unique
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR) :
    let q := S.family.metric c
    ∀ (U V : TopologicalSpace.Opens M),
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    ∀ (P₁ P₂ : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
      (Q₁ Q₂ : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        timeL2 (TensorH1Compl q 0 0) T)
      (PU : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U))))
      (QU : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)) →L[ℝ]
        timeL2 (TensorH1Compl (q.restrictOpen U) 0 0) T)
      (PV : Lp ℝ 2 (riemannianVolumeMeasure I V (q.restrictOpen V)) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I V (q.restrictOpen V))))
      (QV : Lp ℝ 2 (riemannianVolumeMeasure I V (q.restrictOpen V)) →L[ℝ]
        timeL2 (TensorH1Compl (q.restrictOpen V) 0 0) T),
      scalarPacket S hT hb hA hR U P₁ Q₁ PU QU →
      scalarPacket S hT hb hA hR V P₂ Q₂ PV QV → P₁ = P₂ ∧ Q₁ = Q₂ := by
  intro q U V _σU _σV P₁ P₂ Q₁ Q₂ PU QU PV QV h₁ h₂
  let rev (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : c - t ∈ Icc (c - T) c :=
    ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  apply native_scalar_evolution_operators_unique S hS hT hKR
    (fun t ht => hKD (rev t ht)) (fun t ht => hb (c - t) (rev t ht))
    (fun t ht => hSc (c - t) (rev t ht)) P₁ P₂ Q₁ Q₂
  · intro u
    obtain ⟨_A, _hA, hw⟩ := h₁.1
    obtain ⟨_hbound, p, hm, hd, hi, ha, ht, _⟩ := hw u
    exact ⟨p, hm, hd, hi, ha, ht⟩
  · intro u
    obtain ⟨_A, _hA, hw⟩ := h₂.1
    obtain ⟨_hbound, p, hm, hd, hi, ha, ht, _⟩ := hw u
    exact ⟨p, hm, hd, hi, ha, ht⟩

private def commonAmbientStatement : Prop := ∀
    (S : SolutionOn (I := I) (M := M) D) (_ : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (_ : 0 ≤ KR)
    (_ : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (_ : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR),
    let q := S.family.metric c
    let K := Icc (c - T) c
    let gf := S.family.metric
    ∃ Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
    ∃ Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
    ∃ Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
    ∃ Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                    timeL2 (TensorH1Compl q 0 0) T,
    ∃ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
    ∀ U : TopologicalSpace.Opens M,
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
    ∃ PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
    ∃ QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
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
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) ∧
    (∀ (uv : TensorL2 1 0 q) (uvU : TensorL2 1 0 qU)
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
              (Qs us r - Js (QsU usU r))) x)) ∧
    ∀ (Z : ∀ x : M, TangentSpace I x)
      (_hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (_hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
    let ZU : ∀ x : U, TangentSpace I x := fun x => Z (x : M)
    ∃! R : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)),
      ((∀ k, (R k : U → ℝ) =ᵐ[riemannianVolumeMeasure I U (q.restrictOpen U)]
        (fun x : U => k (x : M))) ∧
      ‖R‖ ≤ 1 ∧
      R = (scalarOpenL2Isometry q U).toContinuousLinearMap.adjoint ∧
      (∀ v, R (scalarOpenL2Isometry q U v) = v) ∧
      (∀ k, (scalarOpenL2Isometry q U (R k) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M q]
        (U : Set M).indicator (k : M → ℝ)) ∧
      ∀ k, (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
        (∀ᵐ x ∂riemannianVolumeMeasure I U (q.restrictOpen U), 0 ≤ R k x) ∧
        (∀ᵐ x ∂riemannianVolumeMeasure I M q,
          0 ≤ scalarOpenL2Isometry q U (R k) x ∧ scalarOpenL2Isometry q U (R k) x ≤ k x)) ∧
    (∃! W : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] TensorL2 1 0 q,
      ((∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := M)),
        Integrable (fun x => k x * q.inner x (Z x) (V.val x))
          (riemannianVolumeMeasure I M q) ∧
        ⟪W k, (compactTangentTensorEquiv q V : TensorL2 1 0 q)⟫_ℝ =
          ∫ x, k x * q.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M q) ∧
      ‖W‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor q 1 0,
          N (S : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
            (fun x => Real.sqrt (q.inner x (reconstructVectorField q S x)
              (reconstructVectorField q S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
          N (W k - W l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I M q, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k - W l) x ≤ k x - l x)) ∧
    (∃! WU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] TensorL2 1 0 qU,
      ((∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := U)),
        Integrable (fun x => k x * qU.inner x (ZU x) (V.val x))
          (riemannianVolumeMeasure I U qU) ∧
        ⟪WU k, (compactTangentTensorEquiv qU V : TensorL2 1 0 qU)⟫_ℝ =
          ∫ x, k x * qU.inner x (ZU x) (V.val x) ∂riemannianVolumeMeasure I U qU) ∧
      ‖WU‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 qU → Lp ℝ 2 (riemannianVolumeMeasure I U qU),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor qU 1 0,
          N (S : TensorL2 1 0 qU) =ᵐ[riemannianVolumeMeasure I U qU]
            (fun x => Real.sqrt (qU.inner x (reconstructVectorField qU S x)
              (reconstructVectorField qU S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (WU k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
          N (WU k - WU l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I U qU, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (WU k - WU l) x ≤ k x - l x)) ∧
(∀ (L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
      ∀ k : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
        L (WU k) = W (scalarOpenL2Isometry q U k)) ∧
(∀ (L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
      ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
        (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
        ∀ N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q),
          LipschitzWith 1 N →
          (∀ S : SmoothCcTensor q 1 0,
            N (S : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
              (fun x => Real.sqrt (q.inner x (reconstructVectorField q S x)
                (reconstructVectorField q S x)))) →
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k) x ≤ k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ R k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, scalarOpenL2Isometry q U (R k) x ≤ k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I M q,
            N (W k - L (WU (R k))) x ≤ (k - scalarOpenL2Isometry q U (R k)) x)) ∧
    ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N (σ t) (Ft t ((Pv (W k)) t - Lv ((PvU (WU (R k))) t))) x ≤
          ((Ps k) t - Ls ((PsU (R k)) t)) x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        N (σ t) (Ft t ((Pv (W k)) t - Lv ((PvU (WU (R k))) t))) x ≤
          ((Ps k) t - Ls ((PsU (R k)) t)) x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (Qv (W k) r - Jv (QvU (WU (R k)) r)))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
              (Qs k r - Js (QsU (R k) r))) x)))
private def domainPacket {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    :=
    let q := S.family.metric c
    let K := Icc (c - T) c
    let gf := S.family.metric
    fun
    (Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q))
    (Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T)
    (Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
    (Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                    timeL2 (TensorH1Compl q 0 0) T)
    (N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)))
    (U : TopologicalSpace.Opens M) =>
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
    ∃ PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
    ∃ QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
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
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) ∧
    (∀ (uv : TensorL2 1 0 q) (uvU : TensorL2 1 0 qU)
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
              (Qs us r - Js (QsU usU r))) x)) ∧
    ∀ (Z : ∀ x : M, TangentSpace I x)
      (_hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (_hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
    let ZU : ∀ x : U, TangentSpace I x := fun x => Z (x : M)
    ∃! R : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)),
      ((∀ k, (R k : U → ℝ) =ᵐ[riemannianVolumeMeasure I U (q.restrictOpen U)]
        (fun x : U => k (x : M))) ∧
      ‖R‖ ≤ 1 ∧
      R = (scalarOpenL2Isometry q U).toContinuousLinearMap.adjoint ∧
      (∀ v, R (scalarOpenL2Isometry q U v) = v) ∧
      (∀ k, (scalarOpenL2Isometry q U (R k) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M q]
        (U : Set M).indicator (k : M → ℝ)) ∧
      ∀ k, (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
        (∀ᵐ x ∂riemannianVolumeMeasure I U (q.restrictOpen U), 0 ≤ R k x) ∧
        (∀ᵐ x ∂riemannianVolumeMeasure I M q,
          0 ≤ scalarOpenL2Isometry q U (R k) x ∧ scalarOpenL2Isometry q U (R k) x ≤ k x)) ∧
    (∃! W : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] TensorL2 1 0 q,
      ((∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := M)),
        Integrable (fun x => k x * q.inner x (Z x) (V.val x))
          (riemannianVolumeMeasure I M q) ∧
        ⟪W k, (compactTangentTensorEquiv q V : TensorL2 1 0 q)⟫_ℝ =
          ∫ x, k x * q.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M q) ∧
      ‖W‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor q 1 0,
          N (S : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
            (fun x => Real.sqrt (q.inner x (reconstructVectorField q S x)
              (reconstructVectorField q S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
          N (W k - W l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I M q, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k - W l) x ≤ k x - l x)) ∧
    (∃! WU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] TensorL2 1 0 qU,
      ((∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := U)),
        Integrable (fun x => k x * qU.inner x (ZU x) (V.val x))
          (riemannianVolumeMeasure I U qU) ∧
        ⟪WU k, (compactTangentTensorEquiv qU V : TensorL2 1 0 qU)⟫_ℝ =
          ∫ x, k x * qU.inner x (ZU x) (V.val x) ∂riemannianVolumeMeasure I U qU) ∧
      ‖WU‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 qU → Lp ℝ 2 (riemannianVolumeMeasure I U qU),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor qU 1 0,
          N (S : TensorL2 1 0 qU) =ᵐ[riemannianVolumeMeasure I U qU]
            (fun x => Real.sqrt (qU.inner x (reconstructVectorField qU S x)
              (reconstructVectorField qU S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (WU k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
          N (WU k - WU l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I U qU, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (WU k - WU l) x ≤ k x - l x)) ∧
(∀ (L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
      ∀ k : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
        L (WU k) = W (scalarOpenL2Isometry q U k)) ∧
(∀ (L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
      ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
        (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
        ∀ N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q),
          LipschitzWith 1 N →
          (∀ S : SmoothCcTensor q 1 0,
            N (S : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
              (fun x => Real.sqrt (q.inner x (reconstructVectorField q S x)
                (reconstructVectorField q S x)))) →
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k) x ≤ k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ R k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, scalarOpenL2Isometry q U (R k) x ≤ k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I M q,
            N (W k - L (WU (R k))) x ≤ (k - scalarOpenL2Isometry q U (R k)) x)) ∧
    ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N (σ t) (Ft t ((Pv (W k)) t - Lv ((PvU (WU (R k))) t))) x ≤
          ((Ps k) t - Ls ((PsU (R k)) t)) x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        N (σ t) (Ft t ((Pv (W k)) t - Lv ((PvU (WU (R k))) t))) x ≤
          ((Ps k) t - Ls ((PsU (R k)) t)) x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (Qv (W k) r - Jv (QvU (WU (R k)) r)))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
              (Qs k r - Js (QsU (R k) r))) x)))

private def packedAmbientStatement : Prop := ∀
    (S : SolutionOn (I := I) (M := M) D) (_ : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (_ : 0 ≤ KR)
    (_ : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (_ : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR),
    let q := S.family.metric c
    let K := Icc (c - T) c
    let gf := S.family.metric
    ∃ Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
    ∃ Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
    ∃ Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
    ∃ Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                    timeL2 (TensorH1Compl q 0 0) T,
    ∃ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
    ∀ U : TopologicalSpace.Opens M,
      domainPacket S hT hb hA hR Pv Qv Ps Qs N U
private lemma pairwise_exists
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
    let q := S.family.metric c
    let K := Icc (c - T) c
    let gf := S.family.metric
    ∃ Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
    ∃ Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
    ∃ Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
    ∃ Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                    timeL2 (TensorH1Compl q 0 0) T,
    ∃ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
    domainPacket S hT hb hA hR Pv Qv Ps Qs N U := by
  intro q K gf
  obtain ⟨Lv, Pv, Qv, PvU, QvU, Ps, Qs, PsU, QsU, hLv, hcomm,
    hv, hvU, hs, N, hN, hcompare, hsource⟩ :=
    common_data S hS hT hKR hKD hb hA hR hSc U
  exact ⟨Pv, Qv, Ps, Qs, N, Lv, PvU, QvU, PsU, QsU, hLv, hcomm,
    hv, hvU, hs, hN, hcompare, hsource⟩

private lemma ambient_unique_from_packets
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR) :
    let q := S.family.metric c
    let K := Icc (c - T) c
    let gf := S.family.metric
    ∀ (U V : TopologicalSpace.Opens M)
    (Pv Pv' : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q))
    (Qv Qv' : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T)
    (Ps Ps' : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
    (Qs Qs' : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                    timeL2 (TensorH1Compl q 0 0) T)
    (N N' : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)))
    (_h₁ : domainPacket S hT hb hA hR Pv Qv Ps Qs N U)
    (_h₂ : domainPacket S hT hb hA hR Pv' Qv' Ps' Qs' N' V),
      Pv = Pv' ∧ Qv = Qv' ∧ Ps = Ps' ∧ Qs = Qs' ∧ N = N' := by
  intro q K gf U V Pv Pv' Qv Qv' Ps Ps' Qs Qs' N N' h₁ h₂
  obtain ⟨_L₁, _PvU, _QvU, PsU, QsU, _hL₁, _hc₁, hv, _hvU, hs, hN, _⟩ := h₁
  obtain ⟨_L₂, _PvV, _QvV, PsV, QsV, _hL₂, _hc₂, hv', _hvV, hs', hN', _⟩ := h₂
  obtain ⟨hpv, hqv⟩ := ambient_vector_unique S hS hT hKR hKD hb hA hR hSc
    U V Pv Pv' Qv Qv' hv hv'
  obtain ⟨hps, hqs⟩ := ambient_scalar_unique S hS hT hKR hKD hb hA hR hSc
    U V Ps Ps' Qs Qs' PsU QsU PsV QsV hs hs'
  refine ⟨hpv, hqv, hps, hqs, ?_⟩
  funext t
  apply SmoothCcTensor.denseRange_toL2.equalizer (hN t).1.continuous (hN' t).1.continuous
  funext a
  exact Lp.ext (((hN t).2 a).trans ((hN' t).2 a).symm)

private lemma construct_packed : packedAmbientStatement (I := I) (M := M) (D := D) := by
  intro S hS c T C B KR hT hKR hKD hb hA hR hSc q K gf
  obtain ⟨Pv, Qv, Ps, Qs, N, hp⟩ :=
    pairwise_exists S hS hT hKR hKD hb hA hR hSc ⊥
  refine ⟨Pv, Qv, Ps, Qs, N, fun U => ?_⟩
  obtain ⟨Pv', Qv', Ps', Qs', N', hp'⟩ :=
    pairwise_exists S hS hT hKR hKD hb hA hR hSc U
  obtain ⟨hPv, hQv, hPs, hQs, hN⟩ :=
    ambient_unique_from_packets S hS hT hKR hKD hb hA hR hSc
      U ⊥ Pv' Pv Qv' Qv Ps' Ps Qs' Qs N' N hp' hp
  subst Pv' Qv' Ps' Qs' N'
  exact hp'

private lemma construct_common_ambient : commonAmbientStatement (I := I) (M := M) (D := D) := by
  simpa only [commonAmbientStatement, packedAmbientStatement, domainPacket] using
    (construct_packed (I := I) (M := M) (D := D))

private def fullCommonAmbientStatement : Prop := ∀
    (S : SolutionOn (I := I) (M := M) D) (_ : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (_ : 0 ≤ KR)
    (_ : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (_ : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR),
    let q := S.family.metric c
    let K := Icc (c - T) c
    let gf := S.family.metric
    ∃ Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
    ∃ Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
    ∃ Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
    ∃ Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                    timeL2 (TensorH1Compl q 0 0) T,
    ∃ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
    ∀ U : TopologicalSpace.Opens M,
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
    let js := scalarH1ToL2 q
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let jsU := scalarH1ToL2 qU
    let Ls := scalarOpenL2Isometry q U
    let ev := vectorMetricFamilyEnergy q g hbRev hARev
    let smass := scalarL2MetricFamilyMass q g hbRev
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let ms := scalarMetricFamilyMass q g hbRev
    let es := scalarMetricFamilyEnergy q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∃ Lv : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q,
    ∃ PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
    ∃ QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
    ∃ PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
    ∃ QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                        timeL2 (TensorH1Compl qU 0 0) T,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          Lv (compactTangentTensorEquiv qU X) = (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) ∧
      (∀ z, jv (Jv z) = Lv (jvU z)) ∧
    (∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 q,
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
              ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ)))) ∧
    (∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 qU,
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
            ‖u‖ ^ 2 * Real.exp (KR * (t : ℝ)))) ∧
    ((∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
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
                (Qs u r)) x)) ∧
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) ∧
    (∀ (uv : TensorL2 1 0 q) (uvU : TensorL2 1 0 qU)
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
              (Qs us r - Js (QsU usU r))) x)) ∧
    ∀ (Z : ∀ x : M, TangentSpace I x)
      (_hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (_hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
    let ZU : ∀ x : U, TangentSpace I x := fun x => Z (x : M)
    ∃! R : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)),
      ((∀ k, (R k : U → ℝ) =ᵐ[riemannianVolumeMeasure I U (q.restrictOpen U)]
        (fun x : U => k (x : M))) ∧
      ‖R‖ ≤ 1 ∧
      R = (scalarOpenL2Isometry q U).toContinuousLinearMap.adjoint ∧
      (∀ v, R (scalarOpenL2Isometry q U v) = v) ∧
      (∀ k, (scalarOpenL2Isometry q U (R k) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M q]
        (U : Set M).indicator (k : M → ℝ)) ∧
      ∀ k, (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
        (∀ᵐ x ∂riemannianVolumeMeasure I U (q.restrictOpen U), 0 ≤ R k x) ∧
        (∀ᵐ x ∂riemannianVolumeMeasure I M q,
          0 ≤ scalarOpenL2Isometry q U (R k) x ∧ scalarOpenL2Isometry q U (R k) x ≤ k x)) ∧
    (∃! W : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] TensorL2 1 0 q,
      ((∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := M)),
        Integrable (fun x => k x * q.inner x (Z x) (V.val x))
          (riemannianVolumeMeasure I M q) ∧
        ⟪W k, (compactTangentTensorEquiv q V : TensorL2 1 0 q)⟫_ℝ =
          ∫ x, k x * q.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M q) ∧
      ‖W‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor q 1 0,
          N (S : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
            (fun x => Real.sqrt (q.inner x (reconstructVectorField q S x)
              (reconstructVectorField q S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
          N (W k - W l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I M q, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k - W l) x ≤ k x - l x)) ∧
    (∃! WU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] TensorL2 1 0 qU,
      ((∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
          (V : compactlySupportedSmoothTangentSections (I := I) (M := U)),
        Integrable (fun x => k x * qU.inner x (ZU x) (V.val x))
          (riemannianVolumeMeasure I U qU) ∧
        ⟪WU k, (compactTangentTensorEquiv qU V : TensorL2 1 0 qU)⟫_ℝ =
          ∫ x, k x * qU.inner x (ZU x) (V.val x) ∂riemannianVolumeMeasure I U qU) ∧
      ‖WU‖ ≤ 1 ∧
      ∀ N : TensorL2 1 0 qU → Lp ℝ 2 (riemannianVolumeMeasure I U qU),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor qU 1 0,
          N (S : TensorL2 1 0 qU) =ᵐ[riemannianVolumeMeasure I U qU]
            (fun x => Real.sqrt (qU.inner x (reconstructVectorField qU S x)
              (reconstructVectorField qU S x)))) →
        (∀ k, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (WU k) x ≤ |k x|) ∧
        (∀ k l, ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
          N (WU k - WU l) x ≤ |k x - l x|) ∧
        (∀ k l, (∀ᵐ x ∂riemannianVolumeMeasure I U qU, l x ≤ k x) →
          ∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (WU k - WU l) x ≤ k x - l x)) ∧
(∀ (L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
      ∀ k : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
        L (WU k) = W (scalarOpenL2Isometry q U k)) ∧
(∀ (L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) =
            (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
      ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
        (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
        ∀ N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q),
          LipschitzWith 1 N →
          (∀ S : SmoothCcTensor q 1 0,
            N (S : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
              (fun x => Real.sqrt (q.inner x (reconstructVectorField q S x)
                (reconstructVectorField q S x)))) →
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, N (W k) x ≤ k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ R k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, scalarOpenL2Isometry q U (R k) x ≤ k x) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I M q,
            N (W k - L (WU (R k))) x ≤ (k - scalarOpenL2Isometry q U (R k)) x)) ∧
    ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ k x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N (σ t) (Ft t ((Pv (W k)) t - Lv ((PvU (WU (R k))) t))) x ≤
          ((Ps k) t - Ls ((PsU (R k)) t)) x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        N (σ t) (Ft t ((Pv (W k)) t - Lv ((PvU (WU (R k))) t))) x ≤
          ((Ps k) t - Ls ((PsU (R k)) t)) x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (Qv (W k) r - Jv (QvU (WU (R k)) r)))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
              (Qs k r - Js (QsU (R k) r))) x)))
private lemma full_common_ambient : fullCommonAmbientStatement (I := I) (M := M) (D := D) := by
  simpa only [commonAmbientStatement, fullCommonAmbientStatement, vectorPacket,
    smallVectorPacket, scalarPacket] using
    (construct_common_ambient (I := I) (M := M) (D := D))

/-- One ambient native vector/scalar evolution family for every smaller open domain.
The complete native proposition is expanded in `fullCommonAmbientStatement`. -/
theorem exists_common_ambient_evolutions :
    fullCommonAmbientStatement (I := I) (M := M) (D := D) := by
  exact full_common_ambient (I := I) (M := M) (D := D)

end DifferentialGeometry.PDE.RicciFlow
