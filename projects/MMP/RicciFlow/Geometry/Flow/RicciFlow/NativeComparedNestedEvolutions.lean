/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeComparison
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedOrderedScalarSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedChainRule
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceDomination
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassUniqueness
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarUniqueness
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport

/-! # Comparison for one common family of native nested evolutions -/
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

open Function
open DifferentialGeometry.Integral.L2.VectorPhysicalNorm
open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
private local instance : CompleteSpace E := inferInstance
private local instance : IsManifold I 1 M := inferInstance
private local instance : IsManifold I 2 M := inferInstance

private local instance : BoundarylessManifold I M := inferInstance
private local instance (U : TopologicalSpace.Opens M) : IsManifold I ∞ U := inferInstance
private local instance (U : TopologicalSpace.Opens M) : IsManifold I 1 U := inferInstance
private local instance (U : TopologicalSpace.Opens M) : T2Space U := inferInstance

private lemma relative_difference_dual
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {T : ℝ}
    (J : X →ₗᵢ[ℝ] Y) (p : timeH1 (Y →L[ℝ] ℝ) T) (r : timeH1 (X →L[ℝ] ℝ) T) :
    ∃ w : timeH1 (Y →L[ℝ] ℝ) T,
      (∀ y, w.initial y = p.initial (J (J.toContinuousLinearMap.adjoint y)) -
        r.initial (J.toContinuousLinearMap.adjoint y)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z, w.toFun t (J z) = p.toFun t (J z) - r.toFun t z) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ z, w.deriv t (J z) = p.deriv t (J z) - r.deriv t z) := by
  let R := J.toContinuousLinearMap.adjoint
  let A := (ContinuousLinearMap.compL ℝ Y Y ℝ).flip (J.toContinuousLinearMap.comp R)
  let B := (ContinuousLinearMap.compL ℝ Y X ℝ).flip R
  obtain ⟨a, ha0, hat, had⟩ := exists_timeH1_comp_clm A p
  obtain ⟨b, hb0, hbt, hbd⟩ := exists_timeH1_comp_clm B r
  have hj (z : X) : R (J z) = z :=
    congrArg (fun L : X →L[ℝ] X => L z) J.adjoint_comp_self
  refine ⟨a + (-1 : ℝ) • b, ?_, ?_, ?_⟩
  · intro y
    rw [timeH1.initial_add, timeH1.initial_smul, ha0, hb0]
    simp [A, B, R, sub_eq_add_neg]
  · intro t ht z
    rw [timeH1.toFun_add _ _ ht, timeH1.toFun_smul _ _ ht, hat t ht, hbt t ht]
    simp [A, B, hj, sub_eq_add_neg, add_comm]
  · have hdadd := Lp.coeFn_add a.deriv ((-1 : ℝ) • b.deriv)
    have hdsmul := Lp.coeFn_smul (-1 : ℝ) b.deriv
    filter_upwards [had, hbd, hdadd, hdsmul] with t hat hbt hadd hsmul
    intro z
    simp only [timeH1.deriv_add, timeH1.deriv_smul, hadd, Pi.add_apply, hsmul, Pi.smul_apply]
    rw [hat, hbt]
    simp [A, B, hj, sub_eq_add_neg]



private lemma relative_weak_difference
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {T : ℝ}
    (J : X →ₗᵢ[ℝ] Y) (m f : ℝ → Y →L[ℝ] Y →L[ℝ] ℝ) (V : ℝ → Y) (U : ℝ → X)
    (p : timeH1 (Y →L[ℝ] ℝ) T) (r : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T] fun t => m t (V t))
    (hr : ∀ᵐ t ∂timeMeasure T, ∀ z, r.toFun t z = m t (J (U t)) (J z))
    (hd : p.deriv =ᵐ[timeMeasure T] fun t => f t (V t))
    (hdr : ∀ᵐ t ∂timeMeasure T, ∀ z, r.deriv t z = f t (J (U t)) (J z)) :
    ∃ w : timeH1 (Y →L[ℝ] ℝ) T,
      (∀ y, w.initial y = p.initial (J (J.toContinuousLinearMap.adjoint y)) -
        r.initial (J.toContinuousLinearMap.adjoint y)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ z, w.toFun t (J z) = p.toFun t (J z) - r.toFun t z) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ z, w.toFun t (J z) = m t (V t - J (U t)) (J z)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ z, w.deriv t (J z) = f t (V t - J (U t)) (J z)) := by
  obtain ⟨w, hw0, hwt, hwd⟩ := relative_difference_dual J p r
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T := ae_restrict_mem measurableSet_Icc
  refine ⟨w, hw0, hwt, ?_, ?_⟩
  · filter_upwards [hp, hr, ht] with t hpt hrt htK
    intro z
    rw [hwt t htK z, hpt, hrt z, map_sub, sub_apply]
  · filter_upwards [hd, hdr, hwd] with t hdt hdrt hwdt
    intro z
    rw [hwdt z, hdt, hdrt z, map_sub, sub_apply]

private lemma pair_time_dual
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ}
    (p : timeH1 (X →L[ℝ] ℝ) T) (q : timeH1 (Y →L[ℝ] ℝ) T) :
    ∃ w : timeH1 ((X × Y) →L[ℝ] ℝ) T,
      (∀ z, w.initial z = p.initial z.1 + q.initial z.2) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ a b, w.toFun t (a, b) = p.toFun t a + q.toFun t b) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ a b, w.deriv t (a, b) = p.deriv t a + q.deriv t b) := by
  let A := (ContinuousLinearMap.compL ℝ (X × Y) X ℝ).flip (ContinuousLinearMap.fst ℝ X Y)
  let B := (ContinuousLinearMap.compL ℝ (X × Y) Y ℝ).flip (ContinuousLinearMap.snd ℝ X Y)
  obtain ⟨a, ha0, hat, had⟩ := exists_timeH1_comp_clm A p
  obtain ⟨b, hb0, hbt, hbd⟩ := exists_timeH1_comp_clm B q
  refine ⟨a + b, ?_, ?_, ?_⟩
  · intro z
    rw [timeH1.initial_add, ha0, hb0]
    rfl
  · intro t ht x y
    rw [timeH1.toFun_add _ _ ht, hat t ht, hbt t ht]
    rfl
  · filter_upwards [had, hbd, Lp.coeFn_add a.deriv b.deriv] with t hat hbt hadd
    intro x y
    simp only [timeH1.deriv_add, hadd, Pi.add_apply, hat, hbt]
    rfl

private lemma paired_relative_forms
    {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : ℝ} (Jv : V →ₗᵢ[ℝ] X) (Js : W →ₗᵢ[ℝ] Y)
    (mv fv : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (ms es : ℝ → Y →L[ℝ] Y →L[ℝ] ℝ)
    (v : ℝ → X) (s : ℝ → Y) (p : timeH1 (X →L[ℝ] ℝ) T) (q : timeH1 (Y →L[ℝ] ℝ) T)
    (hvm : ∀ᵐ t ∂timeMeasure T, ∀ a, p.toFun t (Jv a) = mv t (v t) (Jv a))
    (hvf : ∀ᵐ t ∂timeMeasure T, ∀ a, p.deriv t (Jv a) = fv t (v t) (Jv a))
    (hsm : ∀ᵐ t ∂timeMeasure T, ∀ b, q.toFun t (Js b) = ms t (s t) (Js b))
    (hsf : ∀ᵐ t ∂timeMeasure T, ∀ b, q.deriv t (Js b) = -es t (s t) (Js b)) :
    let iv := ContinuousLinearMap.fst ℝ X Y
    let is := ContinuousLinearMap.snd ℝ X Y
    let m := fun t => (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let f := fun t => (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    ∃ w : timeH1 ((X × Y) →L[ℝ] ℝ) T,
      (∀ z, w.initial z = p.initial z.1 + q.initial z.2) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ a b, w.toFun t (a, b) = p.toFun t a + q.toFun t b) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ a b,
        w.toFun t (Jv a, Js b) = m t (v t, s t) (Jv a, Js b)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ a b,
        w.deriv t (Jv a, Js b) = f t (v t, s t) (Jv a, Js b)) := by
  intro iv is m f
  obtain ⟨w, hwi, hwt, hwd⟩ := pair_time_dual p q
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T := ae_restrict_mem measurableSet_Icc
  refine ⟨w, hwi, hwt, ?_, ?_⟩
  · filter_upwards [ht, hvm, hsm] with t htK hvmt hsmt
    intro a b
    rw [hwt t htK, hvmt, hsmt]
    rfl
  · filter_upwards [hwd, hvf, hsf] with t hwdt hvft hsft
    intro a b
    rw [hwdt, hvft, hsft]
    exact (sub_eq_add_neg _ _).symm

private def vectorPacket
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

private def smallVectorPacket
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

private def scalarPacket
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

private lemma build_vector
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
    ∃ Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
      ∃ Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
        vectorPacket S hT hb hA hR U Pv Qv := by
  intro q
  have hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular := by
    intro t ht
    exact hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  have hScRev : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KR := by
    intro t ht
    exact hSc (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  unfold vectorPacket
  apply exists_native_vector_h1_evolution S hS hT hKR hKR hreg
    (fun t ht => hb (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    (fun t ht => hA (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    (fun t ht => hR (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    hScRev

private lemma build_small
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
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let jv := TensorH1ComplToTensorL2 q 1 0
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let Jv := vectorOpenH1Isometry q U
    ∃ Lv : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          Lv (compactTangentTensorEquiv qU X) = (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) ∧
      (∀ z, jv (Jv z) = Lv (jvU z)) ∧
      ∃ PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
        ∃ QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
          smallVectorPacket S hT hb hA hR U Lv PvU QvU := by
  intro _σU q qU jv jvU Jv
  have hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular := by
    intro t ht
    exact hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  have hScRev : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KR := by
    intro t ht
    exact hSc (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  unfold smallVectorPacket
  apply exists_native_relative_vector_evolution S hS hT hKR hKR hreg
    (fun t ht => hb (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    (fun t ht => hA (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    (fun t ht => hR (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    hScRev U

private lemma build_scalar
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
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
              ∃ Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
                ∃ Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                    timeL2 (TensorH1Compl q 0 0) T,
                  ∃ PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
                    ∃ QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                        timeL2 (TensorH1Compl qU 0 0) T,
scalarPacket S hT hb hA hR U Ps Qs PsU QsU := by
  intro _σU q qU
  have hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular := by
    intro t ht
    exact hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  have hScRev : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KR := by
    intro t ht
    exact hSc (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  unfold scalarPacket
  apply exists_native_nested_ordered_scalar_sources S hS hT hKR hreg
    (fun t ht => hb (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    hScRev U

private lemma scalar_difference_forms
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (U : TopologicalSpace.Opens M) :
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
    let Js := scalarOpenH1Isometry q U
    let ms := scalarMetricFamilyMass q g hbRev
    let es := scalarMetricFamilyEnergy q g hbRev
    ∀
      (Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
      (Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] timeL2 (TensorH1Compl q 0 0) T)
      (PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)))
      (QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] timeL2 (TensorH1Compl qU 0 0) T),
      scalarPacket S hT hb hA hR U Ps Qs PsU QsU →
      ∀ (us : Lp ℝ 2 (riemannianVolumeMeasure I M q))
        (usU : Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
        ∃ w : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
          (∀ᵐ r ∂ν, ∀ z,
            w.toFun r (Js z) = ms (pt r) (Qs us r - Js (QsU usU r)) (Js z)) ∧
          (∀ᵐ r ∂ν, ∀ z,
            w.deriv r (Js z) = -es (pt r) (Qs us r - Js (QsU usU r)) (Js z))
 := by
  intro _σU q qU K g hf hbRev ν pt Js ms es Ps Qs PsU QsU hs us usU
  obtain ⟨w, hwm, hwf, _⟩ := hs.2.2.1 us usU
  exact ⟨w, hwm, hwf⟩

private lemma paired_difference_forms : ∀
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
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let ms := scalarMetricFamilyMass q g hbRev
    let es := scalarMetricFamilyEnergy q g hbRev
    ∀ (av : timeL2 (TensorH1Compl q 1 0) T)
      (dv : timeL2 (TensorH1Compl qU 1 0) T)
      (ak : timeL2 (TensorH1Compl q 0 0) T)
      (dh : timeL2 (TensorH1Compl qU 0 0) T)
      (pv : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T)
      (pvU : timeH1 (TensorH1Compl qU 1 0 →L[ℝ] ℝ) T)
      (ws : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T),
      (pv.toFun =ᵐ[ν] fun r => mv (pt r) (av r)) →
      (pv.deriv =ᵐ[ν] fun r => fv (pt r) (av r)) →
      (∀ᵐ r ∂ν, ∀ z, pvU.toFun r z = mv (pt r) (Jv (dv r)) (Jv z)) →
      (∀ᵐ r ∂ν, ∀ z, pvU.deriv r z = fv (pt r) (Jv (dv r)) (Jv z)) →
      (∀ᵐ r ∂ν, ∀ z, ws.toFun r (Js z) = ms (pt r) (ak r - Js (dh r)) (Js z)) →
      (∀ᵐ r ∂ν, ∀ z, ws.deriv r (Js z) = -es (pt r) (ak r - Js (dh r)) (Js z)) →
      let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
      let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
      let mass := fun t => (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
      let flux := fun t => (fv t).bilinearComp iv iv - (es t).bilinearComp is is
      ∃ p : timeH1 ((TensorH1Compl q 1 0 × TensorH1Compl q 0 0) →L[ℝ] ℝ) T,
        (∀ᵐ r ∂ν, ∀ v z,
          p.toFun r (Jv v, Js z) = mass (pt r) (av r - Jv (dv r), ak r - Js (dh r))
            (Jv v, Js z)) ∧
        (∀ᵐ r ∂ν, ∀ v z,
          p.deriv r (Jv v, Js z) = flux (pt r) (av r - Jv (dv r), ak r - Js (dh r))
            (Jv v, Js z))
 := by
  intro S _hS c T C B KR hT _hKR _hKD hb hA hR _hSc U _σU q qU K g hf hbRev hARev hRRev
    ν pt Jv Js mv fv ms es
    av dv ak dh pv pvU ws hpv hdv hpvU hdvU hwsm hwsf iv is mass flux
  obtain ⟨wv, _hwv0, _hwvt, hwvm, hwvf⟩ := relative_weak_difference
    (X := TensorH1Compl qU 1 0) (Y := TensorH1Compl q 1 0) (T := T) Jv
    (fun r => mv (pt r)) (fun r => fv (pt r)) av dv pv pvU hpv hpvU hdv hdvU
  obtain ⟨p, _hp0, _hpt, hpm, hpf⟩ := paired_relative_forms Jv Js
    (fun r => mv (pt r)) (fun r => fv (pt r))
    (fun r => ms (pt r)) (fun r => es (pt r))
    (fun r => av r - Jv (dv r)) (fun r => ak r - Js (dh r)) wv ws hwvm hwvf hwsm hwsf
  exact ⟨p, hpm, hpf⟩

private lemma compare_extended_fields : ∀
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
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let jv := TensorH1ComplToTensorL2 q 1 0
    let js := scalarH1ToL2 q
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let ms := scalarMetricFamilyMass q g hbRev
    let es := scalarMetricFamilyEnergy q g hbRev
    let mass := fun t => (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let flux := fun t => (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∀ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) →
    ∀ (a : timeL2 (TensorH1Compl q 1 0) T)
      (dU : timeL2 (TensorH1Compl qU 1 0) T)
      (k : timeL2 (TensorH1Compl q 0 0) T)
      (hU : timeL2 (TensorH1Compl qU 0 0) T)
      (p : timeH1 (X →L[ℝ] ℝ) T)
      (cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        0 ≤ scalarH1ToL2 (g (pt r))
          (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (Js (hU r))) x ∧
        scalarH1ToL2 (g (pt r))
          (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (Js (hU r))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (k r)) x ∧
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (a r))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (k r)) x) →
      (∀ᵐ r ∂ν, ∀ v s,
        p.toFun r (Jv v, Js s) = mass (pt r) (a r - Jv (dU r), k r - Js (hU r)) (Jv v, Js s)) →
      (∀ᵐ r ∂ν, ∀ v s,
        p.deriv r (Jv v, Js s) = flux (pt r) (a r - Jv (dU r), k r - Js (hU r)) (Jv v, Js s)) →
      ((fun r => cv (pt r)) =ᵐ[ν] fun r => jv (a r - Jv (dU r))) →
      ((fun r => cs (pt r)) =ᵐ[ν] fun r => js (k r - Js (hU r))) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N tc (cv ⟨0, le_rfl, hT.le⟩) x ≤ cs ⟨0, le_rfl, hT.le⟩ x) →
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (a r - Jv (dU r)))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (k r - Js (hU r))) x)
 := by
  intro S hS c T C B KR hT hKR hKD hb hA hR hSc U _σU q qU K gf g hf hbRev hARev hRRev
    ν pt X iv is jv js Jv Js mv fv ms es mass flux Ft σ tc
    N hN a dU k hU p cv cs hbound₀ hp₀ hd₀ hcv₀ hcs₀ hinit
  have hdmem : MemLp (fun r => Jv (dU r)) 2 ν :=
    Jv.toContinuousLinearMap.comp_memLp' (Lp.memLp dU)
  have hhmem : MemLp (fun r => Js (hU r)) 2 ν :=
    Js.toContinuousLinearMap.comp_memLp' (Lp.memLp hU)
  let d : timeL2 (TensorH1Compl q 1 0) T := hdmem.toLp _
  let h : timeL2 (TensorH1Compl q 0 0) T := hhmem.toLp _
  have hd : d =ᵐ[ν] fun r => Jv (dU r) := MemLp.coeFn_toLp hdmem
  have hh : h =ᵐ[ν] fun r => Js (hU r) := MemLp.coeFn_toLp hhmem
  have hrel : ∀ᵐ r ∂ν, d r ∈ vectorRelativeFormDomain q (U : Set M) ∧
      h r ∈ scalarRelativeFormDomain q (U : Set M) := by
    filter_upwards [hd, hh] with r hdr hhr
    rw [hdr, hhr, ← vectorOpenH1Isometry_range q U, ← scalarOpenH1Isometry_range q U]
    exact ⟨⟨dU r, rfl⟩, ⟨hU r, rfl⟩⟩
  have hcomparison :
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (a r - d r))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (k r - h r)) x)
 := by
    apply native_nested_vector_comparison_of_weak_data
      (E := E) (I := I) (M := M) (D := D) (c := c) (T := T) (C := C) (B := B) (KR := KR)
      S hS hT hKR hKD hb hA hR hSc U N hN a d k h p cv cs hrel
    · filter_upwards [hbound₀, hh] with r hr hhr
      rw [hhr]
      exact hr
    · filter_upwards [hp₀, hd, hh] with r hr hdr hhr
      intro v z
      rw [hdr, hhr]
      exact hr v z
    · filter_upwards [hd₀, hd, hh] with r hr hdr hhr
      intro v z
      rw [hdr, hhr]
      exact hr v z
    · filter_upwards [hcv₀, hd] with r hr hdr
      rw [hdr]
      exact hr
    · filter_upwards [hcs₀, hh] with r hr hhr
      rw [hhr]
      exact hr
    · exact hinit
  refine ⟨hcomparison.1, hcomparison.2.1, ?_⟩
  filter_upwards [hcomparison.2.2, hd, hh] with r hr hdr hhr
  rw [hdr, hhr] at hr
  exact hr

private lemma compare_native_traces : ∀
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
    let js := scalarH1ToL2 q
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let jsU := scalarH1ToL2 qU
    let Ls := scalarOpenL2Isometry q U
    let _ev := vectorMetricFamilyEnergy q g hbRev hARev
    let _smass := scalarL2MetricFamilyMass q g hbRev
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let _ms := scalarMetricFamilyMass q g hbRev
    let _es := scalarMetricFamilyEnergy q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∀ (Lv : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q)
      (Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T)
      (PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU))
      (QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T)
      (Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
      (Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] timeL2 (TensorH1Compl q 0 0) T)
      (PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)))
      (QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] timeL2 (TensorH1Compl qU 0 0) T),
    (∀ z, jv (Jv z) = Lv (jvU z)) →
    scalarPacket S hT hb hA hR U Ps Qs PsU QsU →
    ∀ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) →
    ∀ (uv : TensorL2 1 0 q) (uvU : TensorL2 1 0 qU)
      (us : Lp ℝ 2 (riemannianVolumeMeasure I M q))
      (usU : Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
    ∀
      (pv : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T)
      (pvU : timeH1 (TensorH1Compl qU 1 0 →L[ℝ] ℝ) T)
      (_ : pv.toFun =ᵐ[ν] fun r => mv (pt r) (Qv uv r))
      (_ : pv.deriv =ᵐ[ν] fun r => fv (pt r) (Qv uv r))
      (_ : ∀ᵐ r ∂ν, ∀ z, pvU.toFun r z = mv (pt r) (Jv (QvU uvU r)) (Jv z))
      (_ : ∀ᵐ r ∂ν, ∀ z, pvU.deriv r z = fv (pt r) (Jv (QvU uvU r)) (Jv z))
      (_ : (fun r => (Pv uv) (pt r)) =ᵐ[ν] fun r => jv (Qv uv r))
      (_ : (fun r => (PvU uvU) (pt r)) =ᵐ[ν] fun r => jvU (QvU uvU r))
      (_ : (fun r => (Ps us) (pt r)) =ᵐ[ν] fun r => js (Qs us r))
      (_ : (fun r => (PsU usU) (pt r)) =ᵐ[ν] fun r => jsU (QsU usU r))
      (_ : (Pv uv) ⟨0, le_rfl, hT.le⟩ = uv)
      (_ : (PvU uvU) ⟨0, le_rfl, hT.le⟩ = uvU)
      (_ : (Ps us) ⟨0, le_rfl, hT.le⟩ = us)
      (_ : (PsU usU) ⟨0, le_rfl, hT.le⟩ = usU)
      (_ : ∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
      0 ≤ scalarH1ToL2 (g (pt r))
        (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (Js (QsU usU r))) x ∧
      scalarH1ToL2 (g (pt r))
        (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (Js (QsU usU r))) x ≤
        scalarH1ToL2 (g (pt r))
          (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (Qs us r)) x ∧
      N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
        (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
          (hARev (pt r) (pt r).property) (Qv uv r))) x ≤
        scalarH1ToL2 (g (pt r))
          (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (Qs us r)) x)
      (_ : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        N tc (uv - Lv uvU) x ≤ (us - Ls usU) x),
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
 := by
  intro S hS c T C B KR hT hKR hKD hb hA hR hSc U _σU q qU K gf g hf hbRev hARev hRRev
    ν pt jv js jvU jsU Ls ev smass Jv Js mv fv ms es Ft σ tc
    Lv Pv Qv PvU QvU Ps Qs PsU QsU hcomm hs N hN uv uvU us usU
    pv pvU hpv hdv hpvU hdvU hvtrace hvUtrace hstrace hsUtrace hv0 hvU0 hs0 hsU0 hbound₀ hdiff₀
  obtain ⟨ws, hwsm, hwsf⟩ :=
    scalar_difference_forms S hT hb hA hR U Ps Qs PsU QsU hs us usU
  obtain ⟨p, hpm, hpf⟩ := paired_difference_forms S hS hT hKR hKD hb hA hR hSc U
    (Qv uv) (QvU uvU) (Qs us) (QsU usU) pv pvU ws hpv hdv hpvU hdvU hwsm hwsf
  let cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q) :=
    ⟨fun t => (Pv uv) t - Lv ((PvU uvU) t),
      (Pv uv).continuous.sub (Lv.continuous.comp (PvU uvU).continuous)⟩
  let cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)) :=
    ⟨fun t => (Ps us) t - Ls ((PsU usU) t),
      (Ps us).continuous.sub (Ls.continuous.comp (PsU usU).continuous)⟩
  have hcv : (fun r => cv (pt r)) =ᵐ[ν] fun r => jv (Qv uv r - Jv (QvU uvU r)) := by
    filter_upwards [hvtrace, hvUtrace] with r hv hU
    change (Pv uv) (pt r) - Lv ((PvU uvU) (pt r)) = _
    rw [map_sub, hv, hU, hcomm]
  have hcs : (fun r => cs (pt r)) =ᵐ[ν] fun r => js (Qs us r - Js (QsU usU r)) := by
    filter_upwards [hstrace, hsUtrace] with r hv hU
    change (Ps us) (pt r) - Ls ((PsU usU) (pt r)) = _
    rw [map_sub, hv, hU]
    exact congrArg (fun z => js (Qs us r) - z)
      (scalarOpenH1Isometry_scalar q U (QsU usU r)).symm
  have hinit : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      N tc (cv ⟨0, le_rfl, hT.le⟩) x ≤ cs ⟨0, le_rfl, hT.le⟩ x := by
    simpa only [cv, cs, ContinuousMap.coe_mk, hv0, hvU0, hs0, hsU0] using hdiff₀
  apply compare_extended_fields S hS hT hKR hKD hb hA hR hSc U N hN
    (Qv uv) (QvU uvU) (Qs us) (QsU usU) p cv cs hbound₀
  · exact hpm
  · exact hpf
  · exact hcv
  · exact hcs
  · exact hinit

private lemma compare_native_operators : ∀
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
    ∀ (Lv : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q)
      (Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T)
      (PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU))
      (QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T)
      (Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
      (Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] timeL2 (TensorH1Compl q 0 0) T)
      (PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)))
      (QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ] timeL2 (TensorH1Compl qU 0 0) T),
    (∀ z, jv (Jv z) = Lv (jvU z)) →
    vectorPacket S hT hb hA hR U Pv Qv →
    smallVectorPacket S hT hb hA hR U Lv PvU QvU →
    scalarPacket S hT hb hA hR U Ps Qs PsU QsU →
    ∀ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) →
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
 := by
  intro S hS c T C B KR hT hKR hKD hb hA hR hSc U _σU q qU K gf g hf hbRev hARev hRRev
    ν pt jv js jvU jsU Ls ev smass Jv Js mv fv ms es Ft σ tc
    Lv Pv Qv PvU QvU Ps Qs PsU QsU hcomm hv hvU hs N hN uv uvU us usU
    hdom₀ hposU horder₀ hdiff₀
  obtain ⟨Av, _hAv, hwv⟩ := hv
  obtain ⟨AvU, _hAvU, hwvU⟩ := hvU
  obtain ⟨As, _hAs, hws⟩ := hs.1
  obtain ⟨AsU, _hAsU, hwsU⟩ := hs.2.1
  obtain ⟨_hvnorm, pv, hpv, hdv, hpv0, hvtrace, hvmass, hv0, _hIv, _hEv⟩ := hwv uv
  obtain ⟨_hvUnorm, pvU, hpvU, hdvU, _hpvU0, hvUtrace, _hvUmass, hvU0, _hIvU, _hEvU⟩ :=
    hwvU uvU
  obtain ⟨_hsnorm, ps, hps, hds, hps0, hstrace, hsmass, hs0, _hIs, _hEs⟩ := hws us
  obtain ⟨_hsUnorm, _psU, _hpsU, _hdsU, _hpsU0, hsUtrace, _hsUmass, hsU0,
    _hIsU, _hEsU, _hpossmall⟩ := hwsU usU
  have hdom := native_vector_scalar_domination_of_traces
    (E := E) (I := I) (M := M) (D := D) (c := c) (T := T) (C := C) (B := B) (KR := KR)
    S hS hT hKR hKD hb hA hR hSc
    N hN uv us (Qv uv) (Qs us) pv ps (Pv uv) (Ps us) hdom₀
    hpv hdv hpv0 hps hds hps0 hvtrace hstrace hvmass hsmass
  have horder := hs.2.2.2.2 us usU hposU horder₀
  apply compare_native_traces S hS hT hKR hKD hb hA hR hSc U
    Lv Pv Qv PvU QvU Ps Qs PsU QsU hcomm hs N hN uv uvU us usU
    pv pvU hpv hdv hpvU hdvU hvtrace hvUtrace hstrace hsUtrace hv0 hvU0 hs0 hsU0
  · filter_upwards [horder.2, hdom.2.2.2.2] with r hor hdo
    filter_upwards [hor, hdo] with x hx hy
    exact ⟨hx.1, hx.2, hy.2⟩
  · exact hdiff₀

private lemma construct_compared_nested : ∀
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
 := by
  classical
  intro S hS c T C B KR hT hKR hKD hb hA hR hSc U _σU q qU K gf g hf hbRev hARev hRRev
    ν pt jv js jvU jsU Ls ev smass Jv Js mv fv ms es Ft σ tc
  obtain ⟨Pv, Qv, hv⟩ := build_vector S hS hT hKR hKD hb hA hR hSc U
  obtain ⟨Lv, hLv, hcomm, PvU, QvU, hvU⟩ := build_small S hS hT hKR hKD hb hA hR hSc U
  obtain ⟨Ps, Qs, PsU, QsU, hs⟩ := build_scalar S hS hT hKR hKD hb hA hR hSc U
  choose N hN _hunique using fun t : K => exists_unique_physical_vector_norm (gf t)
  have hNchar := fun t => And.intro (hN t).1 (hN t).2.1
  refine ⟨Lv, Pv, Qv, PvU, QvU, Ps, Qs, PsU, QsU, hLv, hcomm, hv, hvU, hs,
    N, hNchar, ?_⟩
  exact compare_native_operators S hS hT hKR hKD hb hA hR hSc U
    Lv Pv Qv PvU QvU Ps Qs PsU QsU hcomm hv hvU hs N hNchar

theorem exists_native_compared_nested_evolutions : ∀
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
 := by
  intro S hS c T C B KR hT hKR hKD hb hA hR hSc U
  apply construct_compared_nested S hS hT hKR hKD hb hA hR hSc U

end DifferentialGeometry.PDE.RicciFlow
