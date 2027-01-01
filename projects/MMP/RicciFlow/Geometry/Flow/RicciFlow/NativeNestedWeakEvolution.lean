/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeVectorEvolution
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeScalarEvolution
import Mathlib.Analysis.InnerProductSpace.Adjoint
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarEvolution
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarPositivity
import RicciFlow.Analysis.Sobolev.OpenMetricTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-! # Native weak differences on nested open domains -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.VectorField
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

/-- Native vector differences satisfy the actual relative mass and Ricci-minus-energy flux. -/
theorem exists_native_nested_vector_evolution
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
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let j := TensorH1ComplToTensorL2 q 1 0
    let jU := TensorH1ComplToTensorL2 qU 1 0
    let J := vectorOpenH1Isometry q U
    ∃ L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) = (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) ∧
      (∀ z, j (J z) = L (jU z)) ∧
      ∃ P : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
        ∃ Q : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
          ∃ PU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
            ∃ QU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
              ∀ u v, ∃ w : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
                (∀ᵐ t ∂ν, ∀ z,
                  w.toFun t (J z) = m (pt t) (Q u t - J (QU v t)) (J z)) ∧
                (∀ᵐ t ∂ν, ∀ z,
                  w.deriv t (J z) = f (pt t) (Q u t - J (QU v t)) (J z)) ∧
                (∀ y, w.initial y =
                  ⟪u - L v, j (J (J.toContinuousLinearMap.adjoint y))⟫_ℝ) ∧
                (∀ t z, vectorL2FamilyMass q g hb t ((P u) t - L ((PU v) t)) (j (J z)) =
                  w.toFun t (J z)) ∧
                (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
                (PU v) ⟨0, le_rfl, hT.le⟩ = v ∧
                (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
                (fun t => (PU v) (pt t)) =ᵐ[ν] (fun t => jU (QU v t)) ∧
                ((∀ z, ⟪u - L v, j (J z)⟫_ℝ = 0) → w.initial = 0)
 := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q qU g ν pt m f j jU J
  obtain ⟨L, hL, hj, PU, QU, AU, _hAU, hsmall⟩ :=
    exists_native_relative_vector_evolution S hS hT hKR hKS hreg hb hA hR hSc U
  obtain ⟨P, Q, A, _hA1, hbig⟩ :=
    exists_native_vector_h1_evolution S hS hT hKR hKS hreg hb hA hR hSc
  refine ⟨L, hL, hj, P, Q, PU, QU, fun u v => ?_⟩
  obtain ⟨_hn, p, hp, hd, hp0, hPQ, hpTrace, hP0, _hi, _he⟩ := hbig u
  obtain ⟨_hnU, r, hr, hdr, hr0, hPQU, hrTrace, hPU0, _hiU, _heU⟩ := hsmall v
  obtain ⟨w, hw0, hwt, hwm, hwd⟩ := relative_weak_difference J
    (fun t => m (pt t)) (fun t => f (pt t))
    (fun t => Q u t) (fun t => QU v t) p r hp hr hd hdr
  have hinit (y) : w.initial y =
      ⟪u - L v, j (J (J.toContinuousLinearMap.adjoint y))⟫_ℝ := by
    rw [hw0, hp0, hr0, inner_sub_left]
    rfl
  refine ⟨w, hwm, hwd, hinit, ?_, hP0, hPU0, hPQ, hPQU, ?_⟩
  · intro t z
    rw [hwt t t.property z, map_sub, sub_apply, hpTrace, hrTrace]
  · intro hzero
    ext y
    rw [hinit, hzero]
    rfl

/-- Native scalar differences satisfy the actual relative mass and negative Dirichlet flux. -/
theorem exists_native_nested_scalar_evolution
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let mass := scalarL2MetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    let jU := scalarH1ToL2 qU
    let J := scalarOpenH1Isometry q U
    let L := scalarOpenL2Isometry q U
    ∃ P : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      ∃ Q : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
          timeL2 (TensorH1Compl q 0 0) T,
        ∃ PU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
            C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
          ∃ QU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
              timeL2 (TensorH1Compl qU 0 0) T,
            ∀ u v, ∃ w : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
              (∀ᵐ t ∂ν, ∀ z,
                w.toFun t (J z) = m (pt t) (Q u t - J (QU v t)) (J z)) ∧
              (∀ᵐ t ∂ν, ∀ z,
                w.deriv t (J z) = -e (pt t) (Q u t - J (QU v t)) (J z)) ∧
              (∀ y, w.initial y =
                ⟪u - L v, j (J (J.toContinuousLinearMap.adjoint y))⟫_ℝ) ∧
              (∀ t z, mass t ((P u) t - L ((PU v) t)) (j (J z)) = w.toFun t (J z)) ∧
              (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
              (PU v) ⟨0, le_rfl, hT.le⟩ = v ∧
              (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
              (fun t => (PU v) (pt t)) =ᵐ[ν] (fun t => jU (QU v t)) ∧
              ((∀ z, ⟪u - L v, j (J z)⟫_ℝ = 0) → w.initial = 0)
 := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q qU g ν pt m e mass j jU J L
  obtain ⟨PU, QU, AU, _hAU, hsmall⟩ :=
    exists_native_relative_scalar_evolution S hS hT hKS hreg hb hSc U
  obtain ⟨P, Q, A, _hA1, hbig⟩ :=
    exists_native_reversed_scalar_evolution S hS hT hKS hreg hb hSc
  refine ⟨P, Q, PU, QU, fun u v => ?_⟩
  obtain ⟨_hn, p, hp, hd, hp0, hPQ, hpTrace, hP0, _hi, _he⟩ := hbig u
  obtain ⟨_hnU, r, hr, hdr, hr0, hPQU, hrTrace, hPU0, _hiU, _heU, _hpos⟩ := hsmall v
  obtain ⟨w, hw0, hwt, hwm, hwd⟩ := relative_weak_difference J
    (fun t => m (pt t)) (fun t => -e (pt t))
    (fun t => Q u t) (fun t => QU v t) p r hp hr hd hdr
  have hinit (y) : w.initial y =
      ⟪u - L v, j (J (J.toContinuousLinearMap.adjoint y))⟫_ℝ := by
    rw [hw0, hp0, hr0, inner_sub_left]
    rfl
  refine ⟨w, hwm, hwd, hinit, ?_, hP0, hPU0, hPQ, hPQU, ?_⟩
  · intro t z
    rw [hwt t t.property z, map_sub, sub_apply, hpTrace, hrTrace]
  · intro hzero
    ext y
    rw [hinit, hzero]
    rfl

end DifferentialGeometry.PDE.RicciFlow
