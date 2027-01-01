/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedScalarOrder
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedWeakEvolution
import RicciFlow.Analysis.Sobolev.ScalarRelativeOrderIdeal
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarEvolution
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarPositivity
import RicciFlow.Analysis.Sobolev.OpenMetricTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-! # Actual ordered-source nested scalar evolutions -/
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


private lemma scalar_positive_of_trace
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let mass := scalarL2MetricFamilyMass q g hb
    ∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I M q))
      (W : timeL2 (TensorH1Compl q 0 0) T)
      (p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T)
      (v : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
      p.toFun =ᵐ[timeMeasure T] (fun t => m (pt t) (W t)) →
      p.deriv =ᵐ[timeMeasure T] (fun t => -e (pt t) (W t)) →
      p.initial = (innerSL ℝ u).comp j →
      (∀ t z, mass t (v t) (j z) = p.toFun t z) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ u x) →
      ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ v t x := by
  intro q g pt m e j mass u W p v hp hd hi hm hu
  obtain ⟨W', p', v', hp', hd', hi', _ha', hm', _h0', _hI', _hb',
    N, _hN, _hn, _hj, _hc, _hzero, _hnonneg, _ha, _hcross, _hz, _hNz, hpos, _hWpos⟩ :=
    exists_native_reversed_scalar_positive S hS hT hKS hreg hb hSc u hu
  have hv := native_reversed_scalar_mass_trace_unique S hS hT hKS hreg hb hSc
    W W' p p' hp hp' hd hd' (hi.trans hi'.symm) v v' v.continuous v'.continuous hm hm'
  intro t
  simpa only [congrFun hv t] using hpos t

private lemma ordered_sources_of_evolutions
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
    ∀ (P : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
      ∀ (Q : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
          timeL2 (TensorH1Compl q 0 0) T),
        ∀ (PU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
            C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU))),
          ∀ (QU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
              timeL2 (TensorH1Compl qU 0 0) T),
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
                ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
                p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
                p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q u t)) ∧
                p.initial = (innerSL ℝ u).comp j ∧
                (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
                (∀ t z, mass t ((P u) t) (j z) = p.toFun t z) ∧
                (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                    mass t ((P u) t) ((P u) t) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                      ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))) →
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
                ‖QU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
                (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (QU u t)) (J z)) ∧
                (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -e (pt t) (J (QU u t)) (J z)) ∧
                (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
                (fun t => (PU u) (pt t)) =ᵐ[ν] (fun t => jU (QU u t)) ∧
                (∀ t z, mass t (L ((PU u) t)) (j (J z)) = p.toFun t z) ∧
                (PU u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (J (QU u t)) (J (QU u t))) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                  mass t (L ((PU u) t)) (L ((PU u) t)) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (QU u r)) (J (QU u r))) ≤
                    ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
                ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
                  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PU u) t x) ∧
                  (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jU (QU u t) x))) →
(∀ v : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
              (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
              (∀ t : Icc (0 : ℝ) T,
                ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                  0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P (L v)) t x) ∧
              (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
                0 ≤ scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ∧
                scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ≤
                  scalarH1ToL2 (g (pt r))
                    (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                      (Q (L v) r)) x)) →
∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I M q))
              (v : Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
              (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
              (∀ᵐ x ∂riemannianVolumeMeasure I M q, L v x ≤ u x) →
              (∀ t : Icc (0 : ℝ) T,
                ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                  0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P u) t x) ∧
              (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
                0 ≤ scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ∧
                scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ≤
                  scalarH1ToL2 (g (pt r))
                    (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                      (Q u r)) x) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q qU g ν pt m e mass j jU J L P Q PU QU hbigAll hsmallAll hold u v hv huv
  obtain ⟨_A, _hA, hbig⟩ := hbigAll
  obtain ⟨_AU, _hAU, hsmall⟩ := hsmallAll
  obtain ⟨hzero, _hzeroMoving⟩ := hold v hv
  have hdiff : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ (u - L v) x := by
    filter_upwards [huv, Lp.coeFn_sub u (L v)] with x hx he
    rw [he]
    exact sub_nonneg.mpr hx
  obtain ⟨_hn, p, hp, hd, hp0, _hPQ, hpTrace, _hP0, _hi, _he⟩ := hbig (u - L v)
  have hpos := scalar_positive_of_trace S hS hT hKS hreg hb hSc
    (u - L v) (Q (u - L v)) p (P (u - L v)) hp hd hp0 hpTrace hdiff
  have hmono (t : Icc (0 : ℝ) T) :
      ∀ᵐ x ∂riemannianVolumeMeasure I M q, (P (L v)) t x ≤ (P u) t x := by
    have hlin : (P (u - L v)) t = (P u) t - (P (L v)) t := by
      rw [map_sub, ContinuousMap.sub_apply]
    filter_upwards [hpos t, Lp.coeFn_sub ((P u) t) ((P (L v)) t)] with x hx he
    rw [hlin, he] at hx
    exact sub_nonneg.mp hx
  have htrace (t) : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P u) t x := by
    filter_upwards [hzero t, hmono t] with x hz hm
    exact ⟨hz.1, hz.2.trans hm⟩
  refine ⟨htrace, ?_⟩
  obtain ⟨_hnU, r, _hr, _hdr, _hr0, hPQU, _hrTrace, _hPU0, _hiU, _heU, _hposU⟩ := hsmall v
  obtain ⟨_hnu, p', _hp', _hd', _hp0', hPQ, _hpTr, _hP0', _hi', _he'⟩ := hbig u
  filter_upwards [hPQ, hPQU] with t ht hUt
  have hq : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ j (J (QU v t)) x ∧ j (J (QU v t)) x ≤ j (Q u t) x := by
    have hh := htrace (pt t)
    have he : j (J (QU v t)) = L (jU (QU v t)) :=
      scalarOpenH1Isometry_scalar q U (QU v t)
    rw [hUt, ht] at hh
    simpa only [he] using hh
  have hac : riemannianVolumeMeasure I M (g (pt t)) ≪ riemannianVolumeMeasure I M q :=
    Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q (g (pt t))
      (zero_lt_one.trans_le (hb (pt t) (pt t).property).1)
      (fun x v => ((hb (pt t) (pt t).property).2 x (mem_univ x) v).2))
  filter_upwards [hac.ae_le hq,
    (scalarH1MetricEquiv_ae q (g (pt t)) (hb (pt t) (pt t).property) (J (QU v t))).2,
    (scalarH1MetricEquiv_ae q (g (pt t)) (hb (pt t) (pt t).property) (Q u t)).2]
    with x hx hs hl
  simpa only [hs, hl] using hx

private lemma upgrade_ordered_sources
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
(    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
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
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
                ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
                p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
                p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q u t)) ∧
                p.initial = (innerSL ℝ u).comp j ∧
                (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
                (∀ t z, mass t ((P u) t) (j z) = p.toFun t z) ∧
                (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                    mass t ((P u) t) ((P u) t) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                      ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))) ∧
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
                ‖QU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
                (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (QU u t)) (J z)) ∧
                (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -e (pt t) (J (QU u t)) (J z)) ∧
                (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
                (fun t => (PU u) (pt t)) =ᵐ[ν] (fun t => jU (QU u t)) ∧
                (∀ t z, mass t (L ((PU u) t)) (j (J z)) = p.toFun t z) ∧
                (PU u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (J (QU u t)) (J (QU u t))) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                  mass t (L ((PU u) t)) (L ((PU u) t)) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (QU u r)) (J (QU u r))) ≤
                    ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
                ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
                  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PU u) t x) ∧
                  (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jU (QU u t) x))) ∧
            (∀ u v, ∃ w : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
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
              ((∀ z, ⟪u - L v, j (J z)⟫_ℝ = 0) → w.initial = 0)) ∧
            ∀ v : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
              (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
              (∀ t : Icc (0 : ℝ) T,
                ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                  0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P (L v)) t x) ∧
              (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
                0 ≤ scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ∧
                scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ≤
                  scalarH1ToL2 (g (pt r))
                    (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                      (Q (L v) r)) x)
) →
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
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
                ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
                p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
                p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q u t)) ∧
                p.initial = (innerSL ℝ u).comp j ∧
                (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
                (∀ t z, mass t ((P u) t) (j z) = p.toFun t z) ∧
                (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                    mass t ((P u) t) ((P u) t) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                      ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))) ∧
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
                ‖QU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
                (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (QU u t)) (J z)) ∧
                (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -e (pt t) (J (QU u t)) (J z)) ∧
                (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
                (fun t => (PU u) (pt t)) =ᵐ[ν] (fun t => jU (QU u t)) ∧
                (∀ t z, mass t (L ((PU u) t)) (j (J z)) = p.toFun t z) ∧
                (PU u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (J (QU u t)) (J (QU u t))) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                  mass t (L ((PU u) t)) (L ((PU u) t)) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (QU u r)) (J (QU u r))) ≤
                    ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
                ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
                  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PU u) t x) ∧
                  (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jU (QU u t) x))) ∧
            (∀ u v, ∃ w : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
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
              ((∀ z, ⟪u - L v, j (J z)⟫_ℝ = 0) → w.initial = 0)) ∧
            (∀ v : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
              (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
              (∀ t : Icc (0 : ℝ) T,
                ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                  0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P (L v)) t x) ∧
              (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
                0 ≤ scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ∧
                scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ≤
                  scalarH1ToL2 (g (pt r))
                    (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                      (Q (L v) r)) x)) ∧
            ∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I M q))
              (v : Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
              (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
              (∀ᵐ x ∂riemannianVolumeMeasure I M q, L v x ≤ u x) →
              (∀ t : Icc (0 : ℝ) T,
                ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                  0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P u) t x) ∧
              (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
                0 ≤ scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ∧
                scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ≤
                  scalarH1ToL2 (g (pt r))
                    (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                      (Q u r)) x)
 := by
  intro hbase
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q qU g ν pt m e mass j jU J L
  obtain ⟨P, Q, PU, QU, hbig, hsmall, hnest, hold⟩ := hbase
  refine ⟨P, Q, PU, QU, hbig, hsmall, hnest, hold, ?_⟩
  apply ordered_sources_of_evolutions S hS hT hKS hreg hb hSc U P Q PU QU hbig hsmall hold

/-- Actual native nested scalar comparison for all ordered initial sources, retaining
all weak evolution, trace and energy data on the same operators. -/
theorem exists_native_nested_ordered_scalar_sources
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
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
                ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
                p.toFun =ᵐ[ν] (fun t => m (pt t) (Q u t)) ∧
                p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q u t)) ∧
                p.initial = (innerSL ℝ u).comp j ∧
                (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => j (Q u t)) ∧
                (∀ t z, mass t ((P u) t) (j z) = p.toFun t z) ∧
                (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (Q u t) (Q u t)) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                    mass t ((P u) t) ((P u) t) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (Q u r) (Q u r)) ≤
                      ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))) ∧
            (∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
                ‖QU u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
              ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
                (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (QU u t)) (J z)) ∧
                (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -e (pt t) (J (QU u t)) (J z)) ∧
                (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
                (fun t => (PU u) (pt t)) =ᵐ[ν] (fun t => jU (QU u t)) ∧
                (∀ t z, mass t (L ((PU u) t)) (j (J z)) = p.toFun t z) ∧
                (PU u) ⟨0, le_rfl, hT.le⟩ = u ∧
                Integrable (fun t => e (pt t) (J (QU u t)) (J (QU u t))) ν ∧
                (∀ t : Icc (0 : ℝ) T,
                  mass t (L ((PU u) t)) (L ((PU u) t)) +
                      2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (QU u r)) (J (QU u r))) ≤
                    ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
                ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
                  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (PU u) t x) ∧
                  (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jU (QU u t) x))) ∧
            (∀ u v, ∃ w : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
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
              ((∀ z, ⟪u - L v, j (J z)⟫_ℝ = 0) → w.initial = 0)) ∧
            (∀ v : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
              (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
              (∀ t : Icc (0 : ℝ) T,
                ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                  0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P (L v)) t x) ∧
              (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
                0 ≤ scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ∧
                scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ≤
                  scalarH1ToL2 (g (pt r))
                    (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                      (Q (L v) r)) x)) ∧
            ∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I M q))
              (v : Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
              (∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ v x) →
              (∀ᵐ x ∂riemannianVolumeMeasure I M q, L v x ≤ u x) →
              (∀ t : Icc (0 : ℝ) T,
                ∀ᵐ x ∂riemannianVolumeMeasure I M q,
                  0 ≤ L ((PU v) t) x ∧ L ((PU v) t) x ≤ (P u) t x) ∧
              (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
                0 ≤ scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ∧
                scalarH1ToL2 (g (pt r))
                  (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                    (J (QU v r))) x ≤
                  scalarH1ToL2 (g (pt r))
                    (scalarH1MetricEquiv q (g (pt r)) (hb (pt r) (pt r).property)
                      (Q u r)) x)
 := by
  apply upgrade_ordered_sources S hS hT hKS hreg hb hSc U
  apply exists_native_nested_scalar_order S hS hT hKS hreg hb hSc U

end DifferentialGeometry.PDE.RicciFlow
