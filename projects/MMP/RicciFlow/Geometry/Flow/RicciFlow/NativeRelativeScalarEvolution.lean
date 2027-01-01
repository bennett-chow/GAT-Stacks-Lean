/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarEvolution
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarPositivity
import RicciFlow.Analysis.Sobolev.OpenMetricTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-! # Positive native scalar evolution on relative open-domain tests -/
noncomputable section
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

private lemma scalar_mass_h1 (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a b : TensorH1Compl q 0 0) :
    scalarL2MetricFamilyMass q g hb t (scalarH1ToL2 q a) (scalarH1ToL2 q b) =
      scalarMetricFamilyMass q g hb t a b := by
  rw [(scalarL2MetricFamilyMass_pair q g hb t _ _).2]
  change _ = ⟪scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) a),
    scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) b)⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalarH1MetricEquiv_ae q (g t) (hb t t.property) a).2,
    (scalarH1MetricEquiv_ae q (g t) (hb t t.property) b).2] with x ha hb
  simp only [Real.inner_apply, ha, hb]

private lemma scalar_open_forms (q h : SmoothRiemannianMetric I M) {C CU : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U]
    (hbU : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (h.restrictOpen U) CU)
    (a b : TensorH1Compl (q.restrictOpen U) 0 0) :
    let F := scalarH1MetricEquiv q h hb
    let FU := scalarH1MetricEquiv (q.restrictOpen U) (h.restrictOpen U) hbU
    let J := scalarOpenH1Isometry q U
    ⟪scalarH1ToL2 h (F (J a)), scalarH1ToL2 h (F (J b))⟫_ℝ =
        ⟪scalarH1ToL2 (h.restrictOpen U) (FU a), scalarH1ToL2 (h.restrictOpen U) (FU b)⟫_ℝ ∧
      scalarMinimalEnergy h (F (J a)) (F (J b)) =
        scalarMinimalEnergy (h.restrictOpen U) (FU a) (FU b) := by
  dsimp only
  rw [scalarH1MetricEquiv_openExtension q h hb U hbU a,
    scalarH1MetricEquiv_openExtension q h hb U hbU b]
  refine ⟨?_, scalarOpenH1Isometry_energy h U _ _⟩
  have hi (z : TensorH1Compl (h.restrictOpen U) 0 0) :
      scalarH1ToL2 h (scalarOpenH1Isometry h U z) =
        scalarOpenL2Isometry h U (scalarH1ToL2 (h.restrictOpen U) z) :=
    scalarOpenH1Isometry_scalar h U z
  rw [hi, hi, (scalarOpenL2Isometry h U).inner_map_map]

private lemma scalar_open_bounds (q h : SmoothRiemannianMetric I M) {C KS : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C)
    (hSc : ∀ x : M, |metricScalarAt h x| ≤ KS) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U] :
    ∃ (hbU : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (h.restrictOpen U) C)
      (_ : ∀ x : U, |metricScalarAt (h.restrictOpen U) x| ≤ KS),
      let F := scalarH1MetricEquiv q h hb
      let FU := scalarH1MetricEquiv (q.restrictOpen U) (h.restrictOpen U) hbU
      let J := scalarOpenH1Isometry q U
      ∀ a b, ⟪scalarH1ToL2 h (F (J a)), scalarH1ToL2 h (F (J b))⟫_ℝ =
          ⟪scalarH1ToL2 (h.restrictOpen U) (FU a), scalarH1ToL2 (h.restrictOpen U) (FU b)⟫_ℝ ∧
        scalarMinimalEnergy h (F (J a)) (F (J b)) =
          scalarMinimalEnergy (h.restrictOpen U) (FU a) (FU b) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hbU : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (h.restrictOpen U) C :=
    ⟨hb.1, fun x _ v => by
      simpa only [SmoothRiemannianMetric.restrictOpen_inner] using hb.2 x.val (mem_univ _) v⟩
  have hScU : ∀ x : U, |metricScalarAt (h.restrictOpen U) x| ≤ KS := by
    intro x
    simpa only [metricScalarAt_restrictOpen] using hSc x.val
  exact ⟨hbU, hScU, scalar_open_forms q h hb U hbU⟩

private lemma scalar_open_mass (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C CU : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (hbU : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set U)
      (q.restrictOpen U) ((g t).restrictOpen U) CU) (t : K)
    (u v : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U))) :
    scalarL2MetricFamilyMass q g hb t (scalarOpenL2Isometry q U u) (scalarOpenL2Isometry q U v) =
      scalarL2MetricFamilyMass (q.restrictOpen U) (fun r => (g r).restrictOpen U) hbU t u v := by
  have hall (p : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)) ×
      Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U))) :
      scalarL2MetricFamilyMass q g hb t
          (scalarOpenL2Isometry q U p.1) (scalarOpenL2Isometry q U p.2) =
        scalarL2MetricFamilyMass (q.restrictOpen U) (fun r => (g r).restrictOpen U) hbU t
          p.1 p.2 := by
    refine ((scalarH1ToL2_denseRange (q.restrictOpen U)).prodMap
      (scalarH1ToL2_denseRange (q.restrictOpen U))).induction_on p
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨a, b⟩
    dsimp only [Prod.map]
    have hi (z : TensorH1Compl (q.restrictOpen U) 0 0) :
        scalarH1ToL2 q (scalarOpenH1Isometry q U z) =
          scalarOpenL2Isometry q U (scalarH1ToL2 (q.restrictOpen U) z) :=
      scalarOpenH1Isometry_scalar q U z
    rw [← hi a, ← hi b, scalar_mass_h1, scalar_mass_h1]
    exact (scalar_open_forms q (g t) (hb t t.property) U (hbU t t.property) a b).1
  exact hall (u, v)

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

/-- Native positive scalar conjugate evolution retains its traces on relative open tests. -/
theorem exists_native_relative_scalar_evolution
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
    ∃ P : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
      ∃ Q : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
          timeL2 (TensorH1Compl qU 0 0) T,
        ∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
          ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
          (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (Q u t)) (J z)) ∧
          (∀ᵐ t ∂ν, ∀ z, p.deriv t z = -e (pt t) (J (Q u t)) (J z)) ∧
          (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
          (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => jU (Q u t)) ∧
          (∀ t z, mass t (L ((P u) t)) (j (J z)) = p.toFun t z) ∧
          (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
          Integrable (fun t => e (pt t) (J (Q u t)) (J (Q u t))) ν ∧
          (∀ t : Icc (0 : ℝ) T,
            mass t (L ((P u) t)) (L ((P u) t)) +
                2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (Q u r)) (J (Q u r))) ≤
              ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
          ((∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ u x) →
            (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (P u) t x) ∧
            (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ jU (Q u t) x))
 := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q qU g ν pt m e mass j jU J L
  let gU := fun t => (g t).restrictOpen U
  have ht := fun t : Icc (0 : ℝ) T => scalar_open_bounds q (g t)
    (hb t t.property) (hSc t t.property) U
  choose hb' hSc' hforms using ht
  let hbU := fun t ht => hb' ⟨t, ht⟩
  let hScU := fun t ht => hSc' ⟨t, ht⟩
  let mU := scalarMetricFamilyMass qU gU hbU
  let eU := scalarMetricFamilyEnergy qU gU hbU
  let massU := scalarL2MetricFamilyMass qU gU hbU
  have hme (t : Icc (0 : ℝ) T) (a b : TensorH1Compl qU 0 0) :
      m t (J a) (J b) = mU t a b ∧ e t (J a) (J b) = eU t a b :=
    hforms t a b
  have hi (z : TensorH1Compl qU 0 0) : j (J z) = L (jU z) :=
    scalarOpenH1Isometry_scalar q U z
  have hmass (t : Icc (0 : ℝ) T) (u v : Lp ℝ 2 (riemannianVolumeMeasure I U qU)) :
      mass t (L u) (L v) = massU t u v := scalar_open_mass q g hb U hbU t u v
  have hevol := exists_native_reversed_scalar_evolution (solutionOnRestrictOpen S U)
    (isSolutionOn_restrictOpen S hS U) hT hKS hreg hbU hScU
  change ∃ P : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
    ∃ Q : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
        timeL2 (TensorH1Compl qU 0 0) T,
      ∃ A : ℝ, 1 ≤ A ∧ ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U qU),
        ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
      ∃ p : timeH1 (TensorH1Compl qU 0 0 →L[ℝ] ℝ) T,
        p.toFun =ᵐ[ν] (fun t => mU (pt t) (Q u t)) ∧
        p.deriv =ᵐ[ν] (fun t => -eU (pt t) (Q u t)) ∧
        p.initial = (innerSL ℝ u).comp jU ∧
        (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => jU (Q u t)) ∧
        (∀ t z, massU t ((P u) t) (jU z) = p.toFun t z) ∧
        (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
        Integrable (fun t => eU (pt t) (Q u t) (Q u t)) ν ∧
        (∀ t : Icc (0 : ℝ) T,
          massU t ((P u) t) ((P u) t) +
            2 * (∫ r in (0 : ℝ)..(t : ℝ), eU (pt r) (Q u r) (Q u r)) ≤
              ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) at hevol
  obtain ⟨P, Q, A, hA1, hw⟩ := hevol
  refine ⟨P, Q, A, hA1, fun u => ?_⟩
  obtain ⟨hQ, p, hp, hd, hp0, hva, hvp, hv0, hId, hbound⟩ := hw u
  refine ⟨hQ, p, ?_, ?_, ?_, hva, ?_, hv0, ?_, ?_, ?_⟩
  · filter_upwards [hp] with t ht
    intro z
    rw [ht]
    exact (hme (pt t) (Q u t) z).1.symm
  · filter_upwards [hd] with t ht
    intro z
    rw [ht]
    exact congrArg Neg.neg (hme (pt t) (Q u t) z).2.symm
  · intro z
    rw [hp0, hi z, L.inner_map_map]
    rfl
  · intro t z
    rw [hi z, hmass]
    exact hvp t z
  · exact hId.congr (Filter.Eventually.of_forall fun t => (hme (pt t) (Q u t) (Q u t)).2.symm)
  · intro t
    have heq : (fun r => e (pt r) (J (Q u r)) (J (Q u r))) =
        (fun r => eU (pt r) (Q u r) (Q u r)) :=
      funext fun r => (hme (pt r) (Q u r) (Q u r)).2
    rw [hmass, show (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (Q u r)) (J (Q u r))) =
      (∫ r in (0 : ℝ)..(t : ℝ), eU (pt r) (Q u r) (Q u r)) from congrArg
        (fun a : ℝ → ℝ => ∫ r in (0 : ℝ)..(t : ℝ), a r) heq]
    exact hbound t
  · intro hu
    have hpos : ∀ t : Icc (0 : ℝ) T,
        ∀ᵐ x ∂riemannianVolumeMeasure I U qU, 0 ≤ (P u) t x :=
      scalar_positive_of_trace (solutionOnRestrictOpen S U) (isSolutionOn_restrictOpen S hS U)
        hT hKS hreg hbU hScU u (Q u) p (P u) hp hd hp0 hvp hu
    refine ⟨hpos, ?_⟩
    filter_upwards [hva] with t ht
    rw [← ht]
    exact hpos (pt t)

end DifferentialGeometry.PDE.RicciFlow
