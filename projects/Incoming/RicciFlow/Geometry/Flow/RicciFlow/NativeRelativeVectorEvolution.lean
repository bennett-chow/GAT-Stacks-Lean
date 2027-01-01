/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorH1Evolution
import RicciFlow.Analysis.Sobolev.OpenCurvatureForms
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-! # Native vector evolution on relative open-domain tests -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

omit [I.Boundaryless] in
private lemma l2_open_transport (g h : SmoothRiemannianMetric I M) {C CU : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U]
    (hbU : MetricUniformEquivalentOn (univ : Set U) (g.restrictOpen U) (h.restrictOpen U) CU)
    (L : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hL : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
        L (compactTangentTensorEquiv (g.restrictOpen U) X) =
          (compactTangentTensorEquiv g Y : TensorL2 1 0 g))
    (K : TensorL2 1 0 (h.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 h)
    (hK : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
        K (compactTangentTensorEquiv (h.restrictOpen U) X) =
          (compactTangentTensorEquiv h Y : TensorL2 1 0 h))
    (u : TensorL2 1 0 (g.restrictOpen U)) :
    vectorL2MetricEquiv g h hb (L u) =
      K (vectorL2MetricEquiv (g.restrictOpen U) (h.restrictOpen U) hbU u) := by
  refine (denseRange_compactTangentTensorL2 (g.restrictOpen U)).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  obtain ⟨Y, hY, heY⟩ := hL X
  obtain ⟨Z, hZ, heZ⟩ := hK X
  have hyz : Y = Z := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    exact (hY x).trans (hZ x).symm
  rw [heY, vectorL2MetricEquiv_tangent, vectorL2MetricEquiv_tangent, heZ, hyz]

private lemma l2_open_pairings (g h : SmoothRiemannianMetric I M) {C CU : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U]
    (hbU : MetricUniformEquivalentOn (univ : Set U) (g.restrictOpen U) (h.restrictOpen U) CU)
    (L : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hL : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
        L (compactTangentTensorEquiv (g.restrictOpen U) X) =
          (compactTangentTensorEquiv g Y : TensorL2 1 0 g))
    : ∀ u v : TensorL2 1 0 (g.restrictOpen U),
      ‖vectorL2MetricEquiv g h hb (L u)‖ =
        ‖vectorL2MetricEquiv (g.restrictOpen U) (h.restrictOpen U) hbU u‖ ∧
      ⟪vectorL2MetricEquiv g h hb (L u), vectorL2MetricEquiv g h hb (L v)⟫_ℝ =
        ⟪vectorL2MetricEquiv (g.restrictOpen U) (h.restrictOpen U) hbU u,
          vectorL2MetricEquiv (g.restrictOpen U) (h.restrictOpen U) hbU v⟫_ℝ := by
  obtain ⟨K, hK, _⟩ := exists_unique_native_vector_open_extension h U
  have he := l2_open_transport g h hb U hbU L hL K hK.1
  intro u v
  rw [he u, he v, K.norm_map, K.inner_map_map]
  exact ⟨rfl, rfl⟩

private lemma relative_metric_forms (q h : SmoothRiemannianMetric I M) {C B KR KS : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) (hA : VectorConnectionBound q h B)
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor h x v v| ≤ KR * h.inner x v v)
    (hSc : ∀ x : M, |metricScalarAt h x| ≤ KS) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U] :
    ∃ (hbU : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (h.restrictOpen U) C)
      (hAU : VectorConnectionBound (q.restrictOpen U) (h.restrictOpen U) B)
      (hRU : ∀ (x : U) (v : TangentSpace I x),
        |ricciTensor (h.restrictOpen U) x v v| ≤ KR * (h.restrictOpen U).inner x v v)
      (_ : ∀ x : U, |metricScalarAt (h.restrictOpen U) x| ≤ KS),
      let F := vectorH1MetricEquiv q h hb hA
      let FU := vectorH1MetricEquiv (q.restrictOpen U) (h.restrictOpen U) hbU hAU
      let J := vectorOpenH1Isometry q U
      let i := TensorH1ComplToTensorL2 h 1 0
      let iU := TensorH1ComplToTensorL2 (h.restrictOpen U) 1 0
      ∀ a b, ⟪i (F (J a)), i (F (J b))⟫_ℝ = ⟪iU (FU a), iU (FU b)⟫_ℝ ∧
        vectorH1Energy h (F (J a)) (F (J b)) = vectorH1Energy (h.restrictOpen U) (FU a) (FU b) ∧
        vectorL2RicciForm h hR (i (F (J a))) (i (F (J b))) =
          vectorL2RicciForm (h.restrictOpen U) hRU (iU (FU a)) (iU (FU b)) := by
  obtain ⟨hbU, hAU, hv, _hs, hme, _hscalar⟩ := exists_native_open_metric_transport q h hb hA U
  obtain ⟨hRU, hScU, hc⟩ := exists_native_open_adjoint_forms h hR hSc U
  refine ⟨hbU, hAU, hRU, hScU, ?_⟩
  dsimp only
  intro a b
  refine ⟨(hme a b).1, (hme a b).2, ?_⟩
  rw [hv a, hv b]
  exact (hc _ _).1

/-- Actual open-domain evolution satisfies the native ambient weak forms on relative tests. -/
theorem exists_native_relative_vector_evolution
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
    let F := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hb t t.property)
    let e := vectorMetricFamilyEnergy q g hb hA
    ∃ L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv qU X) = (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) ∧
      (∀ z, j (J z) = L (jU z)) ∧
      ∃ P : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
        ∃ Q : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
          ∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 qU,
            ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
          ∃ p : timeH1 (TensorH1Compl qU 1 0 →L[ℝ] ℝ) T,
            (∀ᵐ t ∂ν, ∀ z, p.toFun t z = m (pt t) (J (Q u t)) (J z)) ∧
            (∀ᵐ t ∂ν, ∀ z, p.deriv t z = f (pt t) (J (Q u t)) (J z)) ∧
            (∀ z, p.initial z = ⟪L u, j (J z)⟫_ℝ) ∧
            (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => jU (Q u t)) ∧
            (∀ t z, vectorL2FamilyMass q g hb t (L ((P u) t)) (j (J z)) = p.toFun t z) ∧
            (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
            Integrable (fun t => e (pt t) (J (Q u t)) (J (Q u t))) ν ∧
            (∀ t : Icc (0 : ℝ) T,
              ‖F t (L ((P u) t))‖ ^ 2 +
                  2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (Q u r)) (J (Q u r))) ≤
                ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))
 := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q qU g ν pt m f j jU J F e
  have ht := fun t : Icc (0 : ℝ) T => relative_metric_forms q (g t)
    (hb t t.property) (hA t t.property) (hR t t.property) (hSc t t.property) U
  choose hb' hA' hR' hSc' hforms using ht
  let hbU := fun t ht => hb' ⟨t, ht⟩
  let hAU := fun t ht => hA' ⟨t, ht⟩
  let hRU := fun t ht => hR' ⟨t, ht⟩
  let hScU := fun t ht => hSc' ⟨t, ht⟩
  let gU := fun t => (g t).restrictOpen U
  let mU := vectorMetricFamilyMass qU gU hbU hAU
  let eU := vectorMetricFamilyEnergy qU gU hbU hAU
  let fU := vectorMetricFamilyFlux qU gU hbU hAU hRU
  have hme (t : Icc (0 : ℝ) T) (a b : TensorH1Compl qU 1 0) :
      m t (J a) (J b) = mU t a b ∧ e t (J a) (J b) = eU t a b :=
    ⟨(hforms t a b).1, (hforms t a b).2.1⟩
  have hf (t : Icc (0 : ℝ) T) (a b : TensorH1Compl qU 1 0) :
      f t (J a) (J b) = fU t a b :=
    congrArg₂ (· - ·) (hforms t a b).2.2 (hforms t a b).2.1
  obtain ⟨L, hL, _⟩ := exists_unique_native_vector_open_extension q U
  have hi (z : TensorH1Compl qU 1 0) : j (J z) = L (jU z) :=
    ((exists_unique_native_vector_open_H1_extension q U).choose_spec.1.2 L hL.1).1 z
  let FU := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv qU (gU t) (hbU t t.property)
  have hpairs := fun t : Icc (0 : ℝ) T =>
    l2_open_pairings q (g t) (hb t t.property) U (hbU t t.property) L hL.1
  have hn (t : Icc (0 : ℝ) T) (u : TensorL2 1 0 qU) : ‖F t (L u)‖ = ‖FU t u‖ :=
    (hpairs t u u).1
  have hmass (t : Icc (0 : ℝ) T) (u v : TensorL2 1 0 qU) :
      vectorL2FamilyMass q g hb t (L u) (L v) = vectorL2FamilyMass qU gU hbU t u v :=
    (hpairs t u v).2
  have hevol := exists_native_vector_h1_evolution
    (solutionOnRestrictOpen S U) (isSolutionOn_restrictOpen S hS U)
    hT hKR hKS hreg hbU hAU hRU hScU
  change ∃ P : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
    ∃ Q : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
      ∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 qU,
        ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
      ∃ p : timeH1 (TensorH1Compl qU 1 0 →L[ℝ] ℝ) T,
        p.toFun =ᵐ[ν] (fun t => mU (pt t) (Q u t)) ∧
        p.deriv =ᵐ[ν] (fun t => fU (pt t) (Q u t)) ∧
        p.initial = (innerSL ℝ u).comp jU ∧
        (fun t => (P u) (pt t)) =ᵐ[ν] (fun t => jU (Q u t)) ∧
        (∀ t z, vectorL2FamilyMass qU gU hbU t ((P u) t) (jU z) = p.toFun t z) ∧
        (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
        Integrable (fun t => eU (pt t) (Q u t) (Q u t)) ν ∧
        (∀ t : Icc (0 : ℝ) T,
          ‖FU t ((P u) t)‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..(t : ℝ), eU (pt r) (Q u r) (Q u r)) ≤
            ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) at hevol
  obtain ⟨P, Q, A, hA1, hw⟩ := hevol
  refine ⟨L, hL.1, hi, P, Q, A, hA1, fun u => ?_⟩
  obtain ⟨hQ, p, hp, hd, hp0, hva, hvp, hv0, hId, hbound⟩ := hw u
  refine ⟨hQ, p, ?_, ?_, ?_, hva, ?_, hv0, ?_, ?_⟩
  · filter_upwards [hp] with t ht
    intro z
    rw [ht]
    exact (hme (pt t) (Q u t) z).1.symm
  · filter_upwards [hd] with t ht
    intro z
    rw [ht]
    exact (hf (pt t) (Q u t) z).symm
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
    rw [hn, show (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (Q u r)) (J (Q u r))) =
      (∫ r in (0 : ℝ)..(t : ℝ), eU (pt r) (Q u r) (Q u r)) from congrArg
        (fun a : ℝ → ℝ => ∫ r in (0 : ℝ)..(t : ℝ), a r) heq]
    exact hbound t

end DifferentialGeometry.PDE.RicciFlow
