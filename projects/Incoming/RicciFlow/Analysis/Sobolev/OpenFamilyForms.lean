/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.OpenCurvatureForms
import RicciFlow.Analysis.Sobolev.VectorL2FamilyMass
import RicciFlow.Analysis.Sobolev.ScalarFiniteL2Source

/-! # Native moving family forms under open extension -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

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

/-- Actual moving forms agree under native extension on every open submanifold. -/
theorem exists_native_open_family_forms
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B KR KS : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let qU := q.restrictOpen U
    let gU := fun t => (g t).restrictOpen U
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let Ls := scalarOpenL2Isometry q U
    ∃ (hbU : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set U) qU (gU t) C)
      (hAU : ∀ t ∈ K, VectorConnectionBound qU (gU t) B)
      (hRU : ∀ t ∈ K, ∀ (x : U) (v : TangentSpace I x),
        |ricciTensor (gU t) x v v| ≤ KR * (gU t).inner x v v)
      (_ : ∀ t ∈ K, ∀ x : U, |metricScalarAt (gU t) x| ≤ KS),
      (∀ (t : K) (a b : TensorH1Compl qU 1 0),
        vectorMetricFamilyMass q g hb hA t (Jv a) (Jv b) =
          vectorMetricFamilyMass qU gU hbU hAU t a b ∧
        vectorMetricFamilyEnergy q g hb hA t (Jv a) (Jv b) =
          vectorMetricFamilyEnergy qU gU hbU hAU t a b ∧
        vectorMetricFamilyRicci q g hb hA hR t (Jv a) (Jv b) =
          vectorMetricFamilyRicci qU gU hbU hAU hRU t a b ∧
        vectorMetricFamilyFlux q g hb hA hR t (Jv a) (Jv b) =
          vectorMetricFamilyFlux qU gU hbU hAU hRU t a b) ∧
      (∀ (t : K) (a b : TensorH1Compl qU 0 0),
        scalarMetricFamilyMass q g hb t (Js a) (Js b) =
          scalarMetricFamilyMass qU gU hbU t a b ∧
        scalarMetricFamilyEnergy q g hb t (Js a) (Js b) =
          scalarMetricFamilyEnergy qU gU hbU t a b) ∧
      (∀ (t : K) (u v : Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
        scalarL2MetricFamilyMass q g hb t (Ls u) (Ls v) =
          scalarL2MetricFamilyMass qU gU hbU t u v) ∧
      (∀ L : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q,
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
          ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
            (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
            L (compactTangentTensorEquiv qU X) =
              (compactTangentTensorEquiv q Y : TensorL2 1 0 q)) →
        ∀ (t : K) (u v : TensorL2 1 0 qU),
          vectorL2FamilyMass q g hb t (L u) (L v) =
            vectorL2FamilyMass qU gU hbU t u v ∧
          ‖vectorL2MetricEquiv q (g t) (hb t t.property) (L u)‖ =
            ‖vectorL2MetricEquiv qU (gU t) (hbU t t.property) u‖)
 := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ qU gU Jv Js Ls
  have ht := fun t : K => relative_metric_forms q (g t)
    (hb t t.property) (hA t t.property) (hR t t.property) (hSc t t.property) U
  choose hb' hA' hR' hSc' hf using ht
  let hbU := fun t ht => hb' ⟨t, ht⟩
  let hAU := fun t ht => hA' ⟨t, ht⟩
  let hRU := fun t ht => hR' ⟨t, ht⟩
  let hScU := fun t ht => hSc' ⟨t, ht⟩
  refine ⟨hbU, hAU, hRU, hScU, ?_, ?_, ?_, ?_⟩
  · intro t a b
    exact ⟨(hf t a b).1, (hf t a b).2.1, (hf t a b).2.2,
      congrArg₂ (· - ·) (hf t a b).2.2 (hf t a b).2.1⟩
  · intro t a b
    exact scalar_open_forms q (g t) (hb t t.property) U (hbU t t.property) a b
  · exact scalar_open_mass q g hb U hbU
  · intro L hL t u v
    have he := l2_open_pairings q (g t) (hb t t.property) U (hbU t t.property) L hL u v
    exact ⟨he.2, he.1⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
