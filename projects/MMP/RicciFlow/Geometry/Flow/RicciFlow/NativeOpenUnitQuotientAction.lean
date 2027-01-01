/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenQuotientAction
import RicciFlow.Analysis.Sobolev.NativeWeightedVectorSource
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import RicciFlow.Geometry.Flow.RicciFlow.NativeVectorQuotientRate
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import RicciFlow.Geometry.Flow.RicciFlow.VectorMovingWeight
import RicciFlow.Geometry.Flow.RicciFlow.VectorH1Evolution
import RicciFlow.Analysis.Parabolic.TimeSobolev.WeakMovingMassEnergy

/-! # Normalized actual open-domain unit-test quotient action -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
private local instance completeModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance manifoldOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

private local instance manifoldTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

omit [I.Boundaryless] in
private lemma initial_mass (g : ℝ → SmoothRiemannianMetric I M) {c T C : ℝ}
    (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (g c) (g (c - t)) C)
    (a b : TensorL2 1 0 (g c)) :
    vectorL2FamilyMass (g c) (fun t => g (c - t)) hb ⟨0, le_rfl, hT.le⟩ a b =
      ⟪a, b⟫_ℝ := by
  have hi (r : ℝ) (V W : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
      ⟪(compactTangentTensorEquiv (g r) V : TensorL2 1 0 (g r)),
        (compactTangentTensorEquiv (g r) W : TensorL2 1 0 (g r))⟫_ℝ =
        ∫ x, (g r).inner x (V.val x) (W.val x) ∂riemannianVolumeMeasure I M (g r) :=
    inner_vectorCoreToTensor (g r) (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support V W
  refine (denseRange_compactTangentTensorL2 (g c)).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro V
  refine (denseRange_compactTangentTensorL2 (g c)).induction_on b
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro W
  have hp : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  change ⟪vectorL2MetricEquiv (g c) (g (c - 0)) (hb 0 hp) _,
      vectorL2MetricEquiv (g c) (g (c - 0)) (hb 0 hp) _⟫_ℝ = _
  rw [vectorL2MetricEquiv_tangent, vectorL2MetricEquiv_tangent, hi, hi]
  exact congrArg (fun r => ∫ x, (g r).inner x (V.val x) (W.val x)
    ∂riemannianVolumeMeasure I M (g r)) (sub_zero c)

private lemma row_restrict (g : SmoothRiemannianMetric I M)
    (k : M → ℝ) (hpos : ∀ x, 0 ≤ k x)
    (hk : Integrable k (riemannianVolumeMeasure I M g))
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] :
    Integrable (fun x : U => k (x : M)) (riemannianVolumeMeasure I U (g.restrictOpen U)) ∧
    (∫ x : U, k (x : M) ∂riemannianVolumeMeasure I U (g.restrictOpen U)) ≤
      ∫ x, k x ∂riemannianVolumeMeasure I M g := by
  have hv : MeasurableEmbedding (Subtype.val : U → M) := U.isOpenEmbedding'.measurableEmbedding
  refine ⟨?_, ?_⟩
  · apply (hv.integrable_map_iff (g := k)
      (μ := riemannianVolumeMeasure I U (g.restrictOpen U))).mp
    rw [map_riemannianVolumeMeasure_restrictOpen g U]
    exact hk.restrict
  · calc
      _ = ∫ x in (U : Set M), k x ∂riemannianVolumeMeasure I M g := by
        rw [← map_riemannianVolumeMeasure_restrictOpen g U, hv.integral_map]
      _ ≤ ∫ x, k x ∂riemannianVolumeMeasure I M g :=
        setIntegral_le_integral hk (ae_of_all _ hpos)

private lemma lift_unit_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    {c : ℝ}
    (hk0 : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hmass : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    {T C B KR KS : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set U) ((S.family.metric c).restrictOpen U)
        ((S.family.metric (c - t)).restrictOpen U) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound ((S.family.metric c).restrictOpen U)
        ((S.family.metric (c - t)).restrictOpen U) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor ((S.family.metric (c - t)).restrictOpen U) x v v| ≤
        KR * ((S.family.metric (c - t)).restrictOpen U).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      |metricScalarAt ((S.family.metric (c - t)).restrictOpen U) x| ≤ KS)
    (hPackage :
    let q := (S.family.metric c).restrictOpen U
    let g := fun t => (S.family.metric (c - t)).restrictOpen U
    let pt := projIcc 0 T hT.le
    let i := TensorH1ComplToTensorL2 q 1 0
    let κ : Icc (0 : ℝ) T → C^∞⟮I, U; ℝ⟯ := fun t =>
      ⟨fun x : U => k (c - t) (x : M),
        (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
    let ψ := fun p : ℝ × U => (k (c - p.1) (p.2 : M))⁻¹
    let δ := fun p : ℝ × U => deriv (fun r => ψ (r, p.2)) p.1
    ∃ Ak : ℝ, ∃ hAk : 0 ≤ Ak,
    ∃ hak : ∀ t : Icc (0 : ℝ) T, ∀ x, |κ t x| ≤ Ak,
    ∃ A₁ B₁ C₁ D₁ : ℝ, ∃ hA₁ : 0 ≤ A₁, ∃ hB₁ : 0 ≤ B₁,
    ∃ hC₁ : 0 ≤ C₁, ∃ hD₁ : 0 ≤ D₁,
    ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ψ (t, x)),
    ∃ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => δ (t, x)),
    ∃ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |ψ (t, x)| ≤ A₁,
    ∃ hb₁ : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => ψ (t, y)) x)
        (gradFun q (fun y => ψ (t, y)) x)) ≤ B₁,
    ∃ hc : ∀ t : Icc (0 : ℝ) T, ∀ x, |δ (t, x)| ≤ C₁,
    ∃ hdg : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => δ (t, y)) x)
        (gradFun q (fun y => δ (t, y)) x)) ≤ D₁,
    let W := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => ψ (t, x)) (hs t) A₁ B₁ hA₁ hB₁ (ha t) (hb₁ t)
    let V := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => δ (t, x)) (hd t) C₁ D₁ hC₁ hD₁ (hc t) (hdg t)
    let L := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => ψ (t, x)) (hs t) A₁ hA₁ (ha t)
    let Ld := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => δ (t, x)) (hd t) C₁ hC₁ (hc t)
    let J₀ := vectorL2FamilyMass q g hb
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc
    let J := fun t => (J₀ t).comp (L t)
    let R := fun t => (R₀ t).comp (L t) + (J₀ t).comp (Ld t)
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let F := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv q (g t)
      (hb t t.property) (hA t t.property)
    let Diss := fun (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) =>
      let b := F t (W t a)
      ⟪tensor11L2Mul (g t) (κ t) (κ t).contMDiff Ak hAk (hak t)
          (tensorCovGradL2Compl (g t) 1 0 b), tensorCovGradL2Compl (g t) 1 0 b⟫_ℝ
    ∃ P : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
    ∃ Q : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
    ∃ N : ℝ, 1 ≤ N ∧ ∀ u : TensorL2 1 0 q,
      ‖Q u‖ ^ 2 ≤ N * ‖u‖ ^ 2 ∧
      (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
      (fun t => (P u) (pt t)) =ᵐ[timeMeasure T] (fun t => i (Q u t)) ∧
      ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
        (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = J t ((P u) t) (i z)) ∧
        p.deriv =ᵐ[timeMeasure T]
          (fun t => (m (pt t) (Q u t)).comp (V (pt t)) +
            (f (pt t) (Q u t)).comp (W (pt t))) ∧
        let Energy := fun t => J (pt t) ((P u) (pt t)) ((P u) (pt t))
        let Rate := fun t =>
          2 * (m (pt t) (Q u t) (V (pt t) (Q u t)) +
            f (pt t) (Q u t) (W (pt t) (Q u t))) -
          R (pt t) (i (Q u t)) (i (Q u t))
        AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
        Energy 0 = J ⟨0, le_rfl, hT.le⟩ u u ∧
        Integrable Rate (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T, HasDerivAt Energy (Rate t) t) ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
          Energy t - Energy s = ∫ r in s..t, Rate r) ∧
        (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Energy t) ∧
        (∀ r, 0 ≤ Diss (pt r) (Q u r)) ∧
        Integrable (fun r => Diss (pt r) (Q u r)) (timeMeasure T) ∧
        (∀ r, Rate r = -2 * Diss (pt r) (Q u r)) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) =
            J ⟨0, le_rfl, hT.le⟩ u u ∧
          (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤
            (1 / 2 : ℝ) * J ⟨0, le_rfl, hT.le⟩ u u) :
    let q := (S.family.metric c).restrictOpen U
    let g := fun t => (S.family.metric (c - t)).restrictOpen U
    let pt := projIcc 0 T hT.le
    let i := TensorH1ComplToTensorL2 q 1 0
    let κ : Icc (0 : ℝ) T → C^∞⟮I, U; ℝ⟯ := fun t =>
      ⟨fun x : U => k (c - t) (x : M),
        (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
    let ψ := fun p : ℝ × U => (k (c - p.1) (p.2 : M))⁻¹
    let δ := fun p : ℝ × U => deriv (fun r => ψ (r, p.2)) p.1
    ∃ Ak : ℝ, ∃ hAk : 0 ≤ Ak,
    ∃ hak : ∀ t : Icc (0 : ℝ) T, ∀ x, |κ t x| ≤ Ak,
    ∃ A₁ B₁ C₁ D₁ : ℝ, ∃ hA₁ : 0 ≤ A₁, ∃ hB₁ : 0 ≤ B₁,
    ∃ hC₁ : 0 ≤ C₁, ∃ hD₁ : 0 ≤ D₁,
    ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ψ (t, x)),
    ∃ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => δ (t, x)),
    ∃ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |ψ (t, x)| ≤ A₁,
    ∃ hb₁ : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => ψ (t, y)) x)
        (gradFun q (fun y => ψ (t, y)) x)) ≤ B₁,
    ∃ hc : ∀ t : Icc (0 : ℝ) T, ∀ x, |δ (t, x)| ≤ C₁,
    ∃ hdg : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => δ (t, y)) x)
        (gradFun q (fun y => δ (t, y)) x)) ≤ D₁,
    let W := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => ψ (t, x)) (hs t) A₁ B₁ hA₁ hB₁ (ha t) (hb₁ t)
    let V := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => δ (t, x)) (hd t) C₁ D₁ hC₁ hD₁ (hc t) (hdg t)
    let L := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => ψ (t, x)) (hs t) A₁ hA₁ (ha t)
    let Ld := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => δ (t, x)) (hd t) C₁ hC₁ (hc t)
    let J₀ := vectorL2FamilyMass q g hb
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc
    let J := fun t => (J₀ t).comp (L t)
    let R := fun t => (R₀ t).comp (L t) + (J₀ t).comp (Ld t)
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let F := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv q (g t)
      (hb t t.property) (hA t t.property)
    let Diss := fun (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) =>
      let b := F t (W t a)
      ⟪tensor11L2Mul (g t) (κ t) (κ t).contMDiff Ak hAk (hak t)
          (tensorCovGradL2Compl (g t) 1 0 b), tensorCovGradL2Compl (g t) 1 0 b⟫_ℝ
    ∃ P : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
    ∃ Q : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
    ∃ N : ℝ, 1 ≤ N ∧ (∀ u : TensorL2 1 0 q,
      ‖Q u‖ ^ 2 ≤ N * ‖u‖ ^ 2 ∧
      (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
      (fun t => (P u) (pt t)) =ᵐ[timeMeasure T] (fun t => i (Q u t)) ∧
      ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
        (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = J t ((P u) t) (i z)) ∧
        p.deriv =ᵐ[timeMeasure T]
          (fun t => (m (pt t) (Q u t)).comp (V (pt t)) +
            (f (pt t) (Q u t)).comp (W (pt t))) ∧
        let Energy := fun t => J (pt t) ((P u) (pt t)) ((P u) (pt t))
        let Rate := fun t =>
          2 * (m (pt t) (Q u t) (V (pt t) (Q u t)) +
            f (pt t) (Q u t) (W (pt t) (Q u t))) -
          R (pt t) (i (Q u t)) (i (Q u t))
        AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
        Energy 0 = J ⟨0, le_rfl, hT.le⟩ u u ∧
        Integrable Rate (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T, HasDerivAt Energy (Rate t) t) ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
          Energy t - Energy s = ∫ r in s..t, Rate r) ∧
        (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Energy t) ∧
        (∀ r, 0 ≤ Diss (pt r) (Q u r)) ∧
        Integrable (fun r => Diss (pt r) (Q u r)) (timeMeasure T) ∧
        (∀ r, Rate r = -2 * Diss (pt r) (Q u r)) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) =
            J ⟨0, le_rfl, hT.le⟩ u u ∧
          (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤
            (1 / 2 : ℝ) * J ⟨0, le_rfl, hT.le⟩ u u) ∧
    ∀ (Z : ∀ x : U, TangentSpace I x),
      @Measurable U (TangentBundle I U) (borel U) (borel (TangentBundle I U))
        (fun x => (⟨x, Z x⟩ : TangentBundle I U)) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U q, q.inner x (Z x) (Z x) ≤ 1) →
      ∃ u : TensorL2 1 0 q,
        (∀ V : compactlySupportedSmoothTangentSections (I := I) (M := U),
          Integrable (fun x : U => k c (x : M) * q.inner x (Z x) (V.val x))
            (riemannianVolumeMeasure I U q) ∧
          ⟪u, (compactTangentTensorEquiv q V : TensorL2 1 0 q)⟫_ℝ =
            ∫ x : U, k c (x : M) * q.inner x (Z x) (V.val x)
              ∂riemannianVolumeMeasure I U q) ∧
        J ⟨0, le_rfl, hT.le⟩ u u ≤ 1 ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          J (pt t) ((P u) (pt t)) ((P u) (pt t)) ≤ 1 ∧
          (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤ (1 / 2 : ℝ)
 := by
  intro q g pt i κ ψ δ
  obtain ⟨Ak, hAk, hak, A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁,
      hs, hd, ha, hb₁, hc, hdg, hOld⟩ := hPackage
  refine ⟨Ak, hAk, hak, A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁,
    hs, hd, ha, hb₁, hc, hdg, ?_⟩
  intro W V L Ld J₀ R₀ J R m f F Diss
  obtain ⟨P, Q, N, hN, hPQ⟩ := hOld
  refine ⟨P, Q, N, hN, hPQ, ?_⟩
  intro Z hZ hunit
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hcp : c ∈ D.regular := by simpa only [sub_zero] using hreg 0 t₀.property
  have hkpos : ∀ x : U, 0 < κ t₀ x := fun x => by
    change 0 < k (c - 0) (x : M)
    simpa only [sub_zero] using hpos c hcp (x : M)
  have hrow := row_restrict (S.family.metric c) (k c)
    (fun x => (hpos c hcp x).le) hk0 U
  have hkU : Integrable (κ t₀) (riemannianVolumeMeasure I U q) := by
    change Integrable (fun x : U => k (c - 0) (x : M))
      (riemannianVolumeMeasure I U ((S.family.metric c).restrictOpen U))
    simpa only [sub_zero] using hrow.1
  have hmU : (∫ x : U, κ t₀ x ∂riemannianVolumeMeasure I U q) ≤ 1 := by
    change (∫ x : U, k (c - 0) (x : M)
      ∂riemannianVolumeMeasure I U ((S.family.metric c).restrictOpen U)) ≤ 1
    simpa only [sub_zero] using hrow.2.trans hmass
  obtain ⟨u, ⟨hu, _, hEu⟩, _⟩ := exists_unique_native_weighted_vector_source
    q (κ t₀) hkpos hkU Ak A₁ hAk hA₁ (hak t₀) (ha t₀) Z hZ hunit
  have heJ : J t₀ u u = ⟪L t₀ u, u⟫_ℝ :=
    initial_mass (fun r => (S.family.metric r).restrictOpen U) hT hb (L t₀ u) u
  have hE0 : J t₀ u u ≤ 1 := by
    rw [heJ]
    exact hEu.trans hmU
  refine ⟨u, ?_, hE0, ?_⟩
  · intro V
    have hh := hu V
    change Integrable (fun x : U => k (c - 0) (x : M) * q.inner x (Z x) (V.val x))
      (riemannianVolumeMeasure I U q) ∧
      ⟪u, (compactTangentTensorEquiv q V : TensorL2 1 0 q)⟫_ℝ =
        ∫ x : U, k (c - 0) (x : M) * q.inner x (Z x) (V.val x)
          ∂riemannianVolumeMeasure I U q at hh
    simpa only [sub_zero] using hh
  · intro t ht
    obtain ⟨_, _, _, p, _, _, hE⟩ := hPQ u
    obtain ⟨_, _, _, _, _, _, _, hD, _, _, hid⟩ := hE
    have hh := hid t ht
    have hI : 0 ≤ ∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r) :=
      intervalIntegral.integral_nonneg_of_forall ht.1 hD
    constructor
    · linarith only [hh.1, hI, hE0]
    · exact hh.2.trans (by nlinarith only [hE0])


theorem exists_native_open_unit_quotient_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c : ℝ}
    (hk0 : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hmass : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1)
    {K : Set M} (hK : IsCompact K)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (hUK : (U : Set M) ⊆ K)
    {T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set U) ((S.family.metric c).restrictOpen U)
        ((S.family.metric (c - t)).restrictOpen U) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound ((S.family.metric c).restrictOpen U)
        ((S.family.metric (c - t)).restrictOpen U) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor ((S.family.metric (c - t)).restrictOpen U) x v v| ≤
        KR * ((S.family.metric (c - t)).restrictOpen U).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      |metricScalarAt ((S.family.metric (c - t)).restrictOpen U) x| ≤ KS) :
    let q := (S.family.metric c).restrictOpen U
    let g := fun t => (S.family.metric (c - t)).restrictOpen U
    let pt := projIcc 0 T hT.le
    let i := TensorH1ComplToTensorL2 q 1 0
    let κ : Icc (0 : ℝ) T → C^∞⟮I, U; ℝ⟯ := fun t =>
      ⟨fun x : U => k (c - t) (x : M),
        (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
    let ψ := fun p : ℝ × U => (k (c - p.1) (p.2 : M))⁻¹
    let δ := fun p : ℝ × U => deriv (fun r => ψ (r, p.2)) p.1
    ∃ Ak : ℝ, ∃ hAk : 0 ≤ Ak,
    ∃ hak : ∀ t : Icc (0 : ℝ) T, ∀ x, |κ t x| ≤ Ak,
    ∃ A₁ B₁ C₁ D₁ : ℝ, ∃ hA₁ : 0 ≤ A₁, ∃ hB₁ : 0 ≤ B₁,
    ∃ hC₁ : 0 ≤ C₁, ∃ hD₁ : 0 ≤ D₁,
    ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ψ (t, x)),
    ∃ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => δ (t, x)),
    ∃ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |ψ (t, x)| ≤ A₁,
    ∃ hb₁ : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => ψ (t, y)) x)
        (gradFun q (fun y => ψ (t, y)) x)) ≤ B₁,
    ∃ hc : ∀ t : Icc (0 : ℝ) T, ∀ x, |δ (t, x)| ≤ C₁,
    ∃ hdg : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => δ (t, y)) x)
        (gradFun q (fun y => δ (t, y)) x)) ≤ D₁,
    let W := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => ψ (t, x)) (hs t) A₁ B₁ hA₁ hB₁ (ha t) (hb₁ t)
    let V := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => δ (t, x)) (hd t) C₁ D₁ hC₁ hD₁ (hc t) (hdg t)
    let L := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => ψ (t, x)) (hs t) A₁ hA₁ (ha t)
    let Ld := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => δ (t, x)) (hd t) C₁ hC₁ (hc t)
    let J₀ := vectorL2FamilyMass q g hb
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc
    let J := fun t => (J₀ t).comp (L t)
    let R := fun t => (R₀ t).comp (L t) + (J₀ t).comp (Ld t)
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let F := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv q (g t)
      (hb t t.property) (hA t t.property)
    let Diss := fun (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) =>
      let b := F t (W t a)
      ⟪tensor11L2Mul (g t) (κ t) (κ t).contMDiff Ak hAk (hak t)
          (tensorCovGradL2Compl (g t) 1 0 b), tensorCovGradL2Compl (g t) 1 0 b⟫_ℝ
    ∃ P : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
    ∃ Q : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
    ∃ N : ℝ, 1 ≤ N ∧ (∀ u : TensorL2 1 0 q,
      ‖Q u‖ ^ 2 ≤ N * ‖u‖ ^ 2 ∧
      (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
      (fun t => (P u) (pt t)) =ᵐ[timeMeasure T] (fun t => i (Q u t)) ∧
      ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
        (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = J t ((P u) t) (i z)) ∧
        p.deriv =ᵐ[timeMeasure T]
          (fun t => (m (pt t) (Q u t)).comp (V (pt t)) +
            (f (pt t) (Q u t)).comp (W (pt t))) ∧
        let Energy := fun t => J (pt t) ((P u) (pt t)) ((P u) (pt t))
        let Rate := fun t =>
          2 * (m (pt t) (Q u t) (V (pt t) (Q u t)) +
            f (pt t) (Q u t) (W (pt t) (Q u t))) -
          R (pt t) (i (Q u t)) (i (Q u t))
        AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
        Energy 0 = J ⟨0, le_rfl, hT.le⟩ u u ∧
        Integrable Rate (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T, HasDerivAt Energy (Rate t) t) ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
          Energy t - Energy s = ∫ r in s..t, Rate r) ∧
        (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Energy t) ∧
        (∀ r, 0 ≤ Diss (pt r) (Q u r)) ∧
        Integrable (fun r => Diss (pt r) (Q u r)) (timeMeasure T) ∧
        (∀ r, Rate r = -2 * Diss (pt r) (Q u r)) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) =
            J ⟨0, le_rfl, hT.le⟩ u u ∧
          (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤
            (1 / 2 : ℝ) * J ⟨0, le_rfl, hT.le⟩ u u) ∧
    ∀ (Z : ∀ x : U, TangentSpace I x),
      @Measurable U (TangentBundle I U) (borel U) (borel (TangentBundle I U))
        (fun x => (⟨x, Z x⟩ : TangentBundle I U)) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U q, q.inner x (Z x) (Z x) ≤ 1) →
      ∃ u : TensorL2 1 0 q,
        (∀ V : compactlySupportedSmoothTangentSections (I := I) (M := U),
          Integrable (fun x : U => k c (x : M) * q.inner x (Z x) (V.val x))
            (riemannianVolumeMeasure I U q) ∧
          ⟪u, (compactTangentTensorEquiv q V : TensorL2 1 0 q)⟫_ℝ =
            ∫ x : U, k c (x : M) * q.inner x (Z x) (V.val x)
              ∂riemannianVolumeMeasure I U q) ∧
        J ⟨0, le_rfl, hT.le⟩ u u ≤ 1 ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          J (pt t) ((P u) (pt t)) ((P u) (pt t)) ≤ 1 ∧
          (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤ (1 / 2 : ℝ)
 := by
  apply lift_unit_action S k hpos hk0 hmass U hT hreg hb hA hR hSc
  exact exists_native_open_quotient_action S hS k hk hpos hheat hK U hUK hT hKR hKS
    hreg hb hA hR hSc

end DifferentialGeometry.PDE.RicciFlow
