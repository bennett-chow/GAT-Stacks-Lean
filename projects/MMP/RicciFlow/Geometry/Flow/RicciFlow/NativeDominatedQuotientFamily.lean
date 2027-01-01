/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDominatedVectorOperators
import RicciFlow.Geometry.Flow.RicciFlow.NativePrescribedQuotientAction
import RicciFlow.Analysis.Sobolev.NativeWeightedSourceDomination
import RicciFlow.Analysis.Sobolev.VectorPhysicalNormMultiplier
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype

/-! # One native dominated quotient family with source-mass action bounds -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.PDE.RicciFlow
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

omit [I.Boundaryless] in
private lemma l2_weight_transport (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) q r C)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) (a : TensorL2 1 0 q) :
    vectorL2MetricEquiv q r he (vectorL2Mul q φ hφ A hA ha a) =
      vectorL2Mul r φ hφ A hA ha (vectorL2MetricEquiv q r he a) := by
  refine (denseRange_compactTangentTensorL2 q).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  rw [vectorL2Mul_core, vectorL2MetricEquiv_tangent, vectorL2MetricEquiv_tangent,
    vectorL2Mul_core]

private lemma source_mass_action {α : Type*} (j : α → α → ℝ) {v u : α} (hv : v = u)
    (Energy Diss : ℝ → ℝ) {T Mass : ℝ}
    (hinit : Energy 0 = j v v) (hM : j u u ≤ Mass)
    (hE : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Energy t) (hD : ∀ r, 0 ≤ Diss r)
    (hbal : ∀ t ∈ Icc (0 : ℝ) T,
      (Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss r) = j v v ∧
      (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ) * j v v) :
    Energy 0 = j u u ∧ Energy 0 ≤ Mass ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      0 ≤ Energy t ∧ Energy t ≤ Mass ∧
      (Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss r) = j u u ∧
      (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ) * j u u ∧
      (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ) * Mass ∧
      (Mass ≤ 1 → Energy t ≤ 1 ∧ (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ)) := by
  subst v
  refine ⟨hinit, hinit.le.trans hM, ?_⟩
  intro t ht
  obtain ⟨he, hi⟩ := hbal t ht
  have hI : 0 ≤ ∫ r in (0 : ℝ)..t, Diss r :=
    intervalIntegral.integral_nonneg_of_forall ht.1 hD
  have hEt : Energy t ≤ Mass := by linarith only [he, hM, hI]
  have hAct : (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ) * Mass :=
    hi.trans (mul_le_mul_of_nonneg_left hM (by norm_num))
  refine ⟨hE t ht, hEt, he, hi, hAct, ?_⟩
  intro hunit
  exact ⟨hEt.trans hunit, hAct.trans (by linarith only [hunit])⟩

private def fixedFamilyStatement {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (U : TopologicalSpace.Opens M) {c T : ℝ} (hT : 0 < T) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let gf := fun t => (S.family.metric t).restrictOpen U
    let g := fun t => gf (c - t)
    let J := Icc (c - T) c
    let σ : Icc (0 : ℝ) T → J := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : J := ⟨c, sub_le_self c hT.le, le_rfl⟩
    let pt := projIcc 0 T hT.le
    ∀ C B : ℝ,
    ∀ hb : ∀ s ∈ J, MetricUniformEquivalentOn (univ : Set U) q (gf s) C,
    ∀ hA : ∀ s ∈ J, VectorConnectionBound q (gf s) B,
    ∀ hR : ∀ s ∈ J, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (gf s) x v v| ≤ C * (gf s).inner x v v,
    ∀ hSc : ∀ s ∈ J, ∀ x : U, |metricScalarAt (gf s) x| ≤ C,
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ J from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let hScRev := fun t ht => hSc (c - t) (hf t ht)
    let i := TensorH1ComplToTensorL2 q 1 0
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let Jv := vectorL2FamilyMass q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let κ : Icc (0 : ℝ) T → C^∞⟮I, U; ℝ⟯ := fun t =>
      ⟨fun x : U => k (c - t) (x : M),
        (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
    let ψ := fun p : ℝ × U => (k (c - p.1) (p.2 : M))⁻¹
    let δ := fun p : ℝ × U => deriv (fun r => ψ (r, p.2)) p.1
    ∀ Ak : ℝ, ∀ hAk : 0 ≤ Ak,
    ∀ hak : ∀ t : Icc (0 : ℝ) T, ∀ x, |κ t x| ≤ Ak,
    ∀ A₁ B₁ C₁ D₁ : ℝ, ∀ hA₁ : 0 ≤ A₁, ∀ hB₁ : 0 ≤ B₁,
    ∀ hC₁ : 0 ≤ C₁, ∀ hD₁ : 0 ≤ D₁,
    ∀ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ψ (t, x)),
    ∀ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => δ (t, x)),
    ∀ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |ψ (t, x)| ≤ A₁,
    ∀ hb₁ : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => ψ (t, y)) x)
        (gradFun q (fun y => ψ (t, y)) x)) ≤ B₁,
    ∀ hc : ∀ t : Icc (0 : ℝ) T, ∀ x, |δ (t, x)| ≤ C₁,
    ∀ hdg : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => δ (t, y)) x)
        (gradFun q (fun y => δ (t, y)) x)) ≤ D₁,
    let W := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => ψ (t, x)) (hs t) A₁ B₁ hA₁ hB₁ (ha t) (hb₁ t)
    let V := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => δ (t, x)) (hd t) C₁ D₁ hC₁ hD₁ (hc t) (hdg t)
    let L := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => ψ (t, x)) (hs t) A₁ hA₁ (ha t)
    let J₀ := vectorL2FamilyMass q g hbRev
    let Jw := fun t => (J₀ t).comp (L t)
    let F := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv q (g t)
      (hbRev t t.property) (hARev t t.property)
    let Diss := fun (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) =>
      let b := F t (W t a)
      ⟪tensor11L2Mul (g t) (κ t) (κ t).contMDiff Ak hAk (hak t)
          (tensorCovGradL2Compl (g t) 1 0 b), tensorCovGradL2Compl (g t) 1 0 b⟫_ℝ
    (
    let W := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => ψ (t, x)) (hs t) A₁ B₁ hA₁ hB₁ (ha t) (hb₁ t)
    let V := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => δ (t, x)) (hd t) C₁ D₁ hC₁ hD₁ (hc t) (hdg t)
    let L := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => ψ (t, x)) (hs t) A₁ hA₁ (ha t)
    let Ld := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => δ (t, x)) (hd t) C₁ hC₁ (hc t)
    let J₀ := vectorL2FamilyMass q g hbRev
    let R₀ := vectorL2FamilyMassRate q g hbRev hRRev hScRev
    let Jw := fun t => (J₀ t).comp (L t)
    let R := fun t => (R₀ t).comp (L t) + (J₀ t).comp (Ld t)
    let m := vectorMetricFamilyMass q g hbRev hARev
    let f := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let F := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv q (g t)
      (hbRev t t.property) (hARev t t.property)
    let Diss := fun (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) =>
      let b := F t (W t a)
      ⟪tensor11L2Mul (g t) (κ t) (κ t).contMDiff Ak hAk (hak t)
          (tensorCovGradL2Compl (g t) 1 0 b), tensorCovGradL2Compl (g t) 1 0 b⟫_ℝ
    ∀ (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Y : timeL2 (TensorH1Compl q 1 0) T)
      (p₀ : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T),
      (p₀.toFun =ᵐ[timeMeasure T] fun t => m (pt t) (Y t)) →
      (p₀.deriv =ᵐ[timeMeasure T] fun t => f (pt t) (Y t)) →
      ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => i (Y t)) →
      (∀ t a, J₀ t (v t) (i a) = p₀.toFun t a) →
    ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
      p.initial = p₀.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
        (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = Jw t (v t) (i z)) ∧
        p.deriv =ᵐ[timeMeasure T]
          (fun t => (m (pt t) (Y t)).comp (V (pt t)) +
            (f (pt t) (Y t)).comp (W (pt t))) ∧
        let Energy := fun t => Jw (pt t) (v (pt t)) (v (pt t))
        let Rate := fun t =>
          2 * (m (pt t) (Y t) (V (pt t) (Y t)) +
            f (pt t) (Y t) (W (pt t) (Y t))) -
          R (pt t) (i (Y t)) (i (Y t))
        AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
        Energy 0 = Jw ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
            (v ⟨0, le_rfl, hT.le⟩) ∧
        Integrable Rate (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T, HasDerivAt Energy (Rate t) t) ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
          Energy t - Energy s = ∫ r in s..t, Rate r) ∧
        (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Energy t) ∧
        (∀ r, 0 ≤ Diss (pt r) (Y r)) ∧
        Integrable (fun r => Diss (pt r) (Y r)) (timeMeasure T) ∧
        (∀ r, Rate r = -2 * Diss (pt r) (Y r)) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss (pt r) (Y r)) =
            Jw ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
            (v ⟨0, le_rfl, hT.le⟩) ∧
          (∫ r in (0 : ℝ)..t, Diss (pt r) (Y r)) ≤
            (1 / 2 : ℝ) * Jw ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
            (v ⟨0, le_rfl, hT.le⟩)) →
    ∀ N : ∀ s : J, TensorL2 1 0 (gf s) → Lp ℝ 2 (riemannianVolumeMeasure I U (gf s)),
      (∀ s, LipschitzWith 1 (N s) ∧ ∀ a : SmoothCcTensor (gf s) 1 0,
        N s (a : TensorL2 1 0 (gf s)) =ᵐ[riemannianVolumeMeasure I U (gf s)]
          (fun x => Real.sqrt ((gf s).inner x (reconstructVectorField (gf s) a x)
            (reconstructVectorField (gf s) a x)))) →
      ∀ P : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
      ∀ Q : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
      ∀ A : ℝ, (∀ u : TensorL2 1 0 q,
        ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          (p.toFun =ᵐ[timeMeasure T] fun t => mv (pt t) (Q u t)) ∧
          (p.deriv =ᵐ[timeMeasure T] fun t => fv (pt t) (Q u t)) ∧
          p.initial = (innerSL ℝ u).comp i ∧
          (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
          ((fun t => (P u) (pt t)) =ᵐ[timeMeasure T] fun t => i (Q u t)) ∧
          (∀ t a, Jv t ((P u) t) (i a) = p.toFun t a) ∧
          ((∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ k c (x : M)) →
            ∀ t : Icc (0 : ℝ) T,
              (∀ᵐ x ∂riemannianVolumeMeasure I U q,
                N (σ t) (Ft t ((P u) t)) x ≤ k (c - t) (x : M)) ∧
              (∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
                N (σ t) (Ft t ((P u) t)) x ≤ k (c - t) (x : M)))) →
    Integrable (fun x : U => k c (x : M)) (riemannianVolumeMeasure I U q) ∧
      ∀ (Z : ∀ x : U, TangentSpace I x),
        @Measurable U (TangentBundle I U) (borel U) (borel (TangentBundle I U))
          (fun x => (⟨x, Z x⟩ : TangentBundle I U)) →
        (∀ᵐ x ∂riemannianVolumeMeasure I U q, q.inner x (Z x) (Z x) ≤ 1) →
        ∃ u : TensorL2 1 0 q,
          (∀ a : compactlySupportedSmoothTangentSections (I := I) (M := U),
            Integrable (fun x : U => k c (x : M) * q.inner x (Z x) (a.val x))
              (riemannianVolumeMeasure I U q) ∧
            ⟪u, (compactTangentTensorEquiv q a : TensorL2 1 0 q)⟫_ℝ =
              ∫ x : U, k c (x : M) * q.inner x (Z x) (a.val x)
                ∂riemannianVolumeMeasure I U q) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ k c (x : M)) ∧
          (∀ t : Icc (0 : ℝ) T,
            ∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
              N (σ t) (Ft t (L t ((P u) t))) x ≤ 1) ∧
          (∀ᵐ r ∂timeMeasure T,
            Ft (pt r) (L (pt r) ((P u) (pt r))) =
              TensorH1ComplToTensorL2 (g (pt r)) 1 0
                (F (pt r) (W (pt r) (Q u r)))) ∧
          ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
            p.initial = ((innerSL ℝ u).comp i).comp (W ⟨0, le_rfl, hT.le⟩) ∧
            (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = Jw t ((P u) t) (i z)) ∧
            (p.deriv =ᵐ[timeMeasure T]
              (fun r => (mv (pt r) (Q u r)).comp (V (pt r)) +
                (fv (pt r) (Q u r)).comp (W (pt r)))) ∧
            let Energy := fun r => Jw (pt r) ((P u) (pt r)) ((P u) (pt r))
            let Mass := ∫ x : U, k c (x : M) ∂riemannianVolumeMeasure I U q
            AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
            Energy 0 = Jw ⟨0, le_rfl, hT.le⟩ u u ∧ Energy 0 ≤ Mass ∧
            (∀ r, 0 ≤ Diss (pt r) (Q u r)) ∧
            Integrable (fun r => Diss (pt r) (Q u r)) (timeMeasure T) ∧
            ∀ t ∈ Icc (0 : ℝ) T,
              0 ≤ Energy t ∧ Energy t ≤ Mass ∧
              (Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) =
                Jw ⟨0, le_rfl, hT.le⟩ u u ∧
              (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤
                (1 / 2 : ℝ) * Jw ⟨0, le_rfl, hT.le⟩ u u ∧
              (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤ (1 / 2 : ℝ) * Mass ∧
              (Mass ≤ 1 → Energy t ≤ 1 ∧
                (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤ (1 / 2 : ℝ))

private lemma finish_family {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    fixedFamilyStatement (c := c) S k U hT := by
  classical
  unfold fixedFamilyStatement
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q gf g J σ tc pt C B hb hA hR hSc hf hbRev hARev hRRev hScRev
    i mv fv Jv Ft κ ψ δ Ak hAk hak A₁ B₁ C₁ D₁ hA₁ hB₁ hC₁ hD₁
    hs hd ha hb₁ hc hdg W V L J₀ Jw F Diss hw N hN P Q A hsol
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let κ₀ : C^∞⟮I, U; ℝ⟯ :=
    ⟨fun x : U => k c (x : M), (k c).contMDiff.comp contMDiff_subtype_val⟩
  have hcreg : c ∈ D.regular := by simpa only [sub_zero] using hreg 0 t₀.property
  have hkpos : ∀ x : U, 0 < κ₀ x := fun x => hpos c hcreg x
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (S.family.metric c)
  have hkU : Integrable κ₀ (riemannianVolumeMeasure I U q) := by
    have hv : MeasurableEmbedding (Subtype.val : U → M) :=
      U.isOpenEmbedding'.measurableEmbedding
    apply (hv.integrable_map_iff (g := k c)
      (μ := riemannianVolumeMeasure I U q)).mp
    rw [map_riemannianVolumeMeasure_restrictOpen (S.family.metric c) U]
    exact ((k c).contMDiff.continuous.continuousOn.integrableOn_compact hK).mono_set hUK
  refine ⟨hkU, ?_⟩
  intro Z hZ hunit
  have hak₀ : ∀ x, |κ₀ x| ≤ Ak := by
    simpa only [κ₀, κ, t₀, sub_zero] using hak t₀
  have ha₀ : ∀ x, |(κ₀ x)⁻¹| ≤ A₁ := by
    change ∀ x : U, |(k c (x : M))⁻¹| ≤ A₁
    simpa only [ψ, t₀, sub_zero] using ha t₀
  obtain ⟨u, ⟨hu, _hEpos, hEu, hdom⟩, _huniq⟩ :=
    exists_unique_dominated_native_weighted_vector_source q κ₀ hkpos hkU
      Ak A₁ hAk hA₁ hak₀ ha₀ Z hZ hunit
  have hdu := hdom (N tc) (hN tc).1 (hN tc).2
  obtain ⟨_hQu, p₀, hp₀, hd₀, hi₀, hv₀, hva, hvp, hdomt⟩ := hsol u
  refine ⟨u, hu, hdu, ?_, ?_, ?_⟩
  · intro t
    change ∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
      N (σ t) (vectorL2MetricEquiv q (g t) (hbRev t t.property)
        (vectorL2Mul q (fun x => ψ (t, x)) (hs t) A₁ hA₁ (ha t) ((P u) t))) x ≤ 1
    rw [l2_weight_transport]
    exact VectorPhysicalNorm.physical_vector_norm_quotient_le_one (g t) (N (σ t))
      (hN (σ t)).1 (hN (σ t)).2 (κ t)
      (fun x => hpos (c - t) (hreg t t.property) x) A₁ hA₁ (ha t)
      _ (hdomt hdu t).2
  · filter_upwards [hva] with r hr
    rw [hr]
    have hm := DFunLike.congr_fun
      (vectorH1Mul_toL2 q (fun x => ψ (pt r, x)) (hs (pt r))
        A₁ B₁ hA₁ hB₁ (ha (pt r)) (hb₁ (pt r))) (Q u r)
    have ht := DFunLike.congr_fun
      (vectorH1MetricEquiv_toL2 q (g (pt r)) (hbRev (pt r) (pt r).property)
        (hARev (pt r) (pt r).property)) (W (pt r) (Q u r))
    exact (congrArg (vectorL2MetricEquiv q (g (pt r))
      (hbRev (pt r) (pt r).property)) hm).symm.trans ht.symm
  · obtain ⟨p, hi, hp, hdw, hac, hcont, hE₀, _hRate, _hDeriv, _hFTC,
      hE, hD, hDI, _hRateD, hbal⟩ := hw (P u) (Q u) p₀ hp₀ hd₀ hva hvp
    refine ⟨p, ?_, hp, hdw, ?_⟩
    · exact hi.trans (congrArg (fun z => z.comp (W t₀)) hi₀)
    intro Energy Mass
    have hJ : Jw t₀ u u ≤ Mass := by
      change vectorL2FamilyMass q g hbRev t₀ (L t₀ u) u ≤ Mass
      rw [initial_mass gf hT hbRev]
      have he : L t₀ = vectorL2Mul q (fun x => (κ₀ x)⁻¹)
          (κ₀.contMDiff.inv₀ (fun x => (hkpos x).ne')) A₁ hA₁ ha₀ := by
        dsimp only [L, ψ, t₀]
        simp only [sub_zero]
        rfl
      rw [he]
      exact hEu
    obtain ⟨hinit, hM, hbounds⟩ := source_mass_action (fun a b => Jw t₀ a b) hv₀
      Energy (fun r => Diss (pt r) (Q u r)) hE₀ hJ hE hD hbal
    exact ⟨hac, hcont, hinit, hM, hD, hDI, hbounds⟩

private def weightedFamilyStatement {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (U : TopologicalSpace.Opens M) {c T : ℝ} (hT : 0 < T) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let gf := fun t => (S.family.metric t).restrictOpen U
    let g := fun t => gf (c - t)
    let J := Icc (c - T) c
    let σ : Icc (0 : ℝ) T → J := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : J := ⟨c, sub_le_self c hT.le, le_rfl⟩
    let pt := projIcc 0 T hT.le
    ∀ C B : ℝ, ∀ _hC : 1 ≤ C,
    ∀ hb : ∀ s ∈ J, MetricUniformEquivalentOn (univ : Set U) q (gf s) C,
    ∀ hA : ∀ s ∈ J, VectorConnectionBound q (gf s) B,
    ∀ hR : ∀ s ∈ J, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (gf s) x v v| ≤ C * (gf s).inner x v v,
    ∀ hSc : ∀ s ∈ J, ∀ x : U, |metricScalarAt (gf s) x| ≤ C,
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ J from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let _hScRev := fun t ht => hSc (c - t) (hf t ht)
    let i := TensorH1ComplToTensorL2 q 1 0
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let Jv := vectorL2FamilyMass q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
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
    let J₀ := vectorL2FamilyMass q g hbRev
    let Jw := fun t => (J₀ t).comp (L t)
    let F := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv q (g t)
      (hbRev t t.property) (hARev t t.property)
    let Diss := fun (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) =>
      let b := F t (W t a)
      ⟪tensor11L2Mul (g t) (κ t) (κ t).contMDiff Ak hAk (hak t)
          (tensorCovGradL2Compl (g t) 1 0 b), tensorCovGradL2Compl (g t) 1 0 b⟫_ℝ
    ∀ N : ∀ s : J, TensorL2 1 0 (gf s) → Lp ℝ 2 (riemannianVolumeMeasure I U (gf s)),
      (∀ s, LipschitzWith 1 (N s) ∧ ∀ a : SmoothCcTensor (gf s) 1 0,
        N s (a : TensorL2 1 0 (gf s)) =ᵐ[riemannianVolumeMeasure I U (gf s)]
          (fun x => Real.sqrt ((gf s).inner x (reconstructVectorField (gf s) a x)
            (reconstructVectorField (gf s) a x)))) →
      ∀ P : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
      ∀ Q : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
      ∀ A : ℝ, (∀ u : TensorL2 1 0 q,
        ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          (p.toFun =ᵐ[timeMeasure T] fun t => mv (pt t) (Q u t)) ∧
          (p.deriv =ᵐ[timeMeasure T] fun t => fv (pt t) (Q u t)) ∧
          p.initial = (innerSL ℝ u).comp i ∧
          (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
          ((fun t => (P u) (pt t)) =ᵐ[timeMeasure T] fun t => i (Q u t)) ∧
          (∀ t a, Jv t ((P u) t) (i a) = p.toFun t a) ∧
          ((∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ k c (x : M)) →
            ∀ t : Icc (0 : ℝ) T,
              (∀ᵐ x ∂riemannianVolumeMeasure I U q,
                N (σ t) (Ft t ((P u) t)) x ≤ k (c - t) (x : M)) ∧
              (∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
                N (σ t) (Ft t ((P u) t)) x ≤ k (c - t) (x : M)))) →
    Integrable (fun x : U => k c (x : M)) (riemannianVolumeMeasure I U q) ∧
      ∀ (Z : ∀ x : U, TangentSpace I x),
        @Measurable U (TangentBundle I U) (borel U) (borel (TangentBundle I U))
          (fun x => (⟨x, Z x⟩ : TangentBundle I U)) →
        (∀ᵐ x ∂riemannianVolumeMeasure I U q, q.inner x (Z x) (Z x) ≤ 1) →
        ∃ u : TensorL2 1 0 q,
          (∀ a : compactlySupportedSmoothTangentSections (I := I) (M := U),
            Integrable (fun x : U => k c (x : M) * q.inner x (Z x) (a.val x))
              (riemannianVolumeMeasure I U q) ∧
            ⟪u, (compactTangentTensorEquiv q a : TensorL2 1 0 q)⟫_ℝ =
              ∫ x : U, k c (x : M) * q.inner x (Z x) (a.val x)
                ∂riemannianVolumeMeasure I U q) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ k c (x : M)) ∧
          (∀ t : Icc (0 : ℝ) T,
            ∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
              N (σ t) (Ft t (L t ((P u) t))) x ≤ 1) ∧
          (∀ᵐ r ∂timeMeasure T,
            Ft (pt r) (L (pt r) ((P u) (pt r))) =
              TensorH1ComplToTensorL2 (g (pt r)) 1 0
                (F (pt r) (W (pt r) (Q u r)))) ∧
          ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
            p.initial = ((innerSL ℝ u).comp i).comp (W ⟨0, le_rfl, hT.le⟩) ∧
            (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = Jw t ((P u) t) (i z)) ∧
            (p.deriv =ᵐ[timeMeasure T]
              (fun r => (mv (pt r) (Q u r)).comp (V (pt r)) +
                (fv (pt r) (Q u r)).comp (W (pt r)))) ∧
            let Energy := fun r => Jw (pt r) ((P u) (pt r)) ((P u) (pt r))
            let Mass := ∫ x : U, k c (x : M) ∂riemannianVolumeMeasure I U q
            AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
            Energy 0 = Jw ⟨0, le_rfl, hT.le⟩ u u ∧ Energy 0 ≤ Mass ∧
            (∀ r, 0 ≤ Diss (pt r) (Q u r)) ∧
            Integrable (fun r => Diss (pt r) (Q u r)) (timeMeasure T) ∧
            ∀ t ∈ Icc (0 : ℝ) T,
              0 ≤ Energy t ∧ Energy t ≤ Mass ∧
              (Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) =
                Jw ⟨0, le_rfl, hT.le⟩ u u ∧
              (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤
                (1 / 2 : ℝ) * Jw ⟨0, le_rfl, hT.le⟩ u u ∧
              (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤ (1 / 2 : ℝ) * Mass ∧
              (Mass ≤ 1 → Energy t ≤ 1 ∧
                (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤ (1 / 2 : ℝ))

private lemma construct_weights {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    weightedFamilyStatement (c := c) S k U hT := by
  classical
  unfold weightedFamilyStatement
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q gf g J σ tc pt C B hC hb hA hR hSc hf hbRev hARev hRRev hScRev
    i mv fv Jv Ft
  obtain ⟨Ak, hAk, hak, A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁,
    hs, hd, ha, hb₁, hc, hdg, hw⟩ :=
    native_open_prescribed_quotient_action S hS k hk hpos hheat hK U hUK hT
      (le_trans zero_le_one hC) (le_trans zero_le_one hC) hreg hbRev hARev hRRev hScRev
  refine ⟨Ak, hAk, hak, A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁,
    hs, hd, ha, hb₁, hc, hdg, ?_⟩
  refine finish_family S k hpos hK U hUK hT hreg C B hb hA hR hSc
    Ak hAk hak A₁ B₁ C₁ D₁ hA₁ hB₁ hC₁ hD₁ hs hd ha hb₁ hc hdg ?_
  exact hw

private def familyStatement {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (U : TopologicalSpace.Opens M) {c T : ℝ} (hT : 0 < T) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let gf := fun t => (S.family.metric t).restrictOpen U
    let g := fun t => gf (c - t)
    let J := Icc (c - T) c
    let σ : Icc (0 : ℝ) T → J := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : J := ⟨c, sub_le_self c hT.le, le_rfl⟩
    let pt := projIcc 0 T hT.le
    ∃ C B : ℝ, ∃ _hC : 1 ≤ C, ∃ _hB : 0 ≤ B,
    ∃ hb : ∀ s ∈ J, MetricUniformEquivalentOn (univ : Set U) q (gf s) C,
    ∃ hA : ∀ s ∈ J, VectorConnectionBound q (gf s) B,
    ∃ hR : ∀ s ∈ J, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (gf s) x v v| ≤ C * (gf s).inner x v v,
    ∃ _hSc : ∀ s ∈ J, ∀ x : U, |metricScalarAt (gf s) x| ≤ C,
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ J from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let i := TensorH1ComplToTensorL2 q 1 0
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let Jv := vectorL2FamilyMass q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    ∃ N : ∀ s : J, TensorL2 1 0 (gf s) → Lp ℝ 2 (riemannianVolumeMeasure I U (gf s)),
      (∀ s, LipschitzWith 1 (N s) ∧ ∀ a : SmoothCcTensor (gf s) 1 0,
        N s (a : TensorL2 1 0 (gf s)) =ᵐ[riemannianVolumeMeasure I U (gf s)]
          (fun x => Real.sqrt ((gf s).inner x (reconstructVectorField (gf s) a x)
            (reconstructVectorField (gf s) a x)))) ∧
      (∀ (s : J) (u : TensorL2 1 0 (gf s)), ‖N s u‖ = ‖u‖ ∧
        ∀ᵐ x ∂riemannianVolumeMeasure I U (gf s), 0 ≤ N s u x) ∧
      ∃ P : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
      ∃ Q : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
      ∃ A : ℝ, 1 ≤ A ∧ (∀ u : TensorL2 1 0 q,
        ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          (p.toFun =ᵐ[timeMeasure T] fun t => mv (pt t) (Q u t)) ∧
          (p.deriv =ᵐ[timeMeasure T] fun t => fv (pt t) (Q u t)) ∧
          p.initial = (innerSL ℝ u).comp i ∧
          (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
          ((fun t => (P u) (pt t)) =ᵐ[timeMeasure T] fun t => i (Q u t)) ∧
          (∀ t a, Jv t ((P u) t) (i a) = p.toFun t a) ∧
          ((∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ k c (x : M)) →
            ∀ t : Icc (0 : ℝ) T,
              (∀ᵐ x ∂riemannianVolumeMeasure I U q,
                N (σ t) (Ft t ((P u) t)) x ≤ k (c - t) (x : M)) ∧
              (∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
                N (σ t) (Ft t ((P u) t)) x ≤ k (c - t) (x : M)))) ∧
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
    let J₀ := vectorL2FamilyMass q g hbRev
    let Jw := fun t => (J₀ t).comp (L t)
    let F := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv q (g t)
      (hbRev t t.property) (hARev t t.property)
    let Diss := fun (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) =>
      let b := F t (W t a)
      ⟪tensor11L2Mul (g t) (κ t) (κ t).contMDiff Ak hAk (hak t)
          (tensorCovGradL2Compl (g t) 1 0 b), tensorCovGradL2Compl (g t) 1 0 b⟫_ℝ
    Integrable (fun x : U => k c (x : M)) (riemannianVolumeMeasure I U q) ∧
      ∀ (Z : ∀ x : U, TangentSpace I x),
        @Measurable U (TangentBundle I U) (borel U) (borel (TangentBundle I U))
          (fun x => (⟨x, Z x⟩ : TangentBundle I U)) →
        (∀ᵐ x ∂riemannianVolumeMeasure I U q, q.inner x (Z x) (Z x) ≤ 1) →
        ∃ u : TensorL2 1 0 q,
          (∀ a : compactlySupportedSmoothTangentSections (I := I) (M := U),
            Integrable (fun x : U => k c (x : M) * q.inner x (Z x) (a.val x))
              (riemannianVolumeMeasure I U q) ∧
            ⟪u, (compactTangentTensorEquiv q a : TensorL2 1 0 q)⟫_ℝ =
              ∫ x : U, k c (x : M) * q.inner x (Z x) (a.val x)
                ∂riemannianVolumeMeasure I U q) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ k c (x : M)) ∧
          (∀ t : Icc (0 : ℝ) T,
            ∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
              N (σ t) (Ft t (L t ((P u) t))) x ≤ 1) ∧
          (∀ᵐ r ∂timeMeasure T,
            Ft (pt r) (L (pt r) ((P u) (pt r))) =
              TensorH1ComplToTensorL2 (g (pt r)) 1 0
                (F (pt r) (W (pt r) (Q u r)))) ∧
          ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
            p.initial = ((innerSL ℝ u).comp i).comp (W ⟨0, le_rfl, hT.le⟩) ∧
            (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = Jw t ((P u) t) (i z)) ∧
            (p.deriv =ᵐ[timeMeasure T]
              (fun r => (mv (pt r) (Q u r)).comp (V (pt r)) +
                (fv (pt r) (Q u r)).comp (W (pt r)))) ∧
            let Energy := fun r => Jw (pt r) ((P u) (pt r)) ((P u) (pt r))
            let Mass := ∫ x : U, k c (x : M) ∂riemannianVolumeMeasure I U q
            AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
            Energy 0 = Jw ⟨0, le_rfl, hT.le⟩ u u ∧ Energy 0 ≤ Mass ∧
            (∀ r, 0 ≤ Diss (pt r) (Q u r)) ∧
            Integrable (fun r => Diss (pt r) (Q u r)) (timeMeasure T) ∧
            ∀ t ∈ Icc (0 : ℝ) T,
              0 ≤ Energy t ∧ Energy t ≤ Mass ∧
              (Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) =
                Jw ⟨0, le_rfl, hT.le⟩ u u ∧
              (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤
                (1 / 2 : ℝ) * Jw ⟨0, le_rfl, hT.le⟩ u u ∧
              (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤ (1 / 2 : ℝ) * Mass ∧
              (Mass ≤ 1 → Energy t ≤ 1 ∧
                (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤ (1 / 2 : ℝ))

private lemma assemble_family {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    familyStatement (c := c) S k U hT := by
  classical
  unfold familyStatement
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q gf g J σ tc pt
  obtain ⟨C, B, hC, hB, hb, hA, hR, hSc, N, hN, hNnorm, P, Q, A, hA1, hsol⟩ :=
    exists_native_open_dominated_vector_operators S hS k hk hpos hheat hK U hUK hT hreg
  refine ⟨C, B, hC, hB, hb, hA, hR, hSc, N, hN, hNnorm, P, Q, A, hA1, hsol, ?_⟩
  obtain ⟨Ak, hAk, hak, A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁,
    hs, hd, ha, hb₁, hc, hdg, hw⟩ :=
    construct_weights S hS k hk hpos hheat hK U hUK hT hreg C B hC hb hA hR hSc
  refine ⟨Ak, hAk, hak, A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁,
    hs, hd, ha, hb₁, hc, hdg, ?_⟩
  exact hw N hN P Q A hsol


theorem exists_native_open_dominated_quotient_family {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let gf := fun t => (S.family.metric t).restrictOpen U
    let g := fun t => gf (c - t)
    let J := Icc (c - T) c
    let σ : Icc (0 : ℝ) T → J := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : J := ⟨c, sub_le_self c hT.le, le_rfl⟩
    let pt := projIcc 0 T hT.le
    ∃ C B : ℝ, ∃ _hC : 1 ≤ C, ∃ _hB : 0 ≤ B,
    ∃ hb : ∀ s ∈ J, MetricUniformEquivalentOn (univ : Set U) q (gf s) C,
    ∃ hA : ∀ s ∈ J, VectorConnectionBound q (gf s) B,
    ∃ hR : ∀ s ∈ J, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (gf s) x v v| ≤ C * (gf s).inner x v v,
    ∃ _hSc : ∀ s ∈ J, ∀ x : U, |metricScalarAt (gf s) x| ≤ C,
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ J from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let i := TensorH1ComplToTensorL2 q 1 0
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let Jv := vectorL2FamilyMass q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    ∃ N : ∀ s : J, TensorL2 1 0 (gf s) → Lp ℝ 2 (riemannianVolumeMeasure I U (gf s)),
      (∀ s, LipschitzWith 1 (N s) ∧ ∀ a : SmoothCcTensor (gf s) 1 0,
        N s (a : TensorL2 1 0 (gf s)) =ᵐ[riemannianVolumeMeasure I U (gf s)]
          (fun x => Real.sqrt ((gf s).inner x (reconstructVectorField (gf s) a x)
            (reconstructVectorField (gf s) a x)))) ∧
      (∀ (s : J) (u : TensorL2 1 0 (gf s)), ‖N s u‖ = ‖u‖ ∧
        ∀ᵐ x ∂riemannianVolumeMeasure I U (gf s), 0 ≤ N s u x) ∧
      ∃ P : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
      ∃ Q : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
      ∃ A : ℝ, 1 ≤ A ∧ (∀ u : TensorL2 1 0 q,
        ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          (p.toFun =ᵐ[timeMeasure T] fun t => mv (pt t) (Q u t)) ∧
          (p.deriv =ᵐ[timeMeasure T] fun t => fv (pt t) (Q u t)) ∧
          p.initial = (innerSL ℝ u).comp i ∧
          (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
          ((fun t => (P u) (pt t)) =ᵐ[timeMeasure T] fun t => i (Q u t)) ∧
          (∀ t a, Jv t ((P u) t) (i a) = p.toFun t a) ∧
          ((∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ k c (x : M)) →
            ∀ t : Icc (0 : ℝ) T,
              (∀ᵐ x ∂riemannianVolumeMeasure I U q,
                N (σ t) (Ft t ((P u) t)) x ≤ k (c - t) (x : M)) ∧
              (∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
                N (σ t) (Ft t ((P u) t)) x ≤ k (c - t) (x : M)))) ∧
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
    let J₀ := vectorL2FamilyMass q g hbRev
    let Jw := fun t => (J₀ t).comp (L t)
    let F := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv q (g t)
      (hbRev t t.property) (hARev t t.property)
    let Diss := fun (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) =>
      let b := F t (W t a)
      ⟪tensor11L2Mul (g t) (κ t) (κ t).contMDiff Ak hAk (hak t)
          (tensorCovGradL2Compl (g t) 1 0 b), tensorCovGradL2Compl (g t) 1 0 b⟫_ℝ
    Integrable (fun x : U => k c (x : M)) (riemannianVolumeMeasure I U q) ∧
      ∀ (Z : ∀ x : U, TangentSpace I x),
        @Measurable U (TangentBundle I U) (borel U) (borel (TangentBundle I U))
          (fun x => (⟨x, Z x⟩ : TangentBundle I U)) →
        (∀ᵐ x ∂riemannianVolumeMeasure I U q, q.inner x (Z x) (Z x) ≤ 1) →
        ∃ u : TensorL2 1 0 q,
          (∀ a : compactlySupportedSmoothTangentSections (I := I) (M := U),
            Integrable (fun x : U => k c (x : M) * q.inner x (Z x) (a.val x))
              (riemannianVolumeMeasure I U q) ∧
            ⟪u, (compactTangentTensorEquiv q a : TensorL2 1 0 q)⟫_ℝ =
              ∫ x : U, k c (x : M) * q.inner x (Z x) (a.val x)
                ∂riemannianVolumeMeasure I U q) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ k c (x : M)) ∧
          (∀ t : Icc (0 : ℝ) T,
            ∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
              N (σ t) (Ft t (L t ((P u) t))) x ≤ 1) ∧
          (∀ᵐ r ∂timeMeasure T,
            Ft (pt r) (L (pt r) ((P u) (pt r))) =
              TensorH1ComplToTensorL2 (g (pt r)) 1 0
                (F (pt r) (W (pt r) (Q u r)))) ∧
          ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
            p.initial = ((innerSL ℝ u).comp i).comp (W ⟨0, le_rfl, hT.le⟩) ∧
            (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = Jw t ((P u) t) (i z)) ∧
            (p.deriv =ᵐ[timeMeasure T]
              (fun r => (mv (pt r) (Q u r)).comp (V (pt r)) +
                (fv (pt r) (Q u r)).comp (W (pt r)))) ∧
            let Energy := fun r => Jw (pt r) ((P u) (pt r)) ((P u) (pt r))
            let Mass := ∫ x : U, k c (x : M) ∂riemannianVolumeMeasure I U q
            AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
            Energy 0 = Jw ⟨0, le_rfl, hT.le⟩ u u ∧ Energy 0 ≤ Mass ∧
            (∀ r, 0 ≤ Diss (pt r) (Q u r)) ∧
            Integrable (fun r => Diss (pt r) (Q u r)) (timeMeasure T) ∧
            ∀ t ∈ Icc (0 : ℝ) T,
              0 ≤ Energy t ∧ Energy t ≤ Mass ∧
              (Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) =
                Jw ⟨0, le_rfl, hT.le⟩ u u ∧
              (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤
                (1 / 2 : ℝ) * Jw ⟨0, le_rfl, hT.le⟩ u u ∧
              (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤ (1 / 2 : ℝ) * Mass ∧
              (Mass ≤ 1 → Energy t ≤ 1 ∧
                (∫ r in (0 : ℝ)..t, Diss (pt r) (Q u r)) ≤ (1 / 2 : ℝ)) := by
  exact assemble_family S hS k hk hpos hheat hK U hUK hT hreg

end DifferentialGeometry.PDE.RicciFlow
