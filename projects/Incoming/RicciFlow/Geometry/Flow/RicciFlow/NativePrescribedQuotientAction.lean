/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePrescribedVectorEnergy
import RicciFlow.Geometry.Flow.RicciFlow.NativeVectorQuotientRate
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import RicciFlow.Geometry.Flow.RicciFlow.VectorMovingWeight
import RicciFlow.Geometry.Flow.RicciFlow.VectorH1Evolution
import RicciFlow.Analysis.Parabolic.TimeSobolev.WeakMovingMassEnergy

/-! # Sharp quotient action for a specified native evolution -/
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

omit [T2Space M] [SigmaCompactSpace M] in
private lemma reverse_inverse_jet {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c t : ℝ} (ht : c - t ∈ D.regular) :
    let δ := fun x => deriv (fun r => (k (c - r) x)⁻¹) t
    ContMDiff I 𝓘(ℝ, ℝ) ∞ δ ∧
      ∀ x, δ x = -ΔG (S.family.metric (c - t)) (k (c - t)) x / k (c - t) x ^ 2 +
        metricScalarAt (S.family.metric (c - t)) x / k (c - t) x := by
  intro δ
  let J := {r : ℝ | c - r ∈ D.regular}
  have hJ : IsOpen J := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  let φ := fun p : ℝ × M => (k (c - p.1) p.2)⁻¹
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)) :=
    (hk.inv₀ (fun p hp => ne_of_gt (hpos p.1 hp.1 p.2))).comp hm.contMDiffOn
      (fun p hp => ⟨hp.1, mem_univ p.2⟩)
  have hd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun r => φ (r, p.2)) p.1) (J ×ˢ (univ : Set M)) := by
    intro p hp
    exact (timeDeriv_smoothAt
      ((hφ p hp).contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp))
        (by simp)).contMDiffWithinAt
  refine ⟨?_, ?_⟩
  · intro x
    exact ((hd (t, x) ⟨ht, mem_univ x⟩).contMDiffAt
      ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
  · intro x
    have hn : k (c - t) x ≠ 0 := ne_of_gt (hpos (c - t) ht x)
    have he := (((hheat (c - t) ht x).inv hn).scomp t
      ((hasDerivAt_const t c).sub (hasDerivAt_id t))).deriv
    change δ x = _ at he
    rw [he]
    simp only [zero_sub, neg_smul, one_smul]
    field_simp

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma compact_value_bound (f : M → ℝ) (hf : Continuous f)
    {K : Set M} (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, |f x| ≤ A := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max A 0, le_max_right _ _, fun x hx =>
    (show |f x| ≤ A from by simpa only [Real.norm_eq_abs] using hA x hx).trans
      (le_max_left _ _)⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma restricted_gradient (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : U) :
    gradFun (g.restrictOpen U) (fun y : U => f y) x = gradFun g f (x : M) := by
  have hh := gradFun_restrictOpen g U f x (hf.mdifferentiable (by simp)).mdifferentiableAt
  rw [mfderiv_subtype_val_apply] at hh
  exact hh

omit [SigmaCompactSpace M] in
private lemma precompact_gradient_bound (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : U,
      Real.sqrt ((g.restrictOpen U).inner x
        (gradFun (g.restrictOpen U) (fun y : U => f y) x)
        (gradFun (g.restrictOpen U) (fun y : U => f y) x)) ≤ B := by
  have hg : Continuous (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) :=
    (TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨f, hf⟩)
      (gradG g ⟨f, hf⟩)).sqrt
  obtain ⟨B, hB, hb⟩ := compact_value_bound _ hg hK
  refine ⟨B, hB, fun x => ?_⟩
  change Real.sqrt (g.inner (x : M) _ _) ≤ B
  rw [restricted_gradient g U f hf x]
  exact (le_abs_self _).trans (hb x (hUK x.property))

omit [I.Boundaryless] in
private lemma weighted_mass_nonneg (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : J) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |f x| ≤ A) (hpos : ∀ x, 0 ≤ f x)
    (u : TensorL2 1 0 q) :
    0 ≤ vectorL2FamilyMass q g hb t (vectorL2Mul q f hf A hA ha u) u := by
  change 0 ≤ ⟪vectorL2MetricEquiv q (g t) (hb t t.property)
      (vectorL2Mul q f hf A hA ha u), vectorL2MetricEquiv q (g t) (hb t t.property) u⟫_ℝ
  rw [l2_weight_transport]
  exact vectorL2Mul_pairing_nonneg (g t) f hf A hA ha hpos _

private lemma integrated_action {T : ℝ} (hT : 0 < T) (E R Q : ℝ → ℝ)
    (hR : Integrable R (timeMeasure T))
    (hEq : ∀ r, R r = -2 * Q r)
    (hE : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ E t)
    (hftc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      E t - E s = ∫ r in s..t, R r) :
    Integrable Q (timeMeasure T) ∧ ∀ t ∈ Icc (0 : ℝ) T,
      (E t + 2 * ∫ r in (0 : ℝ)..t, Q r) = E 0 ∧
      (∫ r in (0 : ℝ)..t, Q r) ≤ (1 / 2 : ℝ) * E 0 := by
  have hQ : Integrable Q (timeMeasure T) := by
    apply (hR.const_mul (- (1 / 2 : ℝ))).congr
    exact Filter.Eventually.of_forall fun r => by
      change -(1 / 2 : ℝ) * R r = Q r
      rw [hEq r]
      ring
  refine ⟨hQ, fun t ht => ?_⟩
  have he := hftc 0 ⟨le_rfl, hT.le⟩ t ht
  have hir : (∫ r in (0 : ℝ)..t, R r) = -2 * ∫ r in (0 : ℝ)..t, Q r := by
    simp only [hEq, intervalIntegral.integral_const_mul]
  rw [hir] at he
  have hp := hE t ht
  constructor <;> linarith only [he, hp]

omit [SigmaCompactSpace M] in
private lemma restricted_laplacian (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : C^∞⟮I, M; ℝ⟯) (x : U) :
    ΔG (g.restrictOpen U)
      ⟨fun y : U => f (y : M), f.contMDiff.comp contMDiff_subtype_val⟩ x =
        ΔG g f (x : M) := by
  exact (laplacian_levi_eq (g.restrictOpen U)
    (f.contMDiff.comp contMDiff_subtype_val) x).symm.trans
    ((laplacian_restrictOpen g U f f.contMDiff x).trans
      (laplacian_levi_eq g f.contMDiff (x : M)))

omit [SigmaCompactSpace M] in
private lemma quotient_spatial_bounds (g : SmoothRiemannianMetric I M)
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < k x)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) :
    let κ : C^∞⟮I, U; ℝ⟯ :=
      ⟨fun x : U => k (x : M), k.contMDiff.comp contMDiff_subtype_val⟩
    ∃ Bk Dk Bi : ℝ, 0 ≤ Bk ∧ 0 ≤ Dk ∧ 0 ≤ Bi ∧
      (∀ x : U, Real.sqrt ((g.restrictOpen U).inner x
        (gradFun (g.restrictOpen U) κ x) (gradFun (g.restrictOpen U) κ x)) ≤ Bk) ∧
      (∀ x : U, |ΔG (g.restrictOpen U) κ x| ≤ Dk) ∧
      ∀ x : U, Real.sqrt ((g.restrictOpen U).inner x
        (gradFun (g.restrictOpen U) (fun y => (κ y)⁻¹) x)
        (gradFun (g.restrictOpen U) (fun y => (κ y)⁻¹) x)) ≤ Bi := by
  intro κ
  obtain ⟨Bk, hBk, hbk⟩ := precompact_gradient_bound g k k.contMDiff hK U hUK
  obtain ⟨Dk, hDk, hdk⟩ := compact_value_bound (ΔG g k) (Δ_g_contMDiff g k).continuous hK
  obtain ⟨Bi, hBi, hbi⟩ := precompact_gradient_bound g (fun x => (k x)⁻¹)
    (k.contMDiff.inv₀ (fun x => (hpos x).ne')) hK U hUK
  refine ⟨Bk, Dk, Bi, hBk, hDk, hBi, hbk, ?_, hbi⟩
  intro x
  rw [restricted_laplacian g U k x]
  exact hdk x (hUK x.property)

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    [I.Boundaryless] [IsManifold I ∞ M] in
private lemma uniform_row_bound {D : RealTimeInterval} (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ}
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : Icc (0 : ℝ) T, ∀ x : U, |k (c - t) (x : M)| ≤ A := by
  have hm : Continuous (fun p : ℝ × M => (c - p.1, p.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hc : ContinuousOn (fun p : ℝ × M => k (c - p.1) p.2) (Icc (0 : ℝ) T ×ˢ K) :=
    hk.continuousOn.comp hm.continuousOn (fun p hp => ⟨hreg p.1 hp.1, mem_univ _⟩)
  obtain ⟨A, ha⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  refine ⟨max A 0, le_max_right _ _, fun t x => ?_⟩
  have hh : |k (c - t) (x : M)| ≤ A := by
    simpa only [Real.norm_eq_abs] using ha (t, (x : M)) ⟨t.property, hUK x.property⟩
  exact hh.trans (le_max_left _ _)

omit [SigmaCompactSpace M] in
private lemma reciprocal_rate {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (hUK : (U : Set M) ⊆ K)
    {c T C B KR KS : ℝ}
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
    let i := TensorH1ComplToTensorL2 q 1 0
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
    let Ld := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => δ (t, x)) (hd t) C₁ hC₁ (hc t)
    let J₀ := vectorL2FamilyMass q g hb
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc
    let _J := fun t => (J₀ t).comp (L t)
    let R := fun t => (R₀ t).comp (L t) + (J₀ t).comp (Ld t)
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let F := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv q (g t)
      (hb t t.property) (hA t t.property)
    let Diss := fun (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) =>
      let b := F t (W t a)
      ⟪tensor11L2Mul (g t) (κ t) (κ t).contMDiff Ak hAk (hak t)
          (tensorCovGradL2Compl (g t) 1 0 b), tensorCovGradL2Compl (g t) 1 0 b⟫_ℝ
    ∀ (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0),
      0 ≤ Diss t a ∧
      2 * (m t a (V t a) + f t a (W t a)) - R t (i a) (i a) = -2 * Diss t a := by
  intro q g i κ ψ δ Ak hAk hak A₁ B₁ C₁ D₁ hA₁ hB₁ hC₁ hD₁ hs hd ha hb₁ hc hdg
    W V L Ld J₀ R₀ _J R m f F Diss t a
  obtain ⟨Bk, Dk, Bi, hBk, hDk, hBi, hbk, hdk, hbi⟩ :=
    quotient_spatial_bounds (S.family.metric (c - t)) (k (c - t))
      (hpos (c - t) (hreg t t.property)) hK U hUK
  have he : ∀ x : U, δ (t, x) = -ΔG (g t) (κ t) x / κ t x ^ 2 +
      metricScalarAt (g t) x / κ t x := by
    intro x
    have hj := (reverse_inverse_jet S k hk hpos hheat (hreg t t.property)).2 (x : M)
    change deriv (fun r => (k (c - r) (x : M))⁻¹) (t : ℝ) = _ at hj
    have hl : ΔG (g t) (κ t) x = ΔG (S.family.metric (c - t)) (k (c - t)) (x : M) :=
      restricted_laplacian (S.family.metric (c - t)) U (k (c - t)) x
    have hsc : metricScalarAt (g t) x = metricScalarAt (S.family.metric (c - t)) (x : M) :=
      metricScalarAt_restrictOpen (S.family.metric (c - t)) U x
    rw [hl, hsc]
    exact hj
  have hh := native_vector_quotient_rate q g hb hA hR hSc t (κ t)
    (fun x => δ (t, x)) (κ t).contMDiff (hd t)
    (fun x => hpos (c - t) (hreg t t.property) (x : M)) he
    Ak Bk Dk A₁ B₁ Bi C₁ D₁ hAk hBk hDk hA₁ hB₁ hBi hC₁ hD₁
    (hak t) hbk hdk (ha t) (hb₁ t) hbi (hc t) (hdg t) a
  exact hh.2


omit [SigmaCompactSpace M] in
private lemma prescribed_action_of_energy {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (hUK : (U : Set M) ⊆ K)
    {c T C B KR KS : ℝ} (hT : 0 < T)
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
    (∀ (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Y : timeL2 (TensorH1Compl q 1 0) T)
      (p₀ : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T),
      (p₀.toFun =ᵐ[timeMeasure T] fun t => m (pt t) (Y t)) →
      (p₀.deriv =ᵐ[timeMeasure T] fun t => f (pt t) (Y t)) →
      ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => i (Y t)) →
      (∀ t a, J₀ t (v t) (i a) = p₀.toFun t a) →
    ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
      p.initial = p₀.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
        (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = J t (v t) (i z)) ∧
        p.deriv =ᵐ[timeMeasure T]
          (fun t => (m (pt t) (Y t)).comp (V (pt t)) +
            (f (pt t) (Y t)).comp (W (pt t))) ∧
        let Energy := fun t => J (pt t) (v (pt t)) (v (pt t))
        let Rate := fun t =>
          2 * (m (pt t) (Y t) (V (pt t) (Y t)) +
            f (pt t) (Y t) (W (pt t) (Y t))) -
          R (pt t) (i (Y t)) (i (Y t))
        AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
        Energy 0 = J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
          (v ⟨0, le_rfl, hT.le⟩) ∧
        Integrable Rate (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T, HasDerivAt Energy (Rate t) t) ∧
        ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
          Energy t - Energy s = ∫ r in s..t, Rate r) →
    ∀ (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Y : timeL2 (TensorH1Compl q 1 0) T)
      (p₀ : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T),
      (p₀.toFun =ᵐ[timeMeasure T] fun t => m (pt t) (Y t)) →
      (p₀.deriv =ᵐ[timeMeasure T] fun t => f (pt t) (Y t)) →
      ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => i (Y t)) →
      (∀ t a, J₀ t (v t) (i a) = p₀.toFun t a) →
    ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
      p.initial = p₀.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
        (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = J t (v t) (i z)) ∧
        p.deriv =ᵐ[timeMeasure T]
          (fun t => (m (pt t) (Y t)).comp (V (pt t)) +
            (f (pt t) (Y t)).comp (W (pt t))) ∧
        let Energy := fun t => J (pt t) (v (pt t)) (v (pt t))
        let Rate := fun t =>
          2 * (m (pt t) (Y t) (V (pt t) (Y t)) +
            f (pt t) (Y t) (W (pt t) (Y t))) -
          R (pt t) (i (Y t)) (i (Y t))
        AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
        Energy 0 = J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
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
            J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
            (v ⟨0, le_rfl, hT.le⟩) ∧
          (∫ r in (0 : ℝ)..t, Diss (pt r) (Y r)) ≤
            (1 / 2 : ℝ) * J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
            (v ⟨0, le_rfl, hT.le⟩) := by
  intro q g pt i κ ψ δ Ak hAk hak A₁ B₁ C₁ D₁ hA₁ hB₁ hC₁ hD₁ hs hd ha hb₁ hc hdg
    W V L Ld J₀ R₀ J R m f F Diss hOld v Y p₀ hp₀ hd₀ hva hvp
  obtain ⟨p, hp0, hp, hdp, hEnergy⟩ := hOld v Y p₀ hp₀ hd₀ hva hvp
  have hsharp :=
    reciprocal_rate S k hk hpos hheat hK U hUK hreg hb hA hR hSc
      Ak hAk hak A₁ B₁ C₁ D₁ hA₁ hB₁ hC₁ hD₁ hs hd ha hb₁ hc hdg
  refine ⟨p, hp0, hp, hdp, ?_⟩
  intro Energy Rate
  obtain ⟨hAC, hcont, h0, hInt, hder, hFTC⟩ := hEnergy
  have hposE : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Energy t := by
    intro t _
    exact weighted_mass_nonneg q g hb (pt t) (fun x => ψ (pt t, x)) (hs (pt t))
      A₁ hA₁ (ha (pt t))
      (fun x => inv_nonneg.mpr (hpos (c - pt t) (hreg (pt t) (pt t).property) x).le)
      (v (pt t))
  have hr : ∀ r, Rate r = -2 * Diss (pt r) (Y r) := fun r => (hsharp (pt r) (Y r)).2
  have hq : ∀ r, 0 ≤ Diss (pt r) (Y r) := fun r => (hsharp (pt r) (Y r)).1
  obtain ⟨hDint, hB⟩ := integrated_action hT Energy Rate (fun r => Diss (pt r) (Y r))
    hInt hr hposE hFTC
  refine ⟨hAC, hcont, h0, hInt, hder, hFTC, hposE, hq, hDint, hr, ?_⟩
  intro t ht
  have hh := hB t ht
  change Energy 0 = J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
    (v ⟨0, le_rfl, hT.le⟩) at h0
  rw [h0] at hh
  exact hh

omit [SigmaCompactSpace M] in
private lemma lift_prescribed_energy_package {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (hUK : (U : Set M) ⊆ K)
    {c T C B KR KS : ℝ} (hT : 0 < T)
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
    ∀ Ak : ℝ, ∀ hAk : 0 ≤ Ak,
    ∀ hak : ∀ t : Icc (0 : ℝ) T, ∀ x, |κ t x| ≤ Ak,
    (∃ A₁ B₁ C₁ D₁ : ℝ, ∃ hA₁ : 0 ≤ A₁, ∃ hB₁ : 0 ≤ B₁,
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
    ∀ (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Y : timeL2 (TensorH1Compl q 1 0) T)
      (p₀ : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T),
      (p₀.toFun =ᵐ[timeMeasure T] fun t => m (pt t) (Y t)) →
      (p₀.deriv =ᵐ[timeMeasure T] fun t => f (pt t) (Y t)) →
      ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => i (Y t)) →
      (∀ t a, J₀ t (v t) (i a) = p₀.toFun t a) →
    ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
      p.initial = p₀.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
        (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = J t (v t) (i z)) ∧
        p.deriv =ᵐ[timeMeasure T]
          (fun t => (m (pt t) (Y t)).comp (V (pt t)) +
            (f (pt t) (Y t)).comp (W (pt t))) ∧
        let Energy := fun t => J (pt t) (v (pt t)) (v (pt t))
        let Rate := fun t =>
          2 * (m (pt t) (Y t) (V (pt t) (Y t)) +
            f (pt t) (Y t) (W (pt t) (Y t))) -
          R (pt t) (i (Y t)) (i (Y t))
        AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
        Energy 0 = J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
          (v ⟨0, le_rfl, hT.le⟩) ∧
        Integrable Rate (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T, HasDerivAt Energy (Rate t) t) ∧
        ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
          Energy t - Energy s = ∫ r in s..t, Rate r) →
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
    ∀ (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Y : timeL2 (TensorH1Compl q 1 0) T)
      (p₀ : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T),
      (p₀.toFun =ᵐ[timeMeasure T] fun t => m (pt t) (Y t)) →
      (p₀.deriv =ᵐ[timeMeasure T] fun t => f (pt t) (Y t)) →
      ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => i (Y t)) →
      (∀ t a, J₀ t (v t) (i a) = p₀.toFun t a) →
    ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
      p.initial = p₀.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
        (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = J t (v t) (i z)) ∧
        p.deriv =ᵐ[timeMeasure T]
          (fun t => (m (pt t) (Y t)).comp (V (pt t)) +
            (f (pt t) (Y t)).comp (W (pt t))) ∧
        let Energy := fun t => J (pt t) (v (pt t)) (v (pt t))
        let Rate := fun t =>
          2 * (m (pt t) (Y t) (V (pt t) (Y t)) +
            f (pt t) (Y t) (W (pt t) (Y t))) -
          R (pt t) (i (Y t)) (i (Y t))
        AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
        Energy 0 = J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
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
            J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
            (v ⟨0, le_rfl, hT.le⟩) ∧
          (∫ r in (0 : ℝ)..t, Diss (pt r) (Y r)) ≤
            (1 / 2 : ℝ) * J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
            (v ⟨0, le_rfl, hT.le⟩) := by
  intro q g pt i κ ψ δ Ak hAk hak hOld
  obtain ⟨A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁, hs, hd, ha, hb₁, hc, hdg, hw⟩ := hOld
  refine ⟨A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁, hs, hd, ha, hb₁, hc, hdg, ?_⟩
  have hh := prescribed_action_of_energy S k hk hpos hheat hK U hUK hT hreg hb hA hR hSc
    Ak hAk hak A₁ B₁ C₁ D₁ hA₁ hB₁ hC₁ hD₁ hs hd ha hb₁ hc hdg hw
  exact hh

omit [SigmaCompactSpace M] in
/-- Exact quotient action for the given native vector evolution. -/
theorem native_open_prescribed_quotient_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (hUK : (U : Set M) ⊆ K)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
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
    ∀ (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Y : timeL2 (TensorH1Compl q 1 0) T)
      (p₀ : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T),
      (p₀.toFun =ᵐ[timeMeasure T] fun t => m (pt t) (Y t)) →
      (p₀.deriv =ᵐ[timeMeasure T] fun t => f (pt t) (Y t)) →
      ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => i (Y t)) →
      (∀ t a, J₀ t (v t) (i a) = p₀.toFun t a) →
    ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
      p.initial = p₀.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
        (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = J t (v t) (i z)) ∧
        p.deriv =ᵐ[timeMeasure T]
          (fun t => (m (pt t) (Y t)).comp (V (pt t)) +
            (f (pt t) (Y t)).comp (W (pt t))) ∧
        let Energy := fun t => J (pt t) (v (pt t)) (v (pt t))
        let Rate := fun t =>
          2 * (m (pt t) (Y t) (V (pt t) (Y t)) +
            f (pt t) (Y t) (W (pt t) (Y t))) -
          R (pt t) (i (Y t)) (i (Y t))
        AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
        Energy 0 = J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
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
            J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
            (v ⟨0, le_rfl, hT.le⟩) ∧
          (∫ r in (0 : ℝ)..t, Diss (pt r) (Y r)) ≤
            (1 / 2 : ℝ) * J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
            (v ⟨0, le_rfl, hT.le⟩) := by
  obtain ⟨Ak, hAk, hak⟩ :=
    uniform_row_bound (I := I) (M := M) (D := D) (c := c) (T := T) k hk hK U hUK hreg
  have hi := hk.inv₀ (fun p hp => ne_of_gt (hpos p.1 hp.1 p.2))
  have hw := native_open_prescribed_vector_energy S hS (fun p : ℝ × M => (k p.1 p.2)⁻¹)
    hi hK U hUK hT hKR hKS hreg hb hA hR hSc
  refine ⟨Ak, hAk, hak, ?_⟩
  have hh := lift_prescribed_energy_package (c := c) (T := T) (C := C)
    (B := B) (KR := KR) (KS := KS) S k hk hpos hheat hK U hUK hT hreg hb hA hR hSc
    Ak hAk hak hw
  exact hh

end DifferentialGeometry.PDE.RicciFlow
