/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientGluing
import RicciFlow.Analysis.Sobolev.LocalMetricGradientNorm

/-! # Coherent moving physical gradient densities of canonical quotient fields -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Canonical local quotient fields give compatible actual moving gradient norm densities. -/
def nativeCanonicalQuotientGradientDensityContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let pt := projIcc 0 T hT.le
  ∀ (V₁ V₂ : O) (χ ψ : M → ℝ)
    (_hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (_hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (_hcχ : HasCompactSupport χ) (_hcψ : HasCompactSupport ψ)
    (_hsχ : tsupport χ ⊆ (V₁.val : Set M)) (_hsψ : tsupport ψ ⊆ (V₂.val : Set M)),
      let : SigmaCompactSpace V₁.val := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V₁.val.isOpen)
      let : SigmaCompactSpace V₂.val := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V₂.val.isOpen)
      let q₁ := q.restrictOpen V₁.val
      let q₂ := q.restrictOpen V₂.val
      let f₁ := fun (t : Icc (0 : ℝ) T) (x : V₁.val) => χ x / k (c - t) x
      let f₂ := fun (t : Icc (0 : ℝ) T) (x : V₂.val) => ψ x / k (c - t) x
      ∀ (Z : Test) (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
        (hf₁ : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (f₁ t))
        (hf₂ : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (f₂ t))
        (ha₁ : ∀ t x, |f₁ t x| ≤ A₁) (ha₂ : ∀ t x, |f₂ t x| ≤ A₂)
        (Y₁ : timeL2 (TensorH1Compl q₁ 1 0) T)
        (Y₂ : timeL2 (TensorH1Compl q₂ 1 0) T),
        ((fun r => TensorH1ComplToTensorL2 q₁ 1 0 (Y₁ r)) =ᵐ[timeMeasure T]
          fun r => vectorL2Mul q₁ (f₁ (pt r)) (hf₁ (pt r)) A₁ hA₁ (ha₁ (pt r))
            (hc.choose V₁ Z (pt r))) →
        ((fun r => TensorH1ComplToTensorL2 q₂ 1 0 (Y₂ r)) =ᵐ[timeMeasure T]
          fun r => vectorL2Mul q₂ (f₂ (pt r)) (hf₂ (pt r)) A₂ hA₂ (ha₂ (pt r))
            (hc.choose V₂ Z (pt r))) →
        ∀ (F₁ : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V₁.val) hT)
          (F₂ : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V₂.val) hT)
          (θ : M → ℝ) (_hθ : ContMDiff I 𝓘(ℝ) ∞ θ),
          (∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, χ y = 1) →
          (∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, ψ y = 1) →
          let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
            sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
          ∀ᵐ r ∂timeMeasure T,
            let g := S.family.metric (pr r)
            let g₁ := g.restrictOpen V₁.val
            let g₂ := g.restrictOpen V₂.val
            let H₁ := vectorH1MetricEquiv q₁ g₁ (F₁.metricBound (pr r) (pr r).property)
              (F₁.connectionBound (pr r) (pr r).property)
            let H₂ := vectorH1MetricEquiv q₂ g₂ (F₂.metricBound (pr r) (pr r).property)
              (F₂.connectionBound (pr r) (pr r).property)
            let N₁ := (TensorPhysicalNorm.exists_unique_physical_tensor11_norm g₁).choose
            let N₂ := (TensorPhysicalNorm.exists_unique_physical_tensor11_norm g₂).choose
            (fun x => |θ x| * scalarOpenL2Isometry g V₁.val
              (N₁ (tensorCovGradL2Compl g₁ 1 0 (H₁ (Y₁ r)))) x)
              =ᵐ[riemannianVolumeMeasure I M g]
                fun x => |θ x| * scalarOpenL2Isometry g V₂.val
                  (N₂ (tensorCovGradL2Compl g₂ 1 0 (H₂ (Y₂ r)))) x

open private compact_weight_bounds from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientGluing in
private theorem physical_density_from_cross
    (S : SolutionOn (I := I) (M := M) D)
    {c T : ℝ} (hT : 0 < T) (B V₁ V₂ : TopologicalSpace.Opens M)
    [SigmaCompactSpace B] [SigmaCompactSpace V₁] [SigmaCompactSpace V₂]
    (h₁B : V₁ ≤ B) (h₂B : V₂ ≤ B)
    (FB : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S B) hT)
    (F₁ : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V₁) hT)
    (F₂ : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V₂) hT)
    (χ ψ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    (Aχ Bχ Aψ Bψ : ℝ) (hAχ : 0 ≤ Aχ) (hBχ : 0 ≤ Bχ)
    (hAψ : 0 ≤ Aψ) (hBψ : 0 ≤ Bψ)
    (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbχ : ∀ x, Real.sqrt ((S.family.metric c).inner x
      (gradFun (S.family.metric c) χ x) (gradFun (S.family.metric c) χ x)) ≤ Bχ)
    (haψ : ∀ x, |ψ x| ≤ Aψ)
    (hbψ : ∀ x, Real.sqrt ((S.family.metric c).inner x
      (gradFun (S.family.metric c) ψ x) (gradFun (S.family.metric c) ψ x)) ≤ Bψ)
    (θ : M → ℝ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hnχ : ∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, χ y = 1)
    (hnψ : ∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, ψ y = 1)
    (r : Icc (c - T) c)
    (a : TensorH1Compl ((S.family.metric c).restrictOpen V₁) 1 0)
    (b : TensorH1Compl ((S.family.metric c).restrictOpen V₂) 1 0) :
    let q := S.family.metric c
    let q₁ := q.restrictOpen V₁
    let q₂ := q.restrictOpen V₂
    let Wχ := vectorH1Mul q χ hχ Aχ Bχ hAχ hBχ haχ hbχ
    let Wψ := vectorH1Mul q ψ hψ Aψ Bψ hAψ hBψ haψ hbψ
    Wψ (vectorOpenH1Isometry q V₁ a) = Wχ (vectorOpenH1Isometry q V₂ b) →
    let g := S.family.metric r
    let g₁ := g.restrictOpen V₁
    let g₂ := g.restrictOpen V₂
    let H₁ := vectorH1MetricEquiv q₁ g₁ (F₁.metricBound r r.property)
      (F₁.connectionBound r r.property)
    let H₂ := vectorH1MetricEquiv q₂ g₂ (F₂.metricBound r r.property)
      (F₂.connectionBound r r.property)
    let N₁ := (TensorPhysicalNorm.exists_unique_physical_tensor11_norm g₁).choose
    let N₂ := (TensorPhysicalNorm.exists_unique_physical_tensor11_norm g₂).choose
    (fun x => |θ x| * scalarOpenL2Isometry g V₁
      (N₁ (tensorCovGradL2Compl g₁ 1 0 (H₁ a))) x) =ᵐ[riemannianVolumeMeasure I M g]
        fun x => |θ x| * scalarOpenL2Isometry g V₂
          (N₂ (tensorCovGradL2Compl g₂ 1 0 (H₂ b))) x := by
  intro q q₁ q₂ Wχ Wψ hab g g₁ g₂ H₁ H₂ N₁ N₂
  obtain ⟨_A₁, D₁, _hA₁, hD₁, _ha₁, hd₁⟩ := compact_weight_bounds g χ hχ hcχ
  obtain ⟨_A₂, D₂, _hA₂, hD₂, _ha₂, hd₂⟩ := compact_weight_bounds g ψ hψ hcψ
  have hcθ : HasCompactSupport θ := hcχ.mono (by
    intro x hx
    change χ x ≠ 0
    rw [(hnχ x (subset_tsupport θ hx)).self_of_nhds]
    exact one_ne_zero)
  obtain ⟨Aθ, _Bθ, _hAθ, _hBθ, haθ, _hbθ⟩ := compact_weight_bounds g θ hθ hcθ
  exact native_local_metric_gradient_norm q g θ χ ψ hθ hχ hψ Aθ Aχ Bχ D₁ Aψ Bψ D₂
    hAχ hBχ hD₁ hAψ hBψ hD₂ haθ haχ hbχ hd₁ haψ hbψ hd₂ hnχ hnψ
    B V₁ V₂ h₁B h₂B (FB.metricBound r r.property) (FB.connectionBound r r.property)
    (F₁.metricBound r r.property) (F₁.connectionBound r r.property)
    (F₂.metricBound r r.property) (F₂.connectionBound r r.property) a b hab

set_option maxHeartbeats 4800000 in
-- Instantiate the same canonical row and its actual common-carrier evolution.
/-- Actual canonical quotient fields have compatible moving gradient norm densities. -/
theorem native_canonical_quotient_gradient_density
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT) :
    nativeCanonicalQuotientGradientDensityContract (c := c) S k hT hc := by
  unfold nativeCanonicalQuotientGradientDensityContract
  intro q O Test pt V₁ V₂ χ ψ hχ hψ hcχ hcψ hsχ hsψ _σ₁ _σ₂ q₁ q₂ f₁ f₂
  obtain ⟨Aχ, Bχ, hAχ, hBχ, haχ, hbχ, Aψ, Bψ, hAψ, hBψ, haψ, hbψ, hglue⟩ :=
    native_canonical_quotient_gluing S hS k hk hpos hheat hT hKD hc
      V₁ V₂ χ ψ hχ hψ hcχ hcψ hsχ hsψ
  intro Z A₁ A₂ hA₁ hA₂ hf₁ hf₂ ha₁ ha₂ Y₁ Y₂ hY₁ hY₂ F₁ F₂ θ hθ hnχ hnψ pr
  have he := hglue Z A₁ A₂ hA₁ hA₂ hf₁ hf₂ ha₁ ha₂ Y₁ Y₂ hY₁ hY₂
  let B : TopologicalSpace.Opens M := V₁.val ⊔ V₂.val
  have hB : IsCompact (closure (B : Set M)) := by
    change IsCompact (closure ((V₁.val : Set M) ∪ (V₂.val : Set M)))
    rw [closure_union]
    exact V₁.property.union V₂.property
  let : SigmaCompactSpace B := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I B.isOpen)
  obtain ⟨F, _b, _hb, _hcmp⟩ :=
    exists_native_coherent_row_family S hS k hk hpos hheat hT hKD
  filter_upwards [he] with r hr
  exact physical_density_from_cross S hT B V₁.val V₂.val le_sup_left le_sup_right
    (F ⟨B, hB⟩) F₁ F₂ χ ψ hχ hψ hcχ hcψ Aχ Bχ Aψ Bψ
    hAχ hBχ hAψ hBψ haχ hbχ haψ hbψ θ hθ hnχ hnψ (pr r) (Y₁ r) (Y₂ r) hr

end DifferentialGeometry.PDE.RicciFlow
end
