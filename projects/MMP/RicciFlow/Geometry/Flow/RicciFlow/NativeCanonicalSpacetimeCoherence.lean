/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientGradientDensity
import RicciFlow.Analysis.Sobolev.MovingVectorGradientSpacetime
import RicciFlow.Analysis.Integration.L2.ScalarOpenSpacetime

/-! # Product-measure coherence of original canonical local gradient densities -/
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

/-- The original canonical local densities agree as observed spacetime representatives. -/
def nativeCanonicalSpacetimeCoherenceContract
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
          (F₂ : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V₂.val) hT),
          let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
            sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
          let g₁ := fun r => (S.family.metric r).restrictOpen V₁.val
          let g₂ := fun r => (S.family.metric r).restrictOpen V₂.val
          ∀ (L₁ L₂ : ℝ≥0)
            (G₁ : Lp ℝ 2 ((timeMeasure T).prod (riemannianVolumeMeasure I V₁.val q₁)))
            (G₂ : Lp ℝ 2 ((timeMeasure T).prod (riemannianVolumeMeasure I V₂.val q₂))),
            vectorMetricFamilyGradientSpacetimeContract q₁ g₁ F₁.metricBound
              F₁.connectionBound L₁ (timeMeasure T) pr (fun r => Y₁ r) G₁ →
            vectorMetricFamilyGradientSpacetimeContract q₂ g₂ F₂.metricBound
              F₂.connectionBound L₂ (timeMeasure T) pr (fun r => Y₂ r) G₂ →
            ∀ (θ : M → ℝ) (_hθ : ContMDiff I 𝓘(ℝ) ∞ θ),
              (∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, χ y = 1) →
              (∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, ψ y = 1) →
              (fun p => |θ p.2| * scalarOpenSpacetime V₁.val G₁ p)
                =ᵐ[(timeMeasure T).prod (riemannianVolumeMeasure I M q)]
                  fun p => |θ p.2| * scalarOpenSpacetime V₂.val G₂ p

open private volume_ac from RicciFlow.Analysis.Integration.L2.ScalarOpenSpacetime in
/-- The same original canonical local gradients agree in one fixed spacetime measure. -/
theorem native_canonical_spacetime_coherence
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
    nativeCanonicalSpacetimeCoherenceContract (c := c) S k hT hc := by
  have hCo := native_canonical_quotient_gradient_density S hS k hk hpos hheat hT hKD hc
  unfold nativeCanonicalSpacetimeCoherenceContract
  intro q O Test pt V₁ V₂ χ ψ hχ hψ hcχ hcψ hsχ hsψ _σ₁ _σ₂ q₁ q₂ f₁ f₂ Z A₁ A₂ hA₁ hA₂
    hf₁ hf₂ ha₁ ha₂ Y₁ Y₂ hY₁ hY₂ F₁ F₂ pr g₁ g₂ L₁ L₂ G₁ G₂ hG₁ hG₂ θ hθ hnχ hnψ
  let : SigmaFinite (riemannianVolumeMeasure I M q) := riemannianVolumeMeasure_sigmaFinite q
  let g := fun r : ℝ => S.family.metric (pr r)
  let N₁ := fun r : ℝ => (TensorPhysicalNorm.exists_unique_physical_tensor11_norm
    (g₁ (pr r))).choose (tensorCovGradL2Compl (g₁ (pr r)) 1 0
      (vectorH1MetricEquiv q₁ (g₁ (pr r)) (F₁.metricBound (pr r) (pr r).property)
        (F₁.connectionBound (pr r) (pr r).property) (Y₁ r)))
  let N₂ := fun r : ℝ => (TensorPhysicalNorm.exists_unique_physical_tensor11_norm
    (g₂ (pr r))).choose (tensorCovGradL2Compl (g₂ (pr r)) 1 0
      (vectorH1MetricEquiv q₂ (g₂ (pr r)) (F₂.metricBound (pr r) (pr r).property)
        (F₂.connectionBound (pr r) (pr r).property) (Y₂ r)))
  have hs₁ : ∀ᵐ r ∂timeMeasure T, (fun x => G₁ (r, x))
      =ᵐ[riemannianVolumeMeasure I V₁.val (g₁ (pr r))] N₁ r :=
    hG₁.2.1.mono fun _ hr => hr.2
  have hs₂ : ∀ᵐ r ∂timeMeasure T, (fun x => G₂ (r, x))
      =ᵐ[riemannianVolumeMeasure I V₂.val (g₂ (pr r))] N₂ r :=
    hG₂.2.1.mono fun _ hr => hr.2
  have he₁ := scalarOpenSpacetime_physical (timeMeasure T) q g V₁.val G₁ N₁ hs₁
  have he₂ := scalarOpenSpacetime_physical (timeMeasure T) q g V₂.val G₂ N₂ hs₂
  have hm₁ : Measurable (fun p : ℝ × M => |θ p.2| * scalarOpenSpacetime V₁.val G₁ p) :=
    (hθ.continuous.measurable.comp measurable_snd).abs.mul he₁.1.measurable
  have hm₂ : Measurable (fun p : ℝ × M => |θ p.2| * scalarOpenSpacetime V₂.val G₂ p) :=
    (hθ.continuous.measurable.comp measurable_snd).abs.mul he₂.1.measurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm₁ hm₂)).mpr
  have hco := hCo V₁ V₂ χ ψ hχ hψ hcχ hcψ hsχ hsψ Z A₁ A₂ hA₁ hA₂
    hf₁ hf₂ ha₁ ha₂ Y₁ Y₂ hY₁ hY₂ F₁ F₂ θ hθ hnχ hnψ
  filter_upwards [hco, he₁.2, he₂.2] with r hr h₁ h₂
  have hq := (volume_ac q (g r)).ae_eq hr
  filter_upwards [hq, h₁, h₂] with x hx hx₁ hx₂
  change |θ x| * scalarOpenL2Isometry (g r) V₁.val (N₁ r) x =
    |θ x| * scalarOpenL2Isometry (g r) V₂.val (N₂ r) x at hx
  rwa [hx₁, hx₂] at hx

end DifferentialGeometry.PDE.RicciFlow
end
