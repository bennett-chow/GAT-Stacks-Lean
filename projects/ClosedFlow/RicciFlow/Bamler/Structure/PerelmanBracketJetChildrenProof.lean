/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PerelmanBracketJetNaturalityProof

/-! # (n1) proved and (n2) split: gradient norm and Laplacian in a local parametrization

Children of `perelmanBracketJetNaturality_of_children`
(`PerelmanBracketJetNaturalityProof.lean`), generic Riemannian geometry.

* (n1) `PerelmanJetNormGradSqStatement` is proved (`perelmanJetNormGradSq`) by the linear algebra
  identity `bilin_self_eq_sum_invGram` and the chain rule.
* (n2) `PerelmanJetLaplacianStatement` is closed (`perelmanJetLaplacian_of_children`) over
  - (n2a) `LaplacianLocalPullAtStatement`: naturality of `Δ` under a local diffeomorphism, for `f`
    smooth at the image point only and without `SigmaCompactSpace`;
  - (n2b) `ChartCentreLaplacianJetStatement`: the chart formula for `Δ f` at the centre of the
    chart, in terms of the `2`-jets of the chart Gram matrix and of `f` in the chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- Linear algebra: for a bilinear form `B`, a surjective linear `A` and a basis `b` with
nondegenerate Gram matrix `Gᵢⱼ = B(A bᵢ, A bⱼ)`, if `B(w, A bⱼ) = Dⱼ` then
`B(w, w) = ∑ᵢⱼ G⁻¹ᵢⱼ Dᵢ Dⱼ`. -/
theorem bilin_self_eq_sum_invGram {V T : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (B : T →L[ℝ] T →L[ℝ] ℝ) (A : V →ₗ[ℝ] T)
    (hA : Function.Surjective A) (w : T) (D : ι → ℝ) (hD : ∀ j, B w (A (b j)) = D j)
    (hdet : (Matrix.of fun i j => B (A (b i)) (A (b j))).det ≠ 0) :
    B w w = ∑ i, ∑ j, (Matrix.of fun i j => B (A (b i)) (A (b j)))⁻¹ i j * D i * D j := by
  obtain ⟨u, rfl⟩ := hA w
  set G : Matrix ι ι ℝ := Matrix.of fun i j => B (A (b i)) (A (b j)) with hG
  set c : ι → ℝ := fun i => b.repr u i with hc
  have hAu : A u = ∑ i, c i • A (b i) := by
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hDc : D = Matrix.vecMul c G := by
    funext j
    rw [← hD j]
    simp only [Matrix.vecMul, dotProduct, hG, Matrix.of_apply]
    rw [hAu, map_sum, _root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, _root_.smul_apply, smul_eq_mul]
  have hcD : c = Matrix.vecMul D G⁻¹ := by
    rw [hDc, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdet),
      Matrix.vecMul_one]
  have hww : B (A u) (A u) = ∑ j, c j * D j := by
    rw [congrArg (B (A u)) hAu, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, hD j]
  rw [hww, hcD]
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **(n1) proved.** The gradient norm in a local parametrization. -/
theorem perelmanJetNormGradSq.{v, w} : PerelmanJetNormGradSqStatement.{v, w} := by
  intro d E _ _ _ M _ _ _ _ g f φ U y₀ hd hU hy₀ hφ hinj hf
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] TangentSpace 𝓘(ℝ, E) (φ y₀) :=
    mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀
  have hAsurj : Function.Surjective
      (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (φ y₀)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 (hinj y₀ hy₀)
  have hφd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) φ y₀ :=
    ((hφ y₀ hy₀).contMDiffAt (hU.mem_nhds hy₀)).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (φ y₀) := hf.mdifferentiableAt (by simp)
  have hchain (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
      g.inner (φ y₀) (gradFun g f (φ y₀))
          ((A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (φ y₀))
            (chartModelBasis _ j)) =
        (jet2 (f ∘ φ) y₀).2.1 (chartModelBasis _ j) := by
    rw [inner_gradFun]
    have hc := mfderiv_comp y₀ hfd hφd
    rw [mfderiv_eq_fderiv] at hc
    have hv := congrArg (fun L => L (chartModelBasis (EuclideanSpace ℝ (Fin d)) j)) hc
    exact hv.symm
  have hdet := ChartScalar.det_coefficientGram_ne_zero'
    (b := Geometry.pullbackMetricCoefficients g φ) (w := y₀)
    (fun v hv => Geometry.pullbackMetricCoefficients_pos g (hinj y₀ hy₀) hv)
  exact bilin_self_eq_sum_invGram (chartModelBasis _) (g.inner (φ y₀))
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (φ y₀)) hAsurj _ _ hchain hdet

/-- **(n2a) Naturality of `Δ` under a local diffeomorphism, pointwise** (generic).
For `Ψ : X → M` a local diffeomorphism (models `V`, `E`, possibly different types of equal
dimension) and `f` smooth at `Ψ x`:
`Δ_{Ψ^* g}(f ∘ Ψ)(x) = Δ_g f(Ψ x)`, with `Ψ^* g = localPullMetric g Ψ hΨ`.

*Why true.* `Ψ` is an isometry from a neighbourhood of `x` onto an open neighbourhood of `Ψ x`
(`hessFun_localPull`: `∇²(f ∘ Ψ) = Ψ^* ∇² f`), and `Δ = tr_g ∇²`; both sides only see `f` near
`Ψ x`.
*Gaps against the library* (`laplacian_localPull_of_contMDiffOn`): it takes one model `I` for both
sides, `SigmaCompactSpace` on both manifolds, and `f` smooth on an open set. Route: restrict `M`
to the (σ-compact) chart source of `Ψ x` and `X` to its preimage (`hessFun_restrictOpen`,
σ-compact-free), and replace `f` by a function smooth on an open set with the same `2`-jet at
`Ψ x` (`C^∞` at a point is not `C^∞` near it; `f` is only `C^k` near it for each finite `k`).
*Model:* `Ψ = id`: both sides agree trivially.
*Size:* 150–200 lines; split further into the σ-compact restriction and the `2`-jet
replacement. -/
def LaplacianLocalPullAtStatement.{u₁, u₂, v, w} : Prop :=
  ∀ {V : Type u₂} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type u₁} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X] [T2Space X]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (Ψ : X → M)
    (hΨ : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Ψ) (f : M → ℝ) (x : X),
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (Ψ x) →
    laplacian (LeviCivita (localPullMetric g Ψ hΨ)) (localPullMetric g Ψ hΨ) (f ∘ Ψ) x =
      laplacian (LeviCivita g) g f (Ψ x)

/-- **(n2b) Chart formula for `Δ` at the chart centre** (generic).
For `f` smooth at `x`, with `G = chartGramPi g x` (the Gram matrix of the chart frame of the
preferred chart at `x`) and `F = f ∘ (extChartAt x).symm`, at `y = extChartAt x x`:
`Δ f(x) = ∑ᵢⱼ G⁻¹ᵢⱼ (∂ᵢ∂ⱼ F - ∑ₖ Γᵏᵢⱼ ∂ₖ F)`, `Γ = jetChristoffel` of the `2`-jet of `G` at `y`
(`Γᵏᵢⱼ = ½ G^{kl}(∂ᵢ G_{lj} + ∂ⱼ G_{li} - ∂ₗ G_{ij})`).

*Why true.* `laplacian_eq_chart_hessian_trace` (`T2Space` only, no σ-compactness) gives
`Δ f(x) = ∑ G⁻¹ᵢⱼ chartHessianTensor g x f i j x` for `f` globally smooth; the chart Hessian is
`∂ᵢ∂ⱼ F - Γᵏᵢⱼ ∂ₖ F` (`chartChristoffel_eq_jet`, `jet2_chartGram_invGram`).
*Gap:* `f` is only `C^∞` at `x` (so `C²` near `x`); replace it by a globally smooth function with
the same `2`-jet at `x` (Laplacian and right side both depend only on that jet), or redo the
chart Hessian identity for `C²` germs.
*Model:* `M = E` Euclidean: `G = 1`, `Γ = 0`, `Δ = ∑ ∂ᵢ²`.
*Size:* 150–250 lines; split further into the jet replacement and the smooth-case jet
identification. -/
def ChartCentreLaplacianJetStatement.{v, w} : Prop :=
  ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → ℝ) (x : M),
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x →
    laplacian (LeviCivita g) g f x =
      ∑ i, ∑ j, (Matrix.of (jet2 (chartGramPi g x) (extChartAt 𝓘(ℝ, E) x x)).1)⁻¹ i j *
        ((jet2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x)).2.2
            (chartModelBasis E i) (chartModelBasis E j) -
          ∑ k, DifferentialGeometry.Analysis.jetChristoffel (chartModelBasis E)
              (jet2 (chartGramPi g x) (extChartAt 𝓘(ℝ, E) x x)) i j k *
            (jet2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x)).2.1
              (chartModelBasis E k))

/-- **(n2) over (n2a) and (n2b).** Restrict `φ` to `W = U` (a local diffeomorphism onto its
image), pull `g` back, apply naturality (n2a) and the chart formula (n2b) in the identity chart
of `W`, where the chart Gram matrix is the pulled back coefficient Gram matrix near `y₀`. -/
theorem perelmanJetLaplacian_of_children.{v, w}
    (hn2a : LaplacianLocalPullAtStatement.{0, 0, v, w})
    (hn2b : ChartCentreLaplacianJetStatement.{0, 0}) :
    PerelmanJetLaplacianStatement.{v, w} := by
  intro d E _ _ _ M _ _ _ _ g f φ U y₀ hd hU hy₀ hφ hinj hf
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  let W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU⟩
  let Ψ : W → M := fun x => φ x
  have hΨ : ContMDiff (𝓡 d) 𝓘(ℝ, E) ∞ Ψ :=
    hφ.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hdΨ (x : W) (v : EuclideanSpace ℝ (Fin d)) :
      mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ x v = mfderiv (𝓡 d) 𝓘(ℝ, E) φ x v := by
    have hψx : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) φ (x : EuclideanSpace ℝ (Fin d)) :=
      ((hφ x x.2).contMDiffAt (hU.mem_nhds x.2)).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt (𝓡 d) (𝓡 d) (Subtype.val : W → EuclideanSpace ℝ (Fin d)) x :=
      (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have h := mfderiv_comp x hψx hval
    change mfderiv (𝓡 d) 𝓘(ℝ, E) (φ ∘ Subtype.val) x v = _
    rw [h]
    change mfderiv (𝓡 d) 𝓘(ℝ, E) φ x (mfderiv (𝓡 d) (𝓡 d) Subtype.val x v) = _
    rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓡 d) W x v]
  have hloc : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ Ψ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Ψ hΨ
      (fun x v w hvw => hinj x x.2 ((hdΨ x v).symm.trans (hvw.trans (hdΨ x w)))) hdim
  let h := DifferentialGeometry.localPullMetric g Ψ hloc
  let p : W := ⟨y₀, hy₀⟩
  have hfp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (Ψ p) := hf
  have h1 := hn2a g Ψ hloc f p hfp
  have h2 := hn2b h (f ∘ Ψ) p (hfp.comp p hΨ.contMDiffAt)
  have hpe : extChartAt (𝓡 d) p p = y₀ := rfl
  have hgram (z : W) (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
      chartGramMatrix h p z l m =
        Geometry.pullbackMetricCoefficients g φ (z : EuclideanSpace ℝ (Fin d))
          (chartModelBasis _ l) (chartModelBasis _ m) := by
    rw [chartGramMatrix_apply, ChartScalar.chartBasisVecFiber_opens_model' W p z l,
      ChartScalar.chartBasisVecFiber_opens_model' W p z m]
    refine (DifferentialGeometry.localPullMetric_inner g Ψ hloc z _ _).trans ?_
    rw [hdΨ, hdΨ]
    rfl
  have ht := extChartAt_target_mem_nhds (I := 𝓡 d) p
  rw [hpe] at ht
  have hev : chartGramPi h p =ᶠ[𝓝 y₀]
      coefficientGram (Geometry.pullbackMetricCoefficients g φ) := by
    filter_upwards [ht] with y hy
    funext l m
    rw [chartGramPi_apply, chartGramOnE_def, hgram,
      ChartScalar.extChartAt_opens_model_symm' W p hy, coefficientGram_apply]
  have hevf : (f ∘ Ψ) ∘ (extChartAt (𝓡 d) p).symm =ᶠ[𝓝 y₀] f ∘ φ := by
    filter_upwards [ht] with y hy
    change f (φ (((extChartAt (𝓡 d) p).symm y : W) : EuclideanSpace ℝ (Fin d))) = f (φ y)
    rw [ChartScalar.extChartAt_opens_model_symm' W p hy]
  rw [hpe, jet2_congr_of_eventuallyEq hev, jet2_congr_of_eventuallyEq hevf] at h2
  exact h1.symm.trans h2

/-- **(c1) over (n2a) and (n2b) only**: (n1) is proved and (n3) is
`ChartScalar.metricScalarAt_eq_scalarJet`. -/
theorem perelmanBracketJetNaturality_of_n2Children.{v, w}
    (hn2a : LaplacianLocalPullAtStatement.{0, 0, v, w})
    (hn2b : ChartCentreLaplacianJetStatement.{0, 0}) :
    PerelmanBracketJetNaturalityStatement.{v, w} :=
  perelmanBracketJetNaturality_of_children perelmanJetNormGradSq
    (perelmanJetLaplacian_of_children hn2a hn2b)

end RicciFlow.Bamler.Structure
