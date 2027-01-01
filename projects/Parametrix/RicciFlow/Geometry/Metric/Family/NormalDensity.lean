/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalNeighborhood
import RicciFlow.Geometry.Metric.Family.OrthonormalFrame
import RicciFlow.Geometry.Exponential.ParameterSlice
import RicciFlow.Analysis.Integration.Measure.ParamDensityFamily
import RicciFlow.Analysis.Integration.Measure.EuclideanParamDensity
import DifferentialGeometry.Bundle.Section
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation

/-!
# Actual normal-coordinate density for a smooth metric family

A compact family of centers admits one positive normal radius. Around each
center, an actual smooth orthonormal frame gives jointly smooth normal maps,
genuine smooth inverse coordinates, and the Gram-determinant volume density.
The density is positive, equals one at the origin, and gives the canonical
Riemannian change of variables for standard Euclidean volume.

The Euclidean inner product on the model is fixed independently of every metric.
The positive Haar normalization factor is retained explicitly in the proof.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Topology Manifold BigOperators InnerProductSpace
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual linear frame map, using a fixed orthonormal basis of the model. -/
def orthonormalFrameVector (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2) (p : ℝ × M) (v : E) : TangentSpace I p.2 :=
  ∑ i, ⟪b i, v⟫_ℝ • e i p

omit [FiniteDimensional ℝ E] in
private theorem orthonormalFrameVector_inner (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (v w : E) :
    (g p.1).inner p.2 (orthonormalFrameVector b e p v) (orthonormalFrameVector b e p w) =
      ⟪v, w⟫_ℝ := by
  simp only [orthonormalFrameVector, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, he, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa only [real_inner_comm v, mul_comm] using b.sum_inner_mul_inner v w

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
private theorem contMDiffOn_orthonormalFrameVector (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2) {U : Set (ℝ × M)}
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) U) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I.tangent ∞
      (fun q : (ℝ × M) × E => (⟨q.1.2, orthonormalFrameVector b e q.1 q.2⟩ : TangentBundle I M))
      (U ×ˢ univ) := by
  have hb : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I ∞
      (fun q : (ℝ × M) × E => q.1.2) (U ×ˢ univ) :=
    (contMDiff_snd.comp contMDiff_fst).contMDiffOn
  apply hb.sum_bundle (Finset.univ : Finset ι)
  intro i _
  have hc : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × E => ⟪b i, q.2⟫_ℝ) :=
    (innerSL ℝ (b i)).contDiff.contMDiff.comp contMDiff_snd
  exact hc.contMDiffOn.smul_bundle ((he i).comp contMDiff_fst.contMDiffOn (fun _ h => h.1))

private theorem contMDiffOn_normalMap (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {U V : Set (ℝ × M)} {r : ℝ}
    (hUV : U ⊆ V)
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) U)
    (horth : ∀ p ∈ U, ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd))) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I ∞
      (fun q : (ℝ × M) × E => expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))
      (U ×ˢ Metric.ball 0 r) := by
  let F : (ℝ × M) × E → ℝ × TangentBundle I M :=
    fun q => (q.1.1, ⟨q.1.2, orthonormalFrameVector b e q.1 q.2⟩)
  have hFs : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod I.tangent) ∞ F (U ×ˢ Metric.ball 0 r) :=
    ((contMDiff_fst.comp contMDiff_fst).contMDiffOn.prodMk
      (contMDiffOn_orthonormalFrameVector b e he)).mono (prod_mono_right (subset_univ _))
  have hmaps : MapsTo F (U ×ˢ Metric.ball 0 r) Φ.source := by
    intro q hq
    rw [hsrc]
    refine ⟨hUV hq.1, ?_⟩
    change Real.sqrt ((g q.1.1).inner q.1.2 (orthonormalFrameVector b e q.1 q.2)
      (orthonormalFrameVector b e q.1 q.2)) < r
    rw [orthonormalFrameVector_inner b e g q.1 (horth q.1 hq.1), real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
    simpa only [Metric.mem_ball, dist_zero_right] using hq.2
  have h := Φ.contMDiffOn_toFun.comp hFs hmaps
  have hlast := contMDiff_snd.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn h)
  simpa only [hF, F, Function.comp_def] using hlast


/-- The frame map as a continuous linear map in the fixed model topology. -/
private def frameCLM (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2) (p : ℝ × M) : E →L[ℝ] E :=
  ∑ i, (innerSL ℝ (b i)).smulRight (show E from e i p)

omit [FiniteDimensional ℝ E] [DecidableEq ι] [IsManifold I ∞ M] in
private theorem frameCLM_apply (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2) (p : ℝ × M) (v : E) :
    frameCLM b e p v = orthonormalFrameVector b e p v := by
  simp only [frameCLM, orthonormalFrameVector, sum_apply]
  rfl

omit [DecidableEq ι] in
private theorem mfderiv_normalMap_zero [I.Boundaryless] [T2Space (TangentBundle I M)]
    (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) :
    (mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) 0 : E →L[ℝ] E) =
        frameCLM b e p := by
  let L := frameCLM b e p
  have hL : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) L (0 : E) :=
    L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hexp := (expMap_contMDiffAt_zero (g p.1) p.2).mdifferentiableAt one_ne_zero
  have heq : (fun v : E => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) =
      (fun v : E => expMap (g p.1) p.2 (show TangentSpace I p.2 from v)) ∘ L := by
    funext v
    rw [Function.comp_apply, frameCLM_apply]
  rw [heq, mfderiv_comp_of_eq hexp hL L.map_zero,
    L.map_zero, mfderiv_expMap_at_zero (g p.1) p.2, mfderiv_eq_fderiv,
    L.fderiv]
  exact ContinuousLinearMap.id_comp L

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [DecidableEq ι] in
private theorem frameCLM_basis (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2) (p : ℝ × M) (j : ι) :
    frameCLM b e p (b j) = e j p := by
  classical
  rw [frameCLM_apply]
  simp [orthonormalFrameVector, b.inner_eq_ite]
  rfl

private theorem normalMap_gram_zero [I.Boundaryless] [T2Space (TangentBundle I M)]
    (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (i j : ι) :
    (g p.1).inner (expMap (g p.1) p.2 (orthonormalFrameVector b e p 0))
      (mfderiv 𝓘(ℝ, E) I (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) 0 (b i))
      (mfderiv 𝓘(ℝ, E) I (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) 0 (b j)) =
        if i = j then 1 else 0 := by
  have hcol (k : ι) :
      (mfderiv 𝓘(ℝ, E) I
        (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) 0 (b k) : E) =
        (e k p : E) := by
    have h := congrArg (fun A : E →L[ℝ] E => A (b k)) (mfderiv_normalMap_zero b e g p)
    exact h.trans (frameCLM_basis b e p k)
  have hz : expMap (g p.1) p.2 (orthonormalFrameVector b e p 0) = p.2 := by
    simp only [orthonormalFrameVector, inner_zero_right, zero_smul,
      Finset.sum_const_zero, expMap_zero]
  calc
    _ = (g p.1).inner (expMap (g p.1) p.2 (orthonormalFrameVector b e p 0))
        (show E from e i p) (show E from e j p) :=
      congrArg₂ (fun u v : E => (g p.1).inner
        (expMap (g p.1) p.2 (orthonormalFrameVector b e p 0)) u v) (hcol i) (hcol j)
    _ = if i = j then 1 else 0 := by rw [hz]; exact he i j

omit [FiniteDimensional ℝ E] in
/-- The actual full frame map is injective; metric positivity is used only explicitly. -/
private theorem frameCLM_injective (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0) :
    Function.Injective (frameCLM b e p) := by
  apply (injective_iff_map_eq_zero (frameCLM b e p)).mpr
  intro v hv
  have hz : (orthonormalFrameVector b e p v : E) = 0 := (frameCLM_apply b e p v).symm.trans hv
  have hi := orthonormalFrameVector_inner b e g p he v v
  rw [hz, map_zero] at hi
  exact inner_self_eq_zero.mp hi.symm


private theorem exists_normalMap_slice (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {V : Set (ℝ × M)} {r : ℝ}
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (p : ℝ × M) (hp : p ∈ V)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Ψ.source = Metric.ball 0 r ∧
      Ψ.target = {y | (p.1, p.2, y) ∈ Φ.target} ∧
      Ψ.toFun = (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) := by
  let L : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (frameCLM b e p).toLinearMap
    (frameCLM_injective b e g p he)).toContinuousLinearEquiv
  obtain ⟨Ψ₀, hS, hT, hΨ₀⟩ := exists_expMap_slice_diffeomorph_of_parameter_graph g Φ hF p.1 p.2
  let Ψ := L.toDiffeomorph.toPartialDiffeomorph.trans Ψ₀
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · ext v
    change (v ∈ Set.univ ∧ L v ∈ Ψ₀.source) ↔ v ∈ Metric.ball 0 r
    rw [hS, hsrc]
    change (v ∈ Set.univ ∧ p ∈ V ∧ Real.sqrt
      ((g p.1).inner p.2 (frameCLM b e p v) (frameCLM b e p v)) < r) ↔ _
    rw [frameCLM_apply, orthonormalFrameVector_inner b e g p he, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
    simp only [hp, mem_univ, true_and, Metric.mem_ball, dist_zero_right]
  · change Ψ₀.target ∩ Ψ₀.invFun ⁻¹' Set.univ = _
    simpa only [preimage_univ, inter_univ] using hT
  · funext v
    change Ψ₀.toFun (L v) = _
    rw [hΨ₀]
    exact congrArg (fun w : E => expMap (g p.1) p.2 w) (frameCLM_apply b e p v)


private theorem normalMap_paramGram_det_pos (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {V : Set (ℝ × M)} {r : ℝ}
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (p : ℝ × M) (hp : p ∈ V)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (v : E) (hv : v ∈ Metric.ball 0 r) :
    0 < (DifferentialGeometry.Integral.Measure.paramGramMatrix (g p.1)
      (fun w => expMap (g p.1) p.2 (orthonormalFrameVector b e p w)) v).det := by
  obtain ⟨Ψ, hS, _, hΨ⟩ := exists_normalMap_slice b e g Φ hsrc hF p hp he
  have hv' : v ∈ Ψ.source := by rw [hS]; exact hv
  have hd := DifferentialGeometry.Integral.Measure.paramGramMatrix_det_pos
    (g p.1) (DifferentialGeometry.PartialDiffeomorph.ofLE Ψ (show (1 : ℕ∞ω) ≤ ∞ by decide)) hv'
  change 0 < (DifferentialGeometry.Integral.Measure.paramGramMatrix (g p.1) Ψ v).det at hd
  have hf : (Ψ : E → M) = (fun w => expMap (g p.1) p.2 (orthonormalFrameVector b e p w)) := hΨ
  rwa [hf] at hd

private theorem contMDiffOn_normalMap_paramDensity (b : OrthonormalBasis ι ℝ E)
    (e : ι → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {U V : Set (ℝ × M)} {r : ℝ} (hU : IsOpen U) (hUV : U ⊆ V) (hUJ : U ⊆ J ×ˢ univ)
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) U)
    (horth : ∀ p ∈ U, ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd))) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × E => DifferentialGeometry.Integral.Measure.paramDensity (g q.1.1)
        (fun w => expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 w)) q.2)
      (U ×ˢ Metric.ball 0 r) := by
  have hY := contMDiffOn_normalMap b e g hUV he horth Φ hsrc hF
  intro q hq
  have hmetric := (hg (q.1.1, expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))
    ⟨(hUJ hq.1).1, mem_univ _⟩).contMDiffAt
      ((hJ.prod isOpen_univ).mem_nhds ⟨(hUJ hq.1).1, mem_univ _⟩)
  have hbase : ContMDiffAt ((𝓘(ℝ, ℝ).prod I).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : (ℝ × M) × M => (z.1.1, z.2))
      (q.1, expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2)) :=
    contMDiffAt_fst.fst.prodMk contMDiffAt_snd
  have hmetric' := hmetric.comp
    (q.1, expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2)) hbase
  apply ContMDiffAt.contMDiffWithinAt
  apply DifferentialGeometry.Integral.Measure.contMDiffAt_paramDensity_family
    (g := fun p : ℝ × M => g p.1)
    (Φ := fun p v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v))
    (IP := 𝓘(ℝ, ℝ).prod I) (n := (⊤ : ℕ∞)) hmetric'
  · rw [show Function.uncurry (fun (p : ℝ × M) (v : E) =>
        expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) =
      (fun q : (ℝ × M) × E => expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2)) from rfl]
    simpa using (hY q hq).contMDiffAt ((hU.prod Metric.isOpen_ball).mem_nhds hq)
  · exact (normalMap_paramGram_det_pos b e g Φ hsrc hF q.1 (hUV hq.1)
      (horth q.1 hq.1) q.2 hq.2).ne'







open MeasureTheory DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At an actual orthonormal derivative the Euclidean-normalized density is one. -/
private theorem normalized_paramDensity_eq_one_of_orthonormal_derivative
    (g : SmoothRiemannianMetric I M) (Ψ : E → M) (v : E)
    (b : OrthonormalBasis ι ℝ E)
    (hb : ∀ i j, g.inner (Ψ v)
      (mfderiv 𝓘(ℝ, E) I Ψ v (b i))
      (mfderiv 𝓘(ℝ, E) I Ψ v (b j)) = if i = j then 1 else 0) :
    (Measure.addHaarScalarFactor (modelHaar (E := E)) volume : ℝ) *
      paramDensity g Ψ v = 1 := by
  rw [modelHaarScalarFactor_mul_paramDensity g Ψ v b]
  have h : Matrix.of (fun i j => g.inner (Ψ v)
      (mfderiv 𝓘(ℝ, E) I Ψ v (b i))
      (mfderiv 𝓘(ℝ, E) I Ψ v (b j))) = (1 : Matrix ι ι ℝ) := by
    ext i j
    simpa only [Matrix.of_apply, Matrix.one_apply] using hb i j
  rw [h, Matrix.det_one, Real.sqrt_one]

/-- The actual Euclidean normal-map Jacobian, not a separately chosen density. -/
def normalCoordinateDensity (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) (v : E) : ℝ :=
  Real.sqrt (Matrix.of fun i j =>
    (g p.1).inner (expMap (g p.1) p.2 (orthonormalFrameVector b e p v))
      (mfderiv 𝓘(ℝ, E) I (fun w => expMap (g p.1) p.2 (orthonormalFrameVector b e p w)) v (b i))
      (mfderiv 𝓘(ℝ, E) I
        (fun w => expMap (g p.1) p.2 (orthonormalFrameVector b e p w)) v (b j))).det

private theorem contMDiffOn_normalCoordinateDensity
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {U V : Set (ℝ × M)} {r : ℝ} (hU : IsOpen U) (hUV : U ⊆ V) (hUJ : U ⊆ J ×ˢ univ)
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) U)
    (horth : ∀ p ∈ U, ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd))) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × E => normalCoordinateDensity b e g q.1 q.2)
      (U ×ˢ Metric.ball 0 r) := by
  have hd := contMDiffOn_normalMap_paramDensity b e g hJ hg hU hUV hUJ he horth Φ hsrc hF
  have hc := (contMDiffOn_const (c := (Measure.addHaarScalarFactor
    (modelHaar (E := E)) volume : ℝ))).mul hd
  apply hc.congr
  intro q _
  exact (modelHaarScalarFactor_mul_paramDensity (g q.1.1)
    (fun w => expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 w)) q.2 b).symm

private theorem normalCoordinateDensity_pos (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {V : Set (ℝ × M)} {r : ℝ}
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (p : ℝ × M) (hp : p ∈ V)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (v : E) (hv : v ∈ Metric.ball 0 r) : 0 < normalCoordinateDensity b e g p v := by
  rw [normalCoordinateDensity, ← modelHaarScalarFactor_mul_paramDensity (g p.1)
    (fun w => expMap (g p.1) p.2 (orthonormalFrameVector b e p w)) v b]
  apply mul_pos
  · exact NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (modelHaar (E := E)) volume)
  · exact Real.sqrt_pos.mpr (normalMap_paramGram_det_pos b e g Φ hsrc hF p hp he v hv)

private theorem normalCoordinateDensity_zero [I.Boundaryless] [T2Space (TangentBundle I M)]
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0) :
    normalCoordinateDensity b e g p 0 = 1 := by
  rw [normalCoordinateDensity, ← modelHaarScalarFactor_mul_paramDensity (g p.1)
    (fun w => expMap (g p.1) p.2 (orthonormalFrameVector b e p w)) 0 b]
  exact normalized_paramDensity_eq_one_of_orthonormal_derivative (g p.1) _ 0 b
    (normalMap_gram_zero b e g p he)

private theorem map_volume_normalCoordinateDensity [T2Space M] [SigmaCompactSpace M]
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {V : Set (ℝ × M)} {r : ℝ}
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (p : ℝ × M) (hp : p ∈ V)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    {K : Set E} (hK : MeasurableSet K) (hKr : K ⊆ Metric.ball 0 r) :
    Measure.map (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v))
      ((volume.restrict K).withDensity
        (fun v => ENNReal.ofReal (normalCoordinateDensity b e g p v))) =
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (I := I) (M := M) (g p.1)).restrict
          ((fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' K) := by
  obtain ⟨Ψ, hS, _, hΨ⟩ := exists_normalMap_slice b e g Φ hsrc hF p hp he
  have hsource : K ⊆ Ψ.source := by rw [hS]; exact hKr
  have hsmooth := Ψ.contMDiffOn_toFun.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)
  have hinj := Ψ.injOn.mono hsource
  have hf : (Ψ : E → M) = (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) := hΨ
  rw [hf] at hsmooth hinj
  exact map_volume_withDensity_orthonormalGram (g p.1) _ b Ψ.open_source hK
    hsource hsmooth hinj

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

/-- Actual complete smooth metric coefficients produce the frame, normal map,
and its smooth positive Euclidean volume density on one common local ball. -/
theorem exists_uniform_normal_density_atlas
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ univ) :
    ∃ V : Set (ℝ × M), IsOpen V ∧ C ⊆ V ∧ V ⊆ J ×ˢ univ ∧
      ∃ r : ℝ, 0 < r ∧ ∀ p₀ ∈ V,
      ∃ U : Set (ℝ × M), IsOpen U ∧ p₀ ∈ U ∧ U ⊆ V ∧
      ∃ e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2,
        (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
          (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) U) ∧
        (∀ p ∈ U, ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0) ∧
        ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I ∞
          (fun q : (ℝ × M) × E => expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))
          (U ×ˢ Metric.ball 0 r) ∧
        ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
          (fun q : (ℝ × M) × E => normalCoordinateDensity b e g q.1 q.2)
          (U ×ˢ Metric.ball 0 r) ∧
        (∀ p ∈ U, ∀ v ∈ Metric.ball 0 r, 0 < normalCoordinateDensity b e g p v) ∧
        (∀ p ∈ U, normalCoordinateDensity b e g p 0 = 1) ∧
        (∀ p ∈ U, ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
          Ψ.source = Metric.ball 0 r ∧ Ψ.target = riemannianBallOf (g p.1) p.2 r ∧
          Ψ.toFun = (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v))) ∧
        (∀ p ∈ U,
          (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' Metric.ball 0 r =
          riemannianBallOf (g p.1) p.2 r) ∧
        (∀ p ∈ U, ∀ K : Set E, MeasurableSet K → K ⊆ Metric.ball 0 r →
          Measure.map (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v))
            ((volume.restrict K).withDensity
        (fun v => ENNReal.ofReal (normalCoordinateDensity b e g p v))) =
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M)
            (g p.1)).restrict
              ((fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' K)) := by
  obtain ⟨V, hV, hCV, hVJ, r, hr, Φ, hsrc, htarget, _, _, _, _, hF⟩ :=
    exists_expMap_uniform_normal_neighborhood g hJ hcomplete hg
      hC hCJ
      isOpen_univ (fun _ _ => mem_univ _)
  refine ⟨V, hV, hCV, hVJ, r, hr, ?_⟩
  intro p₀ hpV
  obtain ⟨U, hU, hpU, hUV, e, he, horth⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_contMDiffOn_metric_family_orthonormal_frame
      (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯)
      (fun p => g p.1) hV (hg.mono hVJ) p₀ hpV
  have hUJ := hUV.trans hVJ
  refine ⟨U, hU, hpU, hUV, e, he, horth,
    contMDiffOn_normalMap b e g hUV he horth Φ hsrc hF,
    contMDiffOn_normalCoordinateDensity b e g hJ hg hU hUV hUJ he horth Φ hsrc hF,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp v hv
    exact normalCoordinateDensity_pos b e g Φ hsrc hF p (hUV hp) (horth p hp) v hv
  · intro p hp
    exact normalCoordinateDensity_zero b e g p (horth p hp)
  · intro p hp
    obtain ⟨Ψ, hS, hT, hΨ⟩ := exists_normalMap_slice b e g Φ hsrc hF p (hUV hp) (horth p hp)
    refine ⟨Ψ, hS, ?_, hΨ⟩
    rw [hT, htarget]
    ext y
    simp only [mem_ofPred_eq, hUV hp, true_and]
  · intro p hp
    obtain ⟨Ψ, hS, hT, hΨ⟩ := exists_normalMap_slice b e g Φ hsrc hF p (hUV hp) (horth p hp)
    have hi := Ψ.toPartialEquiv.image_source_eq_target
    change Ψ.toFun '' Ψ.source = Ψ.target at hi
    rw [hΨ, hS, hT, htarget] at hi
    exact hi.trans (by ext y; simp only [mem_ofPred_eq, hUV hp, true_and])
  · intro p hp K hK hKr
    exact map_volume_normalCoordinateDensity b e g Φ hsrc hF p (hUV hp) (horth p hp) hK hKr


/-- A supplied actual smooth orthonormal frame yields uniform normal coordinates
and their actual Euclidean volume density near a compact set of centers. The
normal balls remain inside any prescribed open set containing those centers. -/
theorem exists_uniform_normal_density_of_frame_with_image_subset
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {A : Set (ℝ × M)} (hA : IsOpen A) (hAJ : A ⊆ J ×ˢ univ)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (he : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) A)
    (horth : ∀ p ∈ A, ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCA : C ⊆ A)
    {O : Set M} (hO : IsOpen O) (hCO : ∀ p ∈ C, p.2 ∈ O) :
    ∃ V : Set (ℝ × M), IsOpen V ∧ C ⊆ V ∧ V ⊆ A ∧
      ∃ r : ℝ, 0 < r ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I ∞
        (fun q : (ℝ × M) × E => expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))
        (V ×ˢ Metric.ball 0 r) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun q : (ℝ × M) × E => normalCoordinateDensity b e g q.1 q.2)
        (V ×ˢ Metric.ball 0 r) ∧
      (∀ p ∈ V, ∀ v ∈ Metric.ball 0 r, 0 < normalCoordinateDensity b e g p v) ∧
      (∀ p ∈ V, normalCoordinateDensity b e g p 0 = 1) ∧
      (∀ p ∈ V, ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
        Ψ.source = Metric.ball 0 r ∧ Ψ.target = riemannianBallOf (g p.1) p.2 r ∧
        Ψ.toFun = (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v))) ∧
      (∀ p ∈ V,
        (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' Metric.ball 0 r =
        riemannianBallOf (g p.1) p.2 r) ∧
      (∀ p ∈ V, ∀ K : Set E, MeasurableSet K → K ⊆ Metric.ball 0 r →
        Measure.map (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v))
          ((volume.restrict K).withDensity
      (fun v => ENNReal.ofReal (normalCoordinateDensity b e g p v))) =
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M)
          (g p.1)).restrict
            ((fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' K)) ∧
      (∀ p ∈ V, riemannianBallOf (g p.1) p.2 r ⊆ O) := by
  obtain ⟨V₀, hV₀, hCV₀, hV₀J, r₀, hr₀, Φ₀, hsrc₀, _, _, _, _, _, hF₀⟩ :=
    exists_expMap_uniform_normal_neighborhood g hJ hcomplete hg
      hC (hCA.trans hAJ) isOpen_univ (fun _ _ => mem_univ _)
  let D : Set (ℝ × TangentBundle I M) :=
    Φ₀.source ∩ Φ₀.toFun ⁻¹' (univ ×ˢ (univ ×ˢ O))
  have hD : IsOpen D :=
    Φ₀.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ₀.open_source
      (isOpen_univ.prod (isOpen_univ.prod hO))
  have hCD : ∀ p ∈ C, (p.1, (⟨p.2, (0 : E)⟩ : TangentBundle I M)) ∈ D := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [hsrc₀]
      refine ⟨hCV₀ hp, ?_⟩
      change Real.sqrt ((g p.1).inner p.2 (0 : TangentSpace I p.2) 0) < r₀
      simpa only [map_zero, Real.sqrt_zero] using hr₀
    · change Φ₀.toFun (p.1, (⟨p.2, (0 : E)⟩ : TangentBundle I M)) ∈
        univ ×ˢ (univ ×ˢ O)
      rw [hF₀]
      refine ⟨mem_univ _, mem_univ _, ?_⟩
      change expMap (I := I) (g p.1) p.2 (0 : TangentSpace I p.2) ∈ O
      rw [expMap_zero (I := I)]
      exact hCO p hp
  obtain ⟨W, hW, hCW, hWJ, r, hr, Φ, hsrc, htarget, hsubD, _, _, _, hF⟩ :=
    exists_expMap_uniform_normal_neighborhood g hJ hcomplete hg
      hC (hCA.trans hAJ) hD hCD
  let V := W ∩ A
  have hV : IsOpen V := hW.inter hA
  have hVW : V ⊆ W := inter_subset_left
  have hVA : V ⊆ A := inter_subset_right
  have hVJ : V ⊆ J ×ˢ univ := hVW.trans hWJ
  have heV : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, e i p⟩ : TangentBundle I M)) V :=
    fun i => (he i).mono hVA
  have hoV : ∀ p ∈ V, ∀ i j,
      (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0 :=
    fun p hp => horth p (hVA hp)
  have himage : ∀ p ∈ V,
      (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' Metric.ball 0 r =
        riemannianBallOf (g p.1) p.2 r := by
    intro p hp
    obtain ⟨Ψ, hS, hT, hΨ⟩ := exists_normalMap_slice b e g Φ hsrc hF p (hVW hp) (hoV p hp)
    have hi := Ψ.toPartialEquiv.image_source_eq_target
    change Ψ.toFun '' Ψ.source = Ψ.target at hi
    rw [hΨ, hS, hT, htarget] at hi
    exact hi.trans (by ext y; simp only [mem_ofPred_eq, hVW hp, true_and])
  refine ⟨V, hV, (fun p hp => ⟨hCW hp, hCA hp⟩), hVA, r, hr,
    contMDiffOn_normalMap b e g hVW heV hoV Φ hsrc hF,
    contMDiffOn_normalCoordinateDensity b e g hJ hg hV hVW hVJ heV hoV Φ hsrc hF,
    ?_, ?_, ?_, himage, ?_, ?_⟩
  · intro p hp v hv
    exact normalCoordinateDensity_pos b e g Φ hsrc hF p (hVW hp) (hoV p hp) v hv
  · intro p hp
    exact normalCoordinateDensity_zero b e g p (hoV p hp)
  · intro p hp
    obtain ⟨Ψ, hS, hT, hΨ⟩ := exists_normalMap_slice b e g Φ hsrc hF p (hVW hp) (hoV p hp)
    refine ⟨Ψ, hS, ?_, hΨ⟩
    rw [hT, htarget]
    ext y
    simp only [mem_ofPred_eq, hVW hp, true_and]
  · intro p hp K hK hKr
    exact map_volume_normalCoordinateDensity b e g Φ hsrc hF p (hVW hp) (hoV p hp) hK hKr
  · intro p hp y hy
    rw [← himage p hp] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    have hq : (p.1, (⟨p.2, orthonormalFrameVector b e p v⟩ : TangentBundle I M)) ∈
        Φ.source := by
      rw [hsrc]
      refine ⟨hVW hp, ?_⟩
      change Real.sqrt ((g p.1).inner p.2 (orthonormalFrameVector b e p v)
        (orthonormalFrameVector b e p v)) < r
      rw [orthonormalFrameVector_inner b e g p (hoV p hp), real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
      simpa only [Metric.mem_ball, dist_zero_right] using hv
    have hqD := (hsubD hq).2
    change Φ₀.toFun (p.1, (⟨p.2, orthonormalFrameVector b e p v⟩ : TangentBundle I M)) ∈
      univ ×ˢ (univ ×ˢ O) at hqD
    rw [hF₀] at hqD
    exact hqD.2.2

end DifferentialGeometry.Geometry.Riemannian.Exponential
