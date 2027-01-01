/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyJets

/-! # Moving compact actions of the real entropy tensor -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)

/-- The two physical compact integrals are continuous on the
regular open time set. No bound independent of χ is required. -/
def nativeEntropyLocalizationContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ U : Set ℝ, IsOpen U → U ⊆ D.regular →
    ∀ (ρ v : ℝ → Sc) (T : ℝ),
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => ρ p.1 p.2) (U ×ˢ univ) →
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ) →
    (∀ t ∈ U, ∀ x, 0 < ρ t x) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    let C := fun t => nativeEntropyCost (g t) (v t) (T - t)
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => C p.1 p.2) (U ×ˢ univ) ∧
      ∀ χ : Sc, HasCompactSupport χ →
        let H := fun t x => ρ t x * (χ x * C t x)
        let K := fun t => nativeEntropyRemainder (g t) (ρ t) χ (v t) (T - t)
        ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => K p.1 p.2) (U ×ˢ univ) ∧
          (∀ t ∈ U, Integrable (H t) (μ t) ∧ Integrable (K t) (μ t)) ∧
          ContinuousOn (fun t => ∫ x, H t x ∂μ t) U ∧ ContinuousOn (fun t => ∫ x, K t x ∂μ t) U

open DifferentialGeometry.Tensor.Coordinates
open private inverse_at spatial_derivative from
  RicciFlow.Geometry.Flow.RicciFlow.NativeProjectedSmooth
open private frame_orthonormal ortho_trace nablaBilinear_eq_totalNabla from
  RicciFlow.Geometry.Operator.KahlerDirichletHessian
open private evaluate_slot from RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyJets
open private correction_linear from RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyYoung
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance : IsManifold II 1 M := IsManifold.of_le (n := ∞) (by decide)
variable {D : RealTimeInterval} {U : Set ℝ}
local notation "Bil" => BilinearField (E := E) (M := M)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma trace_chart (g : Met) (B : Bil) (z x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace II) z).baseSet) :
    let e := smoothOrthoFrameBasis g x
    let b := fun i => chartBasisVecFiber (I := II) z i x
    (∑ i, B x (e i) (e i)) = ∑ i, ∑ j, chartInvGramMatrix g z x i j * B x (b i) (b j) := by
  intro e b
  have h := linearMap_trace_eq_sum_inv_inner_apply g x _ _
    (chartInvGram_inverse g z hx) (raised g B x)
  rw [ortho_trace g x e (frame_orthonormal g x)] at h
  simp only [chartBasisFamily_apply, inner_raised] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [g.symm, inner_raised]

omit [SigmaCompactSpace M] in
private lemma trace_joint (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (ho : IsOpen U) (hu : U ⊆ D.regular) (B : ℝ → Bil)
    (hb : ∀ X Y : Vec, ContMDiffOn PP 𝓘(ℝ) ∞
      (fun p : ℝ × M => B p.1 p.2 (X p.2) (Y p.2)) (U ×ˢ univ)) :
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      let e := smoothOrthoFrameBasis (S.family.metric p.1) p.2
      ∑ i, B p.1 p.2 (e i) (e i)) (U ×ˢ univ) := by
  rintro ⟨t, z⟩ hp
  obtain ⟨X, hX, he⟩ := exists_smooth_chartBasisExtension (I := II) z
  let e := fun i => (⟨X i, hX i⟩ : Vec)
  let g := S.family.metric
  let Q := fun p : ℝ × M => ∑ i, ∑ j, chartInvGramMatrix (g p.1) z p.2 i j *
    B p.1 p.2 (X i p.2) (X j p.2)
  have hn := (ho.prod (isOpen_univ (X := M))).mem_nhds hp
  have hq : ContMDiffAt PP 𝓘(ℝ) ∞ Q (t, z) := by
    apply ContMDiffAt.sum
    intro i _
    apply ContMDiffAt.sum
    intro j _
    exact (inverse_at S hS z i j (hu hp.1)).mul ((hb (e i) (e j) _ hp).contMDiffAt hn)
  refine (hq.congr_of_eventuallyEq ?_).contMDiffWithinAt
  let a := trivializationAt E (TangentSpace II) z
  have hz : z ∈ a.baseSet := mem_baseSet_trivializationAt E (TangentSpace II) z
  filter_upwards [(continuous_snd.tendsto (t, z)).eventually (a.open_baseSet.mem_nhds hz),
    (continuous_snd.tendsto (t, z)).eventually he] with p h h'
  simp only [Q, h']
  exact trace_chart (g p.1) (B p.1) z p.2 h

omit [SigmaCompactSpace M] in
private lemma square_joint (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (ho : IsOpen U) (hu : U ⊆ D.regular) (B : ℝ → Bil)
    (hb : ∀ X Y : Vec, ContMDiffOn PP 𝓘(ℝ) ∞
      (fun p : ℝ × M => B p.1 p.2 (X p.2) (Y p.2)) (U ×ˢ univ)) :
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      tensorSq (S.family.metric p.1) (B p.1) p.2) (U ×ˢ univ) := by
  let e := fun t x => smoothOrthoFrameBasis (S.family.metric t) x
  let L := fun t x j => (B t x).flip (e t x j)
  let A : ℝ → Bil := fun t x => ∑ j, (L t x j).smulRight (L t x j)
  have ha (t : ℝ) (x : M) (X Y : TangentSpace II x) :
      A t x X Y = ∑ j, B t x X (e t x j) * B t x Y (e t x j) := by
    simp only [A, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, L, LinearMap.flip_apply]
  have hs (X Y : Vec) : ContMDiffOn PP 𝓘(ℝ) ∞
      (fun p : ℝ × M => A p.1 p.2 (X p.2) (Y p.2)) (U ×ˢ univ) := by
    simp only [ha]
    exact trace_joint S hS ho hu
      (fun t x => (B t x (X x)).smulRight (B t x (Y x))) fun V W =>
        (hb X V).mul (hb Y W)
  refine (trace_joint S hS ho hu A hs).congr ?_
  intro p _
  simp only [ha, tensorSq, tensorPair, e]

omit [SigmaCompactSpace M] in
private lemma nabla_slots (g : Met) (v : Sc) (q : ℝ) (Z : Vec) :
    ∃ R : Bil, ∀ x X Y, R x X Y = nablaBilinear g (nativeEntropyForm g v q) x X Y (Z x) := by
  obtain ⟨A, hA⟩ := (native_entropy_flux g v q).2.2.1
  let T := totalNabla0SFun 2 (LeviCivita g) A
  let f := fun x (X Y : TangentSpace II x) => T x ![X, Y, Z x]
  have l (x : M) (X Y : TangentSpace II x) :
      (T x).toContinuousLinearMap ![0, Y, Z x] 0 X = f x X Y := by
    change T x (Function.update ![0, Y, Z x] 0 X) = _
    unfold f
    congr 1
    ext i
    fin_cases i <;> rfl
  have r (x : M) (X Y : TangentSpace II x) :
      (T x).toContinuousLinearMap ![X, 0, Z x] 1 Y = f x X Y := by
    change T x (Function.update ![X, 0, Z x] 1 Y) = _
    unfold f
    congr 1
    ext i
    fin_cases i <;> rfl
  let R : Bil := fun x => LinearMap.mk₂ ℝ (f x)
    (fun _ _ _ => by simp only [← l x, map_add])
    (fun _ _ _ => by simp only [← l x, map_smul])
    (fun _ _ _ => by simp only [← r x, map_add])
    (fun _ _ _ => by simp only [← r x, map_smul])
  exact ⟨R, fun x X Y => (nablaBilinear_eq_totalNabla g _ A hA x X Y (Z x)).symm⟩

omit [SigmaCompactSpace M] in
private lemma divergence_joint (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (ho : IsOpen U) (hu : U ⊆ D.regular)
    (v : ℝ → Sc) (T : ℝ)
    (hv : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ)) (Z : Vec) :
    let g := S.family.metric
    let B := fun t => nativeEntropyForm (g t) (v t) (T - t)
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => tensorDiv (g p.1) (B p.1) p.2 (Z p.2))
      (U ×ˢ univ) := by
  intro g B
  choose R hr using fun t => nabla_slots (g t) (v t) (T - t) Z
  have ha (X Y : Vec) : ContMDiffOn PP 𝓘(ℝ) ∞
      (fun p : ℝ × M => R p.1 p.2 (X p.2) (Y p.2)) (U ×ˢ univ) := by
    simp only [hr]
    exact (native_entropy_jets S hS U ho hu v T hv X Y Z).2
  refine (trace_joint S hS ho hu R ha).congr ?_
  intro p _
  simp only [hr, tensorDiv, B, g]

omit [SigmaCompactSpace M] in
private lemma correction_joint (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (ho : IsOpen U) (hu : U ⊆ D.regular)
    (ρ v : ℝ → Sc) (T : ℝ) (χ : Sc)
    (hρ : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => ρ p.1 p.2) (U ×ˢ univ))
    (hv : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ)) (Z : Vec) :
    let g := S.family.metric
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      nativeEntropyCorrection (g p.1) (ρ p.1) χ (v p.1) (T - p.1) p.2 (Z p.2))
      (U ×ˢ univ) := by
  intro g
  let B := fun t => nativeEntropyForm (g t) (v t) (T - t)
  let h := fun t => ρ t * χ
  have hh : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => h p.1 p.2) (U ×ˢ univ) :=
    hρ.mul (χ.contMDiff.comp contMDiff_snd).contMDiffOn
  have hg (W : Vec) : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      (g p.1).inner p.2 (gradFun (g p.1) (h p.1) p.2) (W p.2)) (U ×ˢ univ) := by
    simp only [Connection.gradFun_metricDual_mvfderiv]
    exact spatial_derivative ho hh W.contMDiff
  have ha := evaluate_slot S hS ho hu (fun t x => B t x (Z x))
    (fun t x => gradFun (g t) (h t) x)
    (fun W => (native_entropy_jets S hS U ho hu v T hv Z Z W).1) hg
  exact ha.add (hh.mul (divergence_joint S hS ho hu v T hv Z))

omit [SigmaCompactSpace M] in
private lemma remainder_joint (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (ho : IsOpen U) (hu : U ⊆ D.regular)
    (ρ v : ℝ → Sc) (T : ℝ) (χ : Sc)
    (hρ : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => ρ p.1 p.2) (U ×ˢ univ))
    (hv : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ))
    (hp : ∀ t ∈ U, ∀ x, 0 < ρ t x) :
    let g := S.family.metric
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      nativeEntropyRemainder (g p.1) (ρ p.1) χ (v p.1) (T - p.1) p.2) (U ×ˢ univ) := by
  intro g
  choose L hl using fun t x => correction_linear (g t) (ρ t) χ (v t) (T - t) x
  let A : ℝ → Bil := fun t x => (L t x).smulRight (L t x)
  have he (t : ℝ) (x : M) (X Y : TangentSpace II x) :
      A t x X Y = nativeEntropyCorrection (g t) (ρ t) χ (v t) (T - t) x X *
        nativeEntropyCorrection (g t) (ρ t) χ (v t) (T - t) x Y := by
    simp only [A, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, hl]
  have ha (X Y : Vec) : ContMDiffOn PP 𝓘(ℝ) ∞
      (fun p : ℝ × M => A p.1 p.2 (X p.2) (Y p.2)) (U ×ˢ univ) := by
    simp only [he]
    have h := correction_joint S hS ho hu ρ v T χ hρ hv
    exact (h X).mul (h Y)
  have hq : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => 4 / ρ p.1 p.2) (U ×ˢ univ) :=
    (contMDiffOn_const (c := (4 : ℝ))).div₀ hρ fun p h => (hp p.1 h.1 p.2).ne'
  refine (hq.mul (trace_joint S hS ho hu A ha)).congr ?_
  intro p _
  simp only [nativeEntropyRemainder, pow_two, Pi.mul_apply, he, g]

open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

omit [SigmaCompactSpace M] in
private lemma remainder_zero (g : Met) (ρ χ v : Sc) (q : ℝ) (x : M)
    (hx : x ∉ tsupport χ) : nativeEntropyRemainder g ρ χ v q x = 0 := by
  have hz : ⇑(ρ * χ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    exact (congrArg (ρ y * ·) hy).trans (mul_zero _)
  have hg := gradFun_eq_zero_of_eventuallyEq_zero g hz
  simp only [nativeEntropyRemainder, nativeEntropyCorrection, hz.self_of_nhds, hg, map_zero]
  simp

private lemma compact_action (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (hu : U ⊆ D.regular) (f : ℝ → M → ℝ)
    (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    {K : Set M} (hk : IsCompact K) (hz : ∀ t ∈ U, ∀ x ∉ K, f t x = 0) :
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    (∀ t ∈ U, Integrable (f t) (μ t)) ∧ ContinuousOn (fun t => ∫ x, f t x ∂μ t) U := by
  refine ⟨?_, continuousOn_integral_riemannianVolumeMeasure_of_compact_support S.family.metric
    (fun α i j => (hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) hu α i j).continuousOn) f hf hk hz⟩
  intro t ht
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
    (S.family.metric t) (slice_cont hf ht)
  exact HasCompactSupport.of_support_subset_isCompact hk fun x h =>
    Classical.byContradiction fun h' => h (hz t ht x h')

/-- Use inverse Gram contractions for the scalar norms, then
integrate on a fixed compact support with moving volume. -/
theorem native_entropy_localization (S : SolutionOn (I := II) (M := M) D) :
    nativeEntropyLocalizationContract S := by
  intro hS U ho hu ρ v T hρ hv hp g μ C
  have hc : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => C p.1 p.2) (U ×ˢ univ) :=
    square_joint S hS ho hu (fun t => nativeEntropyForm (g t) (v t) (T - t))
      fun X Y => (native_entropy_jets S hS U ho hu v T hv X X Y).1
  refine ⟨hc, ?_⟩
  intro χ hs H K
  have hk := remainder_joint S hS ho hu ρ v T χ hρ hv hp
  have hh : ContinuousOn (fun p : ℝ × M => H p.1 p.2) (U ×ˢ univ) :=
    hρ.continuousOn.mul ((χ.contMDiff.continuous.comp continuous_snd).continuousOn.mul
      hc.continuousOn)
  obtain ⟨hi, ht⟩ := compact_action S hS hu H hh (K := tsupport χ) hs
    (fun t _ x hx => by simp [H, image_eq_zero_of_notMem_tsupport hx])
  obtain ⟨hj, hu'⟩ := compact_action S hS hu K hk.continuousOn (K := tsupport χ) hs
    (fun t _ x hx => remainder_zero (g t) (ρ t) χ (v t) (T - t) x hx)
  exact ⟨hk, fun t h => ⟨hi t h, hj t h⟩, ht, hu'⟩

end DifferentialGeometry.PDE.RicciFlow
end
