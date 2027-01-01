/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTangentRegularity
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
import DifferentialGeometry.Topology.Manifold.CompactCutoff

/-! # Compact scalar tests for the Hermitian Hessian -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
universe uE
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The scalar test is fixed before the varying scalar and its open set.
Only the values on the support matter. -/
def nativeHermitianTest (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v χ Q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : Prop :=
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let P := fun u => tensorPair g (hermitianHessian g v) (hermitianHessian g u)
  tsupport (Q : M → ℝ) ⊆ tsupport (χ : M → ℝ) ∧
    ∀ (O : Set M), IsOpen O → tsupport (χ : M → ℝ) ⊆ O →
    ∀ u : M → ℝ, (∀ x ∈ O, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u x) →
      Integrable (fun x => χ x * P u x) μ ∧ Integrable (fun x => u x * Q x) μ ∧
      (∫ x, χ x * P u x ∂μ) = ∫ x, u x * Q x ∂μ

/-- Two compact Green transfers put both derivatives on a fixed smooth test. -/
def nativeHermitianTestContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g → ∀ v χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport χ →
    ∃ Q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, nativeHermitianTest g v χ Q

/-- A supporting affine functional on scalar values, with equality at the
test field on its weighted square. -/
def nativeHermitianMinorantContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g → ∀ v χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport χ →
    (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let H := fun u => tensorSq g (hermitianHessian g u)
    ∃ Q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, nativeHermitianTest g v χ Q ∧
      Integrable (fun x => χ x * H v x) μ ∧
      (∫ x, v x * Q x ∂μ) = (∫ x, χ x * H v x ∂μ) ∧
      ∀ O Ω : Set M, IsOpen O → MeasurableSet Ω → tsupport (χ : M → ℝ) ⊆ O → O ⊆ Ω →
      ∀ u : M → ℝ, (∀ x ∈ O, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u x) →
        Integrable (H u) (μ.restrict Ω) →
          2 * (∫ x, u x * Q x ∂μ) - (∫ x, χ x * H v x ∂μ) ≤ ∫ x in Ω, H u x ∂μ

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
open private frame_orthonormal ortho_repr divergence_eq_sum cov_raised_hermitian from
  RicciFlow.Geometry.Operator.KahlerDirichletHessian
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair

private local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)

local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯
local notation "Vec" => Cₛ^∞⟮𝓘(ℝ, E); E, (fun p : M => TangentSpace 𝓘(ℝ, E) p)⟯
local notation "Met" => SmoothRiemannianMetric 𝓘(ℝ, E) M

-- Polarize the contraction in KahlerDirichletHessian, keeping the
-- differentiated tensor and the gradient independent.
omit [SigmaCompactSpace M] in
private theorem mixed_contraction (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E), hermitianHessian g v x
      (LeviCivita g (gradientFun g u) x (smoothOrthoFrameBasis g x i))
      (smoothOrthoFrameBasis g x i)) =
      tensorPair g (hermitianHessian g v) (hessFun g u) x := by
  classical
  let e := smoothOrthoFrameBasis g x
  unfold tensorPair
  apply Finset.sum_congr rfl
  intro i _
  let W := LeviCivita g (gradientFun g u) x (e i)
  change hermitianHessian g v x W (e i) = _
  conv_lhs => rw [← e.sum_repr W]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [ortho_repr g x e (frame_orthonormal g x) W j]
  have hw : g.inner x W (e j) = hessFun g u x (e i) (e j) :=
    (hessFun_eq_cov_grad g u.contMDiff x (e i) (e j)).symm
  rw [g.symm x (e j) W, hw, hermitianHessian_symm g v x (e j) (e i)]
  ring

omit [SigmaCompactSpace M] in
private theorem mixed_divergence (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    divergence (LeviCivita g)
      (fun p => raised g (hermitianHessian g v) p (gradientFun g u p)) x =
      mvfderiv 𝓘(ℝ, E) (fun p => ΔG g v p) x (gradientFun g u x) / 2 +
        tensorPair g (hermitianHessian g v) (hermitianHessian g u) x := by
  let V : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type uE)⟯ :=
    ⟨gradientFun g u, gradientFun_smooth g u.contMDiff⟩
  calc
    _ = ∑ i : Fin (Module.finrank ℝ E),
        (nablaBilinear g (hermitianHessian g v) x (smoothOrthoFrameBasis g x i)
          (V x) (smoothOrthoFrameBasis g x i) +
        hermitianHessian g v x (LeviCivita g V x (smoothOrthoFrameBasis g x i))
          (smoothOrthoFrameBasis g x i)) := by
      rw [divergence_eq_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact cov_raised_hermitian g hg v V x _ _
    _ = tensorDiv g (hermitianHessian g v) x (V x) +
        tensorPair g (hermitianHessian g v) (hessFun g u) x := by
      rw [Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        exact nablaBilinear_symm g _ (hermitianHessian_symm g v) x _ _ _
      · exact mixed_contraction g v u x
    _ = _ := by
      have hJ : twist (hermitianHessian g v) = hermitianHessian g v := by
        funext p
        ext Y Z
        exact hermitianHessian_canonicalJ g v p Y Z
      rw [tensorDiv_hermitianHessian g hg]
      exact congrArg (_ + ·)
        (tensorPair_invariant_projection g hg.1 _ (hessFun g u) hJ x).symm



private def hermitianField (g : Met) (hg : IsKahler g) (v u : Sc) : Vec :=
  ⟨fun x => raised g (hermitianHessian g v) x (gradG g u x),
    raised_hermitian_smooth g hg v (gradG g u)⟩

private def lapField (g : Met) (v χ : Sc) : Vec :=
  smoothSmul (χ : M → ℝ) χ.contMDiff (gradG g ⟨ΔG g v, Δ_g_contMDiff g v⟩)

omit [SigmaCompactSpace M] in
private lemma h_support (g : Met) (hg : IsKahler g) (v χ : Sc) :
    tsupport (hermitianField g hg v χ) ⊆ tsupport (χ : M → ℝ) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  apply support_gradFun_subset g χ
  intro h
  apply hx
  change raised g (hermitianHessian g v) x (gradFun g χ x) = 0
  change gradFun g χ x = 0 at h
  rw [h, map_zero]

omit [SigmaCompactSpace M] in
private lemma l_support (g : Met) (v χ : Sc) :
    tsupport (lapField g v χ) ⊆ tsupport (χ : M → ℝ) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  apply subset_tsupport χ
  intro h
  apply hx
  change χ x • gradFun g (ΔG g v) x = 0
  rw [h, zero_smul]

private lemma section_ibp (g : Met) (X : Vec) (hx : HasCompactSupport X) (u : Sc) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let r := fun x => u x * divergenceG g X x
    let p := fun x => g.inner x (X x) (gradFun g u x)
    Integrable r μ ∧ Integrable p μ ∧ (∫ x, p x ∂μ) = -(∫ x, r x ∂μ) := by
  intro μ r p
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  refine ⟨?_, ?_, ?_⟩
  · exact Continuous.integrable_of_hasCompactSupport
      (u.contMDiff.continuous.mul (divergence_g_contMDiff g X).continuous)
      (hasCompactSupport_divergence_g g hx).mul_left
  · have hc : Continuous p := (contMDiff_g_inner_of_smooth_sections g X (gradG g u)).continuous
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hx : IsCompact (tsupport X))
    intro x h
    apply subset_tsupport X
    intro hz
    apply h
    unfold p
    rw [hz]
    exact (g.symm x 0 (gradFun g u x)).trans ((g.inner x (gradFun g u x)).map_zero)
  · refine Eq.trans ?_ (integral_tangentSectionAction_eq_neg_integral_smul_divergence
      g u.contMDiff X hx)
    exact integral_congr_ae (ae_of_all _ fun x =>
      (tangentSectionAction_eq_inner_grad_g g u X x).symm)

omit [SigmaCompactSpace M] in
private lemma mixed_terms (g : Met) (hg : IsKahler g) (v χ u : Sc) (x : M) :
    let A := hermitianField g hg v χ
    let B := lapField g v χ
    let Y := hermitianField g hg v u
    let p := fun W : Vec => g.inner x (W x) (gradFun g u x)
    let T := tensorPair g (hermitianHessian g v) (hermitianHessian g u)
    g.inner x (Y x) (gradFun g χ x) = p A ∧
    χ x * T x = χ x * divergenceG g Y x - p B / 2 := by
  intro A B Y p T
  have h : divergenceG g Y x =
      mvfderiv 𝓘(ℝ, E) (fun y => ΔG g v y) x (gradFun g u x) / 2 + T x := by
    rw [← divergence_levi_eq]
    exact mixed_divergence g hg v u x
  have hb : p B = χ x * mvfderiv 𝓘(ℝ, E) (fun y => ΔG g v y) x (gradFun g u x) := by
    change g.inner x (χ x • gradFun g (ΔG g v) x) (gradFun g u x) = _
    rw [map_smul, smul_apply, smul_eq_mul, inner_gradFun]
    rfl
  refine ⟨?_, by rw [h, hb]; ring⟩
  change g.inner x (raised g (hermitianHessian g v) x (gradFun g u x)) (gradFun g χ x) =
    g.inner x (raised g (hermitianHessian g v) x (gradFun g χ x)) (gradFun g u x)
  rw [inner_raised, inner_raised, hermitianHessian_symm g v]

private def doubleTest (g : Met) (hg : IsKahler g) (v χ : Sc) : Sc :=
  ⟨fun x => divergenceG g (hermitianField g hg v χ) x + divergenceG g (lapField g v χ) x / 2,
    (divergence_g_contMDiff g _).add ((divergence_g_contMDiff g _).div_const 2)⟩

omit [SigmaCompactSpace M] in
private lemma test_support (g : Met) (hg : IsKahler g) (v χ : Sc) :
    tsupport (doubleTest g hg v χ : M → ℝ) ⊆ tsupport (χ : M → ℝ) := by
  have ha := (tsupport_divergence_g_subset g _).trans (h_support g hg v χ)
  have hb := (tsupport_divergence_g_subset g _).trans (l_support g v χ)
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  change divergenceG g (hermitianField g hg v χ) x + divergenceG g (lapField g v χ) x / 2 = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h => hn (ha h)),
    image_eq_zero_of_notMem_tsupport (fun h => hn (hb h)), zero_div, add_zero]

private lemma smooth_test (g : Met) (hg : IsKahler g) (v χ u : Sc)
    (hc : HasCompactSupport χ) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let T := tensorPair g (hermitianHessian g v) (hermitianHessian g u)
    let Q := doubleTest g hg v χ
    Integrable (fun x => χ x * T x) μ ∧ Integrable (fun x => u x * Q x) μ ∧
      (∫ x, χ x * T x ∂μ) = ∫ x, u x * Q x ∂μ := by
  intro μ T Q
  let A := hermitianField g hg v χ
  let B := lapField g v χ
  let Y := hermitianField g hg v u
  have ha : HasCompactSupport A :=
    hc.of_isClosed_subset (isClosed_tsupport _) (h_support g hg v χ)
  have hb : HasCompactSupport B :=
    hc.of_isClosed_subset (isClosed_tsupport _) (l_support g v χ)
  obtain ⟨ia, _, ea⟩ := section_ibp g A ha u
  obtain ⟨ib, ip, eb⟩ := section_ibp g B hb u
  obtain ⟨_, ij, ey⟩ := compact_scalar_green g Y χ hc
  have ep : (∫ x, g.inner x (Y x) (gradFun g χ x) ∂μ) =
      (∫ x, g.inner x (A x) (gradFun g u x) ∂μ) :=
    integral_congr_ae (ae_of_all _ fun x => (mixed_terms g hg v χ u x).1)
  have et : (fun x => χ x * T x) = fun x => χ x * divergenceG g Y x -
      g.inner x (B x) (gradFun g u x) / 2 :=
    funext fun x => (mixed_terms g hg v χ u x).2
  have eq : (fun x => u x * Q x) = fun x => u x * divergenceG g A x +
      (u x * divergenceG g B x) / 2 := by
    funext x
    change u x * (divergenceG g A x + divergenceG g B x / 2) = _
    ring
  rw [et, eq]
  refine ⟨ij.sub (ip.div_const _), ia.add (ib.div_const _), ?_⟩
  rw [integral_sub ij (ip.div_const 2), integral_add ia (ib.div_const 2),
    integral_div, integral_div, eb]
  rw [ep, ea] at ey
  rw [neg_inj] at ey
  rw [ey]
  ring

omit [SigmaCompactSpace M] in
private lemma smooth_extension {K O : Set M} (hk : IsCompact K) (ho : IsOpen O)
    (hs : K ⊆ O) (u : M → ℝ) (hu : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u x) :
    ∃ w : Sc, ∀ x ∈ K, (w : M → ℝ) =ᶠ[𝓝 x] u := by
  obtain ⟨β, hb, _, hβ, _, he⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
      (I := 𝓘(ℝ, E)) hk ho hs
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => β x * u x) := by
    intro x
    by_cases hx : x ∈ O
    · exact (hb x).mul (hu x hx)
    have hz : x ∉ tsupport β := fun h => hx (hβ h)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hz] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  refine ⟨⟨_, hw⟩, fun x hx => ?_⟩
  filter_upwards [(eventually_nhdsSet_iff_forall.mp he) x hx] with y hy
  change β y * u y = u y
  rw [show β y = 1 from hy, one_mul]

/-- The test depends only on the fixed tensor and cutoff. The other
function only has to be smooth near the support. -/
theorem native_hermitian_test (g : Met) : nativeHermitianTestContract g := by
  intro hg v χ hc
  let Q := doubleTest g hg v χ
  have hq := test_support g hg v χ
  refine ⟨Q, hq, ?_⟩
  intro O ho hs u hu
  obtain ⟨w, hw⟩ := smooth_extension hc ho hs u hu
  have h₁ : (fun x => χ x * tensorPair g (hermitianHessian g v) (hermitianHessian g u) x) =
      fun x => χ x * tensorPair g (hermitianHessian g v) (hermitianHessian g w) x := by
    funext x
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · simp only [tensorPair, hermitianHessian_apply, hessFun_congr g (hw x hx)]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have h₂ : (fun x => u x * Q x) = fun x => w x * Q x := by
    funext x
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · rw [(hw x hx).self_of_nhds]
    · have hz : Q x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hq h)
      rw [hz, mul_zero, mul_zero]
  dsimp only
  rw [h₁, h₂]
  exact smooth_test g hg v χ w hc

omit [SigmaCompactSpace M] [T2Space M] in
private lemma point_lower (g : Met) (v u : M → ℝ) (x : M) :
    2 * tensorPair g (hermitianHessian g v) (hermitianHessian g u) x -
      tensorSq g (hermitianHessian g v) x ≤ tensorSq g (hermitianHessian g u) x := by
  unfold tensorSq tensorPair
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact (show ∀ a b : ℝ, 2 * (a * b) - a * a ≤ b * b from
    fun a b => by nlinarith only [sq_nonneg (a - b)]) _ _

/-- The affine functional involves the trial only through its values.
The square on the right is integrated on the original carrier. -/
theorem native_hermitian_minorant (g : Met) : nativeHermitianMinorantContract g := by
  intro hg v χ hc hb μ H
  obtain ⟨Q, hQ⟩ := native_hermitian_test g hg v χ hc
  obtain ⟨iv, _, ev⟩ := hQ.2 univ isOpen_univ (subset_univ _) v
    (fun x _ => v.contMDiff x)
  refine ⟨Q, hQ, iv, ev.symm, ?_⟩
  intro O Ω ho hΩ hs hi u hu hj
  obtain ⟨iu, _, eu⟩ := hQ.2 O ho hs u hu
  let P := tensorPair g (hermitianHessian g v) (hermitianHessian g u)
  let D := fun x => 2 * (χ x * P x) - χ x * H v x
  change Integrable (fun x => χ x * P x) μ at iu
  change Integrable (fun x => χ x * H v x) μ at iv
  change (∫ x, χ x * P x ∂μ) = ∫ x, u x * Q x ∂μ at eu
  have iD : Integrable D μ := (iu.const_mul 2).sub iv
  have h : ∀ x, D x ≤ Ω.indicator (H u) x := by
    intro x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      calc
        D x = χ x * (2 * P x - H v x) := by unfold D; ring
        _ ≤ χ x * H u x := mul_le_mul_of_nonneg_left (point_lower g v u x) (hb x).1
        _ ≤ H u x := mul_le_of_le_one_left (tensorSq_nonneg g _ x) (hb x).2
    · have hz : χ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (hi (hs h))
      simp only [D, hz, zero_mul, mul_zero, sub_zero, indicator_of_notMem hx, le_refl]
  have hl := integral_mono iD ((integrable_indicator_iff hΩ).mpr hj) h
  rw [integral_indicator hΩ] at hl
  unfold D at hl
  rw [integral_sub (iu.const_mul 2) iv, integral_const_mul, eu] at hl
  exact hl

end DifferentialGeometry.PDE.RicciFlow
end
