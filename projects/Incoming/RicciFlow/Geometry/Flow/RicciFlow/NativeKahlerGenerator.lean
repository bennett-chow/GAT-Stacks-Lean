/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGeneratorVariation
import DifferentialGeometry.Geometry.Operator.MetricTraceTimeDerivative

/-! # Physical variation of the Kähler Laplacian -/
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Freezing a scalar fixes its twisted complex Hessian. The variation is
estimated solely by the Hermitian Hessian at the freezing clock. -/
def nativeKahlerGeneratorContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ _F : NativeSlabEvolution (c := c) S hT,
    let g := fun t => S.family.metric (c - T + t)
    (∀ r ∈ Icc 0 T, IsKahler (g r)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
      let L := fun r => laplacian (LeviCivita (g r)) (g r) f
      let R := fun r x => 2 * tensorPair (g r) (ricciBilinear (g r)) (hessFun (g r) f) x
      ∀ t ∈ Icc 0 T, ∀ r ∈ Icc t T,
        Continuous (R r) ∧ ∀ x,
          HasDerivWithinAt (fun y => L y x) (R r x) (Icc t T) r ∧
          |R r x| ≤ C * Real.sqrt (tensorSq (g t) (hermitianHessian (g t) f) x)

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open private frame_orthonormal ortho_trace from RicciFlow.Geometry.Operator.KahlerDirichletHessian
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Met" => SmoothRiemannianMetric II M
local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [SigmaCompactSpace M] in
private lemma frozen_entry (g : Met) (hg : IsKahler g) (f : Sc)
    (x : M) (Y Z : TangentSpace II x) :
    twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC f))
      x (vec2 Y Z) = hermitianHessian g f x Y Z := by
  rw [show vec2 Y Z = ![Y, Z] from by ext i; fin_cases i <;> rfl]
  exact twistedTensor_dc g hg f x Y Z

omit [SigmaCompactSpace M] in
private lemma twisted_trace (g : Met) (hg : IsKahler g) (f : Sc) (x : M) :
    let A := twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC f))
    laplacian (LeviCivita g) g f x = metricTracePair0SAt g (A x) := by
  intro A
  let e := smoothOrthoFrameBasis g x
  have hinv := metricInverseInBasis_of_orthonormal g e (frame_orthonormal g x)
  refine (show _ = ΔG g f x from laplacian_levi_eq g f.contMDiff x).trans ?_
  rw [← trace_hermitianHessian g hg f x,
    ortho_trace g x e (frame_orthonormal g x), metricTracePair0SAt_eq_sum_basis g e _ hinv]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hj
    simp [identityInvMetric, diagonalInvMetric, Ne.symm hj])]
  simp only [identityInvMetric, diagonalInvMetric, ite_true, one_mul, A, frozen_entry g hg]
  rw [g.symm, inner_raised]

omit [SigmaCompactSpace M] in
private lemma twisted_pair (g : Met) (hg : IsKahler g) (f : Sc) (x : M)
    (B : Tensor0SSpace (I := II) 2 x) (b : BilinearField (E := E) (M := M))
    (he : ∀ v w, B (vec2 v w) = b x v w) :
    let A := twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC f))
    inner0S g x 2 B (A x) = tensorPair g b (hermitianHessian g f) x := by
  intro A
  let e := smoothOrthoFrameBasis g x
  have hinv := metricInverseInBasis_of_orthonormal g e (frame_orthonormal g x)
  change inner02 g x B (A x) = _
  rw [inner02_eq_coord_direct g x e _ hinv]
  unfold tensorPair
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro k _ hk
    simp [identityInvMetric, diagonalInvMetric, Ne.symm hk])]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro l _ hl
    simp [identityInvMetric, diagonalInvMetric, Ne.symm hl])]
  simp only [identityInvMetric, diagonalInvMetric, ite_true, one_mul, A, frozen_entry g hg, he]
  rfl

omit [SigmaCompactSpace M] in
private lemma ricci_size (g : Met) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (x : M) (v : TangentSpace II x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (x : M) : Real.sqrt (tensorSq g (ricciBilinear g) x) ≤ Module.finrank ℝ E * K := by
  let e := smoothOrthoFrameBasis g x
  let n := Module.finrank ℝ E
  refine (Real.sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩)
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, K ^ 2 := by
      unfold tensorSq tensorPair
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hi : g.inner x (e i) (e i) = 1 := (frame_orthonormal g x i i).trans (by simp)
      have hj : g.inner x (e j) (e j) = 1 := (frame_orthonormal g x j j).trans (by simp)
      have hb := ricciTensor_mixed_bound g h x (e i) (e j)
      rw [hi, hj, Real.sqrt_one, mul_one, mul_one] at hb
      change ricciTensor g x (e i) (e j) * ricciTensor g x (e i) (e j) ≤ _
      rw [← sq]
      exact sq_le_sq.mpr (hb.trans (le_abs_self _))
    _ = _ := by simp [n]; ring

omit [SigmaCompactSpace M] in
private lemma hessian_change (g h : Met) (hg : IsKahler g) (hh : IsKahler h) {C : ℝ}
    (he : MetricUniformEquivalentOn (univ : Set M) g h C) (f : Sc) (x : M) :
    Real.sqrt (tensorSq h (hermitianHessian h f) x) ≤
      C * Real.sqrt (tensorSq g (hermitianHessian g f) x) := by
  let A := twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC f))
  have hb := sqrt_normSq0S_le_of_metric_equiv g h x 2 he.1 (he.2 x (mem_univ _)) (A x)
  rw [Real.sqrt_sq (zero_le_one.trans he.1)] at hb
  have he (u : Met) (hu : IsKahler u) : tensorSq u (hermitianHessian u f) x =
      normSq0S u x 2 (A x) :=
    (twisted_pair u hu f x (A x) (hermitianHessian u f) (frozen_entry u hu f x)).symm
  rw [he g hg, he h hh]
  exact hb

omit [SigmaCompactSpace M] in
private lemma frozen_laplacian_deriv {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    (b : ℝ) {K : Set ℝ} (hK : ∀ y ∈ K, b + y ∈ D.regular)
    (hk : ∀ y ∈ K, IsKahler (S.family.metric (b + y))) (f : Sc)
    (r : ℝ) (hr : r ∈ K) (x : M) :
    let g := fun y => S.family.metric (b + y)
    HasDerivWithinAt (fun y => laplacian (LeviCivita (g y)) (g y) f x)
      (2 * tensorPair (g r) (ricciBilinear (g r)) (hessFun (g r) f) x) K r := by
  intro g
  let A := twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC f))
  let B := metricRicciAt (g r) x
  have hd (v w : TangentSpace II x) :
      HasDerivAt (fun y => (g y).inner x v w) (((-2 : ℝ) • B) (vec2 v w)) r := by
    have hh : HasDerivAt (fun y => (S.family.metric y).inner x v w)
        ((-2 : ℝ) * B (vec2 v w)) (b + r) :=
      metricDerivAt S hS ⟨b + r, hK r hr⟩ x v w
    have he := hh.comp r ((hasDerivAt_id' r).const_add b)
    rw [mul_one] at he
    exact he
  have ht := hasDerivAt_metricTracePair0SAt_const g ((-2 : ℝ) • B) (A x) hd
  have he := twisted_pair (g r) (hk r hr) f x B (ricciBilinear (g r))
    (metricRicciAt_apply_eq_ricciTensor (g r) x)
  rw [inner0S_smul_left, he, ← ricci_pair_hermitianHessian (g r) (hk r hr), neg_mul,
    neg_neg] at ht
  exact ht.hasDerivWithinAt.congr (fun y hy => twisted_trace (g y) (hk y hy) f x)
    (twisted_trace (g r) (hk r hr) f x)

/-- The physical metric rate gives plus twice the Ricci contraction.
The comparison constant is for this domain and slab only. -/
theorem native_kahler_generator {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeKahlerGeneratorContract S := by
  intro hS c T hT hKD F g hk
  let K : ℝ := Module.finrank ℝ E * F.curvatureConstant
  let C := F.metricConstant
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans F.curvatureConstant_ge_one)
  have hC : 0 ≤ C := zero_le_one.trans F.metricConstant_ge_one
  have htime (y : ℝ) (hy : y ∈ Icc 0 T) : c - T + y ∈ Icc (c - T) c :=
    ⟨le_add_of_nonneg_right hy.1, by linarith [hy.2]⟩
  have hq : IsKahler (S.family.metric c) := by
    simpa only [g, sub_add_cancel] using hk T ⟨hT.le, le_rfl⟩
  refine ⟨2 * K * C * C, by positivity, ?_⟩
  intro f hf L R t ht r hr
  let v : Sc := ⟨f, hf⟩
  have hr' : r ∈ Icc 0 T := ⟨ht.1.trans hr.1, hr.2⟩
  refine ⟨continuous_const.mul (ricci_pair_smooth (g r) (hk r hr') v).continuous, ?_⟩
  intro x
  refine ⟨frozen_laplacian_deriv S hS (c - T)
    (fun y hy => hKD (htime y ⟨ht.1.trans hy.1, hy.2⟩))
    (fun y hy => hk y ⟨ht.1.trans hy.1, hy.2⟩) v r hr x, ?_⟩
  let H := fun u : Met => Real.sqrt (tensorSq u (hermitianHessian u f) x)
  have h₁ : H (g r) ≤ C * H (S.family.metric c) :=
    hessian_change _ _ hq (hk r hr') (F.metricBound _ (htime r hr')) v x
  have h₂ : H (S.family.metric c) ≤ C * H (g t) :=
    hessian_change _ _ (hk t ht) hq
      (metricUniformEquivalentOn_symm (F.metricBound _ (htime t ht))) v x
  have h₃ : Real.sqrt (tensorSq (g r) (ricciBilinear (g r)) x) ≤ K :=
    ricci_size (g r) (zero_le_one.trans F.curvatureConstant_ge_one)
      (F.ricciBound _ (htime r hr')) x
  unfold R
  rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
    ricci_pair_hermitianHessian (g r) (hk r hr')]
  refine (mul_le_mul_of_nonneg_left (abs_tensorPair_le _ _ _ _) zero_le_two).trans ?_
  rw [mul_assoc (2 * K * C), mul_assoc (2 * K), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₃
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ hC)) (Real.sqrt_nonneg _) hK) zero_le_two

end DifferentialGeometry.PDE.RicciFlow
end
