/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.ScalarL2
import RicciFlow.Geometry.Hodge.FrameH1
/-!
# Exact scalar Sobolev realization of the frame H1 completion

An actual smooth global orthonormal frame gives Parseval for the metric gradient.
Consequently the degree-zero frame graph norm agrees exactly with the pinned
scalar H1 norm, and the dense smooth cores induce a linear isometric equivalence.
The equivalence preserves the actual measured scalar L2 value. No connection,
parallelness, torsion bound or positive dimension is required.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Analysis.Laplacian Integral.Measure Integral.DivergenceTheorem
  Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] in
private theorem metric_parseval (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    g.inner x v v = ∑ i, g.inner x v (b i) * g.inner x (b i) v := by
  have hc (i : ι) : g.inner x v (b i) = b.repr v i := by
    calc
      g.inner x v (b i) = g.inner x (∑ j, b.repr v j • b j) (b i) := by
        rw [b.sum_repr]
      _ = b.repr v i := by
        simp only [map_sum, _root_.sum_apply, map_smul,
          _root_.smul_apply, smul_eq_mul, hb]
        simp
  calc
    g.inner x v v = g.inner x (∑ i, b.repr v i • b i) v := by rw [b.sum_repr]
    _ = ∑ i, b.repr v i * g.inner x (b i) v := by
      simp only [map_sum, _root_.sum_apply, map_smul,
        _root_.smul_apply, smul_eq_mul]
    _ = _ := by simp only [hc]

/-- Actual metric gradient energy is the sum of squared orthonormal frame derivatives. -/
theorem inner_gradFun_self_eq_frame (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    g.inner x (gradFun g f x) (gradFun g f x) =
      ∑ i, (directionalDerivative (X i) f x)^2 := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  rw [metric_parseval g x b hbo]
  simp only [hb, inner_gradFun, inner_gradFun_right, directionalDerivative_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (_root_.pow_two (show ℝ from mfderiv I 𝓘(ℝ) f x (X i x))).symm

variable [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The two actual smooth scalar first-order norms agree exactly. -/
theorem smoothScalar_frameH1_norm (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : DifferentialForm I M 0) :
    ‖smoothToH1Compl g (zeroFormSmoothScalarEquiv g α)‖ = ‖toFrameH1 g X 0 α‖ := by
  rw [smoothToH1Compl_apply, UniformSpace.Completion.norm_coe]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [SmoothScalar.norm_sq_eq_inner_self, toFrameH1_norm_sq]
  change (∫ x, α x 0 * α x 0 ∂riemannianVolumeMeasure I M g) +
    (∫ x, g.inner x (gradFun g (zeroFormLinearEquiv α) x)
      (gradFun g (zeroFormLinearEquiv α) x) ∂riemannianVolumeMeasure I M g) = _
  have hc (v : Fin 0 → ι) : formCoefficient X α v = zeroFormLinearEquiv α := by
    ext x
    change α x (fun i => X (v i) x) = α x 0
    congr 1
    exact Subsingleton.elim _ _
  have hl : l2Pairing g 0 α α = ∫ x, α x 0 * α x 0 ∂riemannianVolumeMeasure I M g := by
    rw [l2Pairing_apply]
    simp only [normalizedMetric_inner_zero]
  rw [hl]
  congr 1
  unfold formDerivativeEnergy
  simp only [hc, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    Finset.univ_unique, Finset.sum_singleton, integralSmooth_apply]
  simp_rw [inner_gradFun_self_eq_frame g X hframe horth]
  apply integral_finsetSum
  intro i _
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    ((directionalDerivative (X i) (zeroFormLinearEquiv α)).contMDiff.continuous.pow 2)
    (HasCompactSupport.of_compactSpace _)

/-- Actual degree-zero frame completion identified with the pinned scalar H1 completion. -/
def scalarFrameH1Equiv (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) :
    FrameH1 g X 0 ≃ₗᵢ[ℝ] H1Compl g :=
  (zeroFormSmoothScalarEquiv g).extendOfIsometry (toFrameH1 g X 0)
    (smoothToH1Compl g).toLinearMap (toFrameH1_denseRange g X 0)
    (by
      change DenseRange (smoothToH1Compl g)
      unfold smoothToH1Compl
      rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
        ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
        UniformSpace.Completion.coe_toComplL]
      exact UniformSpace.Completion.denseRange_coe)
    (smoothScalar_frameH1_norm g X hframe horth)

/-- The completion equivalence agrees with the actual common smooth core. -/
theorem scalarFrameH1Equiv_smooth (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : DifferentialForm I M 0) :
    scalarFrameH1Equiv g X hframe horth (toFrameH1 g X 0 α) =
      smoothToH1Compl g (zeroFormSmoothScalarEquiv g α) := by
  unfold scalarFrameH1Equiv
  apply LinearEquiv.extendOfIsometry_eq

/-- The Sobolev equivalence preserves actual measured scalar L2 values. -/
theorem scalarFrameH1Equiv_value (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (u : FrameH1 g X 0) :
    H1ComplToLp g (scalarFrameH1Equiv g X hframe horth u) =
      zeroFormL2ToLp g (FrameH1.value g X 0 u) := by
  refine (toFrameH1_denseRange g X 0).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  rw [scalarFrameH1Equiv_smooth, H1ComplToLp_smoothToH1Compl]
  change smoothToLp g (zeroFormSmoothScalarEquiv g α) = zeroFormL2ToLp g (toFormL2 g 0 α)
  rw [zeroFormL2ToLp_smooth]
  rfl
end DifferentialGeometry.Geometry.Hodge.Frame
