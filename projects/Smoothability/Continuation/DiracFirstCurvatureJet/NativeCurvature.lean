import Continuation.DiracFirstCurvatureJet.GradedRecurrence
import Continuation.DiracFirstCurvatureJet.ScalarWeightJet
import Continuation.DiracQuadraticJet.NativeCurvature

/-! The first recurrence jet measured by the same original spin curvature. -/
noncomputable section
open Bundle Filter TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)

private local instance (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

private local instance (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
private local instance : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle

private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

/-- A first Euler recurrence with the actual spin-curvature source has zero graded
value and first derivative, and one sixth of the original curvature-square second jet. -/
theorem spinor_first_euler_recurrence_curvature_jet :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ p : M, ∀ D : TangentSpace I p → TangentSpace I p →L[ℝ] S →L[ℂ] S,
      ContDiffAt ℝ 2 D 0 → D 0 = 0 →
      (∀ X Y : TangentSpace I p, ∀ u : S,
        fderiv ℝ D 0 X Y u = (1 / 2 : ℝ) •
          (s.spinorConnectionChart p).continuousLinearMapAt ℝ p
            (s.spinConnection.curvatureTensor p X Y
              ((s.spinorConnectionChart p).symmL ℝ p u))) →
    ∀ {ι : Type*} [Fintype ι], ∀ Z : ι → TangentSpace I p → TangentSpace I p,
      (∀ i, ContDiffAt ℝ 2 (Z i) 0) →
    ∀ C T : TangentSpace I p → S →L[ℂ] S, ContDiffAt ℝ 3 C 0 →
      ((fun x => fderiv ℝ C x x + C x) =ᶠ[𝓝 0] T) →
      (∀ᶠ x in 𝓝 0,
        Matrix.trace (chirality * LinearMap.toMatrix' (T x).toLinearMap) =
          ∑ i : ι, Matrix.trace (chirality * LinearMap.toMatrix'
            ((D x (Z i x)).comp (D x (Z i x))).toLinearMap)) →
    let φ := fun x => Matrix.trace (chirality * LinearMap.toMatrix' (C x).toLinearMap)
    φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧ ∀ X : TangentSpace I p,
      fderiv ℝ (fderiv ℝ φ) 0 X X = (1 / 6 : ℝ) •
        ∑ i : ι, LinearMap.trace ℂ (s.spinorCore.Fiber p)
          ((Matrix.toLin' chirality).comp
            ((s.complexSpinConnectionCurvature p X (Z i 0)).comp
              (s.complexSpinConnectionCurvature p X (Z i 0))).toLinearMap) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p D hD hzero hjet ι _ Z hZ C T hC hrec hsource
  obtain ⟨h0, h1, h2⟩ :=
    chirality_trace_first_euler_recurrence_jet hD hZ hC hzero hrec hsource
  refine ⟨h0, h1, ?_⟩
  intro X
  have hcross (i : ι) :
      Matrix.trace (chirality * LinearMap.toMatrix'
          ((fderiv ℝ D 0 X (Z i 0)).comp (fderiv ℝ D 0 X (Z i 0))).toLinearMap) +
        Matrix.trace (chirality * LinearMap.toMatrix'
          ((fderiv ℝ D 0 X (Z i 0)).comp (fderiv ℝ D 0 X (Z i 0))).toLinearMap) =
      (1 / 2 : ℝ) • LinearMap.trace ℂ (s.spinorCore.Fiber p)
        ((Matrix.toLin' chirality).comp
          ((s.complexSpinConnectionCurvature p X (Z i 0)).comp
            (s.complexSpinConnectionCurvature p X (Z i 0))).toLinearMap) := by
    have hq := chirality_trace_weighted_oneForm_quadratic_jet hD (hZ i)
      (contDiffAt_const (c := (1 : ℝ))) hzero
    have hn := s.spinor_quadratic_trace_of_half_curvature_jet p D hD hzero hjet
      (Z i) (fun _ => 1) (hZ i) contDiffAt_const
    have hh := (hq.2.2 X X).symm.trans (hn.2.2 X)
    simpa only [one_smul] using hh
  rw [h2 X X]
  simp_rw [hcross]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  norm_num


/-- Restoring a scalar weight equal to one at the center preserves the first
coefficient's graded curvature jet; the lower graded jets are proved to vanish. -/
theorem spinor_weighted_first_euler_recurrence_curvature_jet :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ p : M, ∀ D : TangentSpace I p → TangentSpace I p →L[ℝ] S →L[ℂ] S,
      ContDiffAt ℝ 2 D 0 → D 0 = 0 →
      (∀ X Y : TangentSpace I p, ∀ u : S,
        fderiv ℝ D 0 X Y u = (1 / 2 : ℝ) •
          (s.spinorConnectionChart p).continuousLinearMapAt ℝ p
            (s.spinConnection.curvatureTensor p X Y
              ((s.spinorConnectionChart p).symmL ℝ p u))) →
    ∀ {ι : Type*} [Fintype ι], ∀ Z : ι → TangentSpace I p → TangentSpace I p,
      (∀ i, ContDiffAt ℝ 2 (Z i) 0) →
    ∀ q : TangentSpace I p → ℝ, ContDiffAt ℝ 3 q 0 → q 0 = 1 →
    ∀ C T : TangentSpace I p → S →L[ℂ] S, ContDiffAt ℝ 3 C 0 →
      ((fun x => fderiv ℝ (fun y => (q y)⁻¹ • C y) x x + (q x)⁻¹ • C x) =ᶠ[𝓝 0]
        fun x => (q x)⁻¹ • T x) →
      (∀ᶠ x in 𝓝 0,
        Matrix.trace (chirality * LinearMap.toMatrix' (T x).toLinearMap) =
          q x • ∑ i : ι, Matrix.trace (chirality * LinearMap.toMatrix'
            ((D x (Z i x)).comp (D x (Z i x))).toLinearMap)) →
    let φ := fun x => Matrix.trace (chirality * LinearMap.toMatrix' (C x).toLinearMap)
    φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧ ∀ X : TangentSpace I p,
      fderiv ℝ (fun x => fderiv ℝ φ x X) 0 X = (1 / 6 : ℝ) •
        ∑ i : ι, LinearMap.trace ℂ (s.spinorCore.Fiber p)
          ((Matrix.toLin' chirality).comp
            ((s.complexSpinConnectionCurvature p X (Z i 0)).comp
              (s.complexSpinConnectionCurvature p X (Z i 0))).toLinearMap) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p D hD hzero hjet ι _ Z hZ q hq hq0 C T hC hrec hsource
  let Γ : S →L[ℂ] S := (Matrix.toLin' chirality).toContinuousLinearMap
  let ℓ : (S →L[ℂ] S) →L[ℝ] ℂ :=
    ((TauCeti.traceCLM ℂ S).comp (ContinuousLinearMap.compL ℂ S S S Γ)).restrictScalars ℝ
  have hℓ (L : S →L[ℂ] S) :
      ℓ L = Matrix.trace (chirality * LinearMap.toMatrix' L.toLinearMap) := by
    change LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp L.toLinearMap) = _
    rw [← Matrix.toLin'_toMatrix' L.toLinearMap, ← Matrix.toLin'_mul,
      Matrix.trace_toLin'_eq, LinearMap.toMatrix'_toLin']
  have hqne : q 0 ≠ 0 := by rw [hq0]; norm_num
  let N := fun x => (q x)⁻¹ • C x
  let G := fun x => (q x)⁻¹ • T x
  have hN : ContDiffAt ℝ 3 N 0 := (hq.inv hqne).smul hC
  have hs : ∀ᶠ x in 𝓝 0,
      Matrix.trace (chirality * LinearMap.toMatrix' (G x).toLinearMap) =
        ∑ i : ι, Matrix.trace (chirality * LinearMap.toMatrix'
          ((D x (Z i x)).comp (D x (Z i x))).toLinearMap) := by
    filter_upwards [hsource, hq.continuousAt.eventually_ne hqne] with x hx hqx
    rw [← hℓ, show G x = (q x)⁻¹ • T x from rfl, map_smul, hℓ, hx,
      smul_smul, inv_mul_cancel₀ hqx, one_smul]
  obtain ⟨h0, h1, h2⟩ :=
    s.spinor_first_euler_recurrence_curvature_jet p D hD hzero hjet Z hZ N G hN hrec hs
  let ψ := fun x => ℓ (N x)
  have hψ : ContDiffAt ℝ 3 ψ 0 := ℓ.contDiff.contDiffAt.comp 0 hN
  have hψ0 : ψ 0 = 0 := by simpa only [ψ, hℓ] using h0
  have hdψ0 : fderiv ℝ ψ 0 = 0 := by simpa only [ψ, hℓ] using h1
  obtain ⟨hw0, hw1, hw2⟩ :=
    (hq.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)).smul_second_jet_of_zero_first_jet
      (hψ.of_le (by norm_num)) hψ0 hdψ0
  have hg : (fun x => q x • ψ x) =ᶠ[𝓝 0] fun x => ℓ (C x) := by
    filter_upwards [hq.continuousAt.eventually_ne hqne] with x hx
    simp only [ψ, N, map_smul, smul_smul, mul_inv_cancel₀ hx, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · exact (hℓ (C 0)).symm.trans (hg.self_of_nhds.symm.trans hw0)
  · simpa only [hℓ] using hg.fderiv_eq.symm.trans hw1
  · intro X
    have hdg : (fun x => fderiv ℝ (fun y => ℓ (C y)) x X) =ᶠ[𝓝 0]
        fun x => fderiv ℝ (fun y => q y • ψ y) x X := by
      filter_upwards [hg.eventually_nhds] with x hx
      exact congrArg (fun L : TangentSpace I p →L[ℝ] ℂ => L X)
        (Filter.EventuallyEq.fderiv_eq hx).symm
    have hψd : DifferentiableAt ℝ (fderiv ℝ ψ) 0 :=
      (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hdd : fderiv ℝ (fun x => fderiv ℝ ψ x X) 0 X =
        fderiv ℝ (fderiv ℝ ψ) 0 X X := by
      have hh := congrArg (fun L : TangentSpace I p →L[ℝ] ℂ => L X)
        (hψd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) X 0)).fderiv
      simpa only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
        ContinuousLinearMap.flip_apply] using hh
    have hh := (congrArg (fun L : TangentSpace I p →L[ℝ] ℂ => L X) hdg.fderiv_eq).trans
      (hw2 X X)
    rw [hq0, one_smul, hdd] at hh
    exact (by simpa only [ψ, hℓ] using hh.trans (by simpa only [ψ, hℓ] using h2 X))

end Smoothability.TangentSpinLift
