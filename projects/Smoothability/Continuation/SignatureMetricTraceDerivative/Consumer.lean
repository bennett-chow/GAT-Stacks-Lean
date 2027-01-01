import Continuation.SignatureMetricTraceDerivative.All

/-! Consumers retain the actual metric, original tensor producers and nonzero first jets. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem trace_scaled_metric (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ) :
    metricTracePair0SAt g (c • metricTensorField g x) = (Module.finrank ℝ E : ℝ) * c := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  rw [metricTracePair0SAt_eq_sum_orthonormalBasis g x b.toBasis hb]
  change (∑ i, c * g.inner x (b i) (b i)) = _
  simp only [hb, ite_true, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rfl

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

example (g : SmoothRiemannianMetric I M) :
    Geometry.Connection.IsMetricCompatible (metricCov g) g :=
  Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible g

example (cov : CovariantDerivative 𝓘(ℝ) ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)) :
    ∃ V : ContMDiffSection 𝓘(ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ) : ℝ → Type _),
      V 0 = 1 ∧ cov (fun y => V y) 0 1 = 1 := by
  obtain ⟨V, hV, hcov⟩ := TensorLieDeriv.exists_cov_eq_at cov 0 1
    (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (0 : ℝ)))
  refine ⟨V, hV, ?_⟩
  rw [hcov]
  rfl

example [T2Space M] (g : SmoothRiemannianMetric I M) (x : M)
    (α : DifferentialForm I M 2)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X u v : TangentSpace I x) :
    let A := AlternatingSection.toMultilinearSection α
    metricNabla0S g (roughLap0SField g A) x (Fin.cons X ![u, v]) =
      ∑ i, metricNabla0S g (metricNabla0S g (metricNabla0S g A)) x
        (Fin.cons X (Fin.cons (b i) (Fin.cons (b i) ![u, v]))) :=
  metricNabla0S_metricTraceFirstTwoField_orthonormal g
    (metricNabla0S g (metricNabla0S g (AlternatingSection.toMultilinearSection α))) x b hb X _

example [T2Space M] (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField ∞ 2 (I := I) (M := M))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) :
    metricNabla0S g (metricTraceFirstTwoField g A) x (Fin.cons X Fin.elim0) =
      ∑ i, metricNabla0S g A x (Fin.cons X (Fin.cons (b i) (Fin.cons (b i) Fin.elim0))) :=
  metricNabla0S_metricTraceFirstTwoField_orthonormal g A x b hb X Fin.elim0

example (g : SmoothRiemannianMetric 𝓘(ℝ) ℝ)
    (b : Module.Basis (Fin 1) ℝ (TangentSpace 𝓘(ℝ) (1 : ℝ)))
    (hb : ∀ i j, g.inner 1 (b i) (b j) = if i = j then 1 else 0) :
    let A := tensor0SFieldSmulByFun ∞ (fun t : ℝ => t * t)
      (contMDiff_id.mul contMDiff_id) (metricTensorField g)
    ∑ i, metricNabla0S g A 1 (Fin.cons 1 (vec2 (b i) (b i))) = 2 := by
  let A := tensor0SFieldSmulByFun ∞ (fun t : ℝ => t * t)
    (contMDiff_id.mul contMDiff_id) (metricTensorField g)
  have hinv : MetricInverseInBasis g 1 b (fun i j => if i = j then 1 else 0) := by
    intro i j
    fin_cases i
    fin_cases j
    constructor <;> simp [hb]
  have h := mvfderiv_metricTracePair0SAt (metricCov g) g
    (Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible g) A 1 b _ hinv 1
  have hf : (fun y => metricTracePair0SAt g (A y)) = fun y : ℝ => y * y := by
    funext y
    change metricTracePair0SAt g ((y * y) • metricTensorField g y) = _
    rw [trace_scaled_metric]
    simp
  rw [hf, mvfderiv_eq_fderiv] at h
  have hd := (hasDerivAt_id (1 : ℝ)).mul (hasDerivAt_id (1 : ℝ))
  have hdval : fderiv ℝ (fun y : ℝ => y * y) 1 1 = 2 := by
    change fderiv ℝ ((id : ℝ → ℝ) * id) (1 : ℝ) (1 : ℝ) = _
    rw [hd.hasFDerivAt.fderiv]
    norm_num
  change fderiv ℝ (fun y : ℝ => y * y) 1 1 = _ at h
  rw [hdval] at h
  change (∑ i, totalNabla0SFun 2 (metricCov g) A 1 (Fin.cons 1 (vec2 (b i) (b i)))) = 2
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using h.symm
