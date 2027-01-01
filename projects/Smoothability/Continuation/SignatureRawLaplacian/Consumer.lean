import Continuation.SignatureRawLaplacian.All

/-! Consumers check the original heat generator, smooth powers and nonzero second derivatives. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature IndexTheory
open scoped Manifold ContDiff BigOperators
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

example (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 0)
    (cov : CovariantDerivative I ℝ (Bundle.Trivial M ℝ)) (f : M → ℝ) (x : M) :
    rawBundleConnLap g cov f x = 0 := by
  unfold rawBundleConnLap
  let : IsEmpty (Fin (Module.finrank ℝ E)) := by simp [hdim]
  simp only [Finset.univ_eq_empty, Finset.sum_empty]

variable [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o α = 0 ↔
      ∀ x, rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x =
        metricTwoFormCurvaturePotential g x (α x) := by
  constructor
  · intro h x
    have hx := congrArg (fun β : DifferentialForm I M 2 => β x) h
    change metricHodgeLaplacianTwoForm g o α x = 0 at hx
    rw [metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub] at hx
    exact sub_eq_zero.mp (neg_eq_zero.mp hx)
  · intro h
    apply ContMDiffSection.ext
    intro x
    change metricHodgeLaplacianTwoForm g o α x = 0
    rw [metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub, h x,
      sub_self, neg_zero]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (lam : ℝ)
    (h : metricHodgeLaplacianTwoForm g o α = lam • α) (x : M) :
    rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => α y) x -
      metricTwoFormCurvaturePotential g x (α x) = (-lam) • α x := by
  rw [rawBundleConnLap_sub_potential_eq_neg_metricHodgeLaplacianTwoForm, h]
  change -(lam • α x) = (-lam) • α x
  exact (neg_smul lam (α x)).symm

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (c : ℝ) (j : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x
        (((fun σ y => c • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[j]) (fun y => α y) x)) := by
  rw [← metricHodgeLaplacianTwoForm_add_smul_pow_coe g o c j α]
  exact (((metricHodgeLaplacianTwoForm g o +
    c • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ j)
      α).contMDiff

end General

private theorem trivial_square_apply (x X : ℝ) :
    CovariantDerivative.trivial 𝓘(ℝ) ℝ ℝ (fun t : ℝ => t * t) x X = 2 * x * X := by
  rw [CovariantDerivative.trivial_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ => t * t) x X = _
  have hd := (hasDerivAt_id x).mul (hasDerivAt_id x)
  change fderiv ℝ (id * id) x X = _
  rw [hd.hasFDerivAt.fderiv]
  change X * (1 * x + x * 1) = _
  ring

example (base : CovariantDerivative 𝓘(ℝ) ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)) :
    (CovariantDerivative.trivial 𝓘(ℝ) ℝ ℝ).hessian base
      (fun t : ℝ => t * t) 0 1 1 = 2 := by
  let cov := CovariantDerivative.trivial 𝓘(ℝ) ℝ ℝ
  have hf : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun x : ℝ => (⟨x, x * x⟩ : TotalSpace ℝ (Bundle.Trivial ℝ ℝ))) := by
    intro x
    rw [contMDiffAt_section]
    exact (contMDiff_id.mul contMDiff_id) x
  have hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := inferInstance
  have hD := hcov.contMDiff.contMDiff
    (by simpa only [ENat.coe_top_add_one] using hf.contMDiffOn)
  have hD0 := (contMDiffOn_univ.mp hD).mdifferentiableAt (x := 0) (by simp)
  have hY : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
      (fun x : ℝ => (⟨x, (1 : TangentSpace 𝓘(ℝ) x)⟩ : TangentBundle 𝓘(ℝ) ℝ)) 0 := by
    have hc : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (fun x : ℝ => (⟨x, (1 : TangentSpace 𝓘(ℝ) x)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    exact hc.mdifferentiableAt (by simp)
  rw [CovariantDerivative.hessian_apply _ base hD0 hY]
  change cov (fun y => cov (fun t : ℝ => t * t) y 1) 0 1 -
    cov (fun t : ℝ => t * t) 0 (base (fun _ => 1) 0 1) = 2
  have hfun : (fun y : ℝ => cov (fun t : ℝ => t * t) y 1) = fun y => 2 * y := by
    funext y
    exact (trivial_square_apply y 1).trans (mul_one (2 * y))
  have hz : cov (fun t : ℝ => t * t) 0 (base (fun _ => 1) 0 1) = 0 := by
    have h := trivial_square_apply 0 (show ℝ from base (fun _ => 1) 0 1)
    exact h.trans (by ring)
  rw [hfun, hz, sub_zero]
  rw [CovariantDerivative.trivial_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun y : ℝ => 2 * y) 0 1 = 2
  have h := (hasDerivAt_id (0 : ℝ)).const_mul 2
  have hh := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h.hasFDerivAt.fderiv
  exact hh.trans (by norm_num)
