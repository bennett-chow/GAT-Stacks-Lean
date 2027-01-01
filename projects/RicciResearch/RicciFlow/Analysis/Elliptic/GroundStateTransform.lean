/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.WeightedSobolev

/-! # Ground-state conjugation of the weighted Dirichlet form -/

noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The smooth zeroth-order coefficient in the conjugated H1 pairing. -/
def groundStateCoefficient (g : SmoothRiemannianMetric I M) (a : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => a x * a x - a x * ΔG g a x,
    (a.contMDiff.mul a.contMDiff).sub (a.contMDiff.mul (Δ_g_contMDiff g a))⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem groundState_gradient_identity (g : SmoothRiemannianMetric I M)
    (a : C^∞⟮I, M; ℝ⟯) (u v : SmoothScalar g) (x : M) :
    g.inner x (gradFun g (smoothScalarMulFun g a u).toFun x)
      (gradFun g (smoothScalarMulFun g a v).toFun x) =
        (a x * a x) * g.inner x (gradFun g u.toFun x) (gradFun g v.toFun x) +
          g.inner x (gradFun g
            (smoothScalarMulFun g a (smoothScalarMulFun g u.toContMDiffMap v)).toFun x)
            (gradFun g a x) := by
  simp only [gradFun_smoothScalarMulFun]
  simp only [smoothScalarMulFun_toFun, SmoothScalar.coe_toContMDiffMap,
    map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [g.symm x (gradFun g a x) (gradFun g v.toFun x)]
  ring

private theorem groundState_pairing_smooth (g : SmoothRiemannianMetric I M)
    (a : C^∞⟮I, M; ℝ⟯) (u v : SmoothScalar g) :
    ⟪smoothMulH1Compl g a (smoothToH1Compl g u),
      smoothMulH1Compl g a (smoothToH1Compl g v)⟫_ℝ =
        weightedDirichletForm g (a*a) (smoothToH1Compl g u) (smoothToH1Compl g v) +
          weightedL2Form g (groundStateCoefficient g a)
            (smoothToH1Compl g u) (smoothToH1Compl g v) := by
  rw [smoothMulH1Compl_smoothToH1Compl, smoothMulH1Compl_smoothToH1Compl,
    inner_smoothToH1Compl_smoothToH1Compl, weightedDirichletForm_smooth,
    weightedL2Form_smooth]
  let μ := riemannianVolumeMeasure I M g
  have : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let p := smoothScalarMulFun g a (smoothScalarMulFun g u.toContMDiffMap v)
  have hgreen : (∫ x, g.inner x (gradFun g p.toFun x) (gradFun g a x) ∂μ) =
      -(∫ x, p.toFun x * ΔG g a x ∂μ) :=
    green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g p.smooth a.contMDiff
      (HasCompactSupport.of_compactSpace _)
  have he_int : Integrable (fun x => (a x * a x) *
      g.inner x (gradFun g u.toFun x) (gradFun g v.toFun x)) μ :=
    ((a.contMDiff.continuous.mul a.contMDiff.continuous).mul
      (u.continuous_inner_grad v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg_int : Integrable (fun x => g.inner x (gradFun g p.toFun x) (gradFun g a x)) μ :=
    p.integrable_inner_grad ⟨a, a.contMDiff⟩
  have h0_int : Integrable (fun x => (a x * a x) * (u.toFun x * v.toFun x)) μ :=
    ((a.contMDiff.continuous.mul a.contMDiff.continuous).mul
      (u.continuous_mul v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV_int : Integrable (fun x => (a x * ΔG g a x) * (u.toFun x * v.toFun x)) μ :=
    ((a.contMDiff.continuous.mul (Δ_g_contMDiff g a).continuous).mul
      (u.continuous_mul v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_eq : (∫ x, g.inner x (gradFun g (smoothScalarMulFun g a u).toFun x)
      (gradFun g (smoothScalarMulFun g a v).toFun x) ∂μ) =
      (∫ x, (a x * a x) * g.inner x (gradFun g u.toFun x) (gradFun g v.toFun x) ∂μ) -
        ∫ x, (a x * ΔG g a x) * (u.toFun x * v.toFun x) ∂μ := by
    calc
      _ = ∫ x, (a x * a x) * g.inner x (gradFun g u.toFun x) (gradFun g v.toFun x) +
          g.inner x (gradFun g p.toFun x) (gradFun g a x) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall (groundState_gradient_identity g a u v))
      _ = _ := by
        rw [integral_add he_int hg_int, hgreen, sub_eq_add_neg]
        congr 1
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by dsimp [p, smoothScalarMulFun]; ring)
  have h0_eq : (∫ x, (smoothScalarMulFun g a u).toFun x *
      (smoothScalarMulFun g a v).toFun x ∂μ) =
        ∫ x, (a x * a x) * (u.toFun x * v.toFun x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => by
      simp only [smoothScalarMulFun_toFun]; ring))
  have hV_eq : (∫ x, groundStateCoefficient g a x * (u.toFun x * v.toFun x) ∂μ) =
      (∫ x, (a x * a x) * (u.toFun x * v.toFun x) ∂μ) -
        ∫ x, (a x * ΔG g a x) * (u.toFun x * v.toFun x) ∂μ := by
    change (∫ x, (a x * a x - a x * ΔG g a x) * (u.toFun x * v.toFun x) ∂μ) = _
    simp_rw [sub_mul]
    exact integral_sub h0_int hV_int
  change (∫ x, (smoothScalarMulFun g a u).toFun x *
      (smoothScalarMulFun g a v).toFun x ∂μ) +
    (∫ x, g.inner x (gradFun g (smoothScalarMulFun g a u).toFun x)
      (gradFun g (smoothScalarMulFun g a v).toFun x) ∂μ) = _
  rw [h0_eq, hg_eq, hV_eq]
  change _ = (∫ x, (a x * a x) * g.inner x (gradFun g u.toFun x)
    (gradFun g v.toFun x) ∂μ) + _
  ring

/-- Multiplication by the square root of a density conjugates its energy into
the ordinary H1 pairing with the indicated smooth scalar correction. -/
theorem groundState_pairing (g : SmoothRiemannianMetric I M)
    (a : C^∞⟮I, M; ℝ⟯) (u v : H1Compl g) :
    ⟪smoothMulH1Compl g a u, smoothMulH1Compl g a v⟫_ℝ =
      weightedDirichletForm g (a*a) u v + weightedL2Form g (groundStateCoefficient g a) u v := by
  refine UniformSpace.Completion.induction_on₂
    (p := fun u v : H1Compl g =>
      ⟪smoothMulH1Compl g a u, smoothMulH1Compl g a v⟫_ℝ =
        weightedDirichletForm g (a*a) u v + weightedL2Form g (groundStateCoefficient g a) u v)
    u v ?_ ?_
  · exact isClosed_eq
      (((smoothMulH1Compl g a).continuous.comp continuous_fst).inner
        ((smoothMulH1Compl g a).continuous.comp continuous_snd))
      ((((weightedDirichletForm g (a*a)).continuous.comp continuous_fst).clm_apply
          continuous_snd).add
        (((weightedL2Form g (groundStateCoefficient g a)).continuous.comp continuous_fst).clm_apply
          continuous_snd))
  · intro u v
    exact groundState_pairing_smooth g a u v

/-- Reciprocal smooth multipliers cancel on the canonical Sobolev space. -/
theorem smoothMulH1Compl_cancel (g : SmoothRiemannianMetric I M)
    (a b : C^∞⟮I, M; ℝ⟯) (hab : ∀ x, a x * b x = 1) (u : H1Compl g) :
    smoothMulH1Compl g a (smoothMulH1Compl g b u) = u := by
  refine UniformSpace.Completion.induction_on
    (p := fun u : H1Compl g => smoothMulH1Compl g a (smoothMulH1Compl g b u) = u)
    u ?_ ?_
  · exact isClosed_eq ((smoothMulH1Compl g a).continuous.comp
      (smoothMulH1Compl g b).continuous) continuous_id
  · intro w
    change smoothMulH1Compl g a (smoothMulH1Compl g b (smoothToH1Compl g w)) =
      smoothToH1Compl g w
    rw [smoothMulH1Compl_smoothToH1Compl, smoothMulH1Compl_smoothToH1Compl]
    congr 1
    apply SmoothScalar.ext
    funext x
    change a x * (b x * w.toFun x) = w.toFun x
    rw [← mul_assoc, hab x, one_mul]

/-- A smooth factor in the test function can be absorbed into the density. -/
theorem weightedL2Form_mul_right (g : SmoothRiemannianMetric I M)
    (ρ a : C^∞⟮I, M; ℝ⟯) (u v : H1Compl g) :
    weightedL2Form g ρ u (smoothMulH1Compl g a v) = weightedL2Form g (ρ*a) u v := by
  refine UniformSpace.Completion.induction_on₂
    (p := fun u v : H1Compl g => weightedL2Form g ρ u (smoothMulH1Compl g a v) =
      weightedL2Form g (ρ*a) u v) u v ?_ ?_
  · exact isClosed_eq
      (((weightedL2Form g ρ).continuous.comp continuous_fst).clm_apply
        ((smoothMulH1Compl g a).continuous.comp continuous_snd))
      (((weightedL2Form g (ρ*a)).continuous.comp continuous_fst).clm_apply continuous_snd)
  · intro w z
    change weightedL2Form g ρ (smoothToH1Compl g w)
      (smoothMulH1Compl g a (smoothToH1Compl g z)) =
        weightedL2Form g (ρ*a) (smoothToH1Compl g w) (smoothToH1Compl g z)
    rw [smoothMulH1Compl_smoothToH1Compl, weightedL2Form_smooth, weightedL2Form_smooth]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      change ρ x * (w.toFun x * (a x * z.toFun x)) = (ρ x * a x) * (w.toFun x * z.toFun x)
      ring)

/-- The scalar form pairs a test function with the density times the data. -/
theorem weightedL2Form_eq_inner (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u v : H1Compl g) :
    weightedL2Form g ρ u v =
      ⟪H1ComplToLp g v, H1ComplToLp g (smoothMulH1Compl g ρ u)⟫_ℝ := by
  rw [weightedL2Form_symm]
  rfl

/-- A smooth factor in the data can also be absorbed into the density. -/
theorem weightedL2Form_mul_left (g : SmoothRiemannianMetric I M)
    (ρ a : C^∞⟮I, M; ℝ⟯) (u v : H1Compl g) :
    weightedL2Form g ρ (smoothMulH1Compl g a u) v = weightedL2Form g (ρ*a) u v := by
  rw [weightedL2Form_symm, weightedL2Form_mul_right, weightedL2Form_symm]

/-- Smooth multipliers compose by pointwise multiplication. -/
theorem smoothMulH1Compl_mul (g : SmoothRiemannianMetric I M)
    (a b : C^∞⟮I, M; ℝ⟯) (u : H1Compl g) :
    smoothMulH1Compl g a (smoothMulH1Compl g b u) = smoothMulH1Compl g (a*b) u := by
  refine UniformSpace.Completion.induction_on
    (p := fun u : H1Compl g => smoothMulH1Compl g a (smoothMulH1Compl g b u) =
      smoothMulH1Compl g (a*b) u) u ?_ ?_
  · exact isClosed_eq ((smoothMulH1Compl g a).continuous.comp
      (smoothMulH1Compl g b).continuous) (smoothMulH1Compl g (a*b)).continuous
  · intro w
    change smoothMulH1Compl g a (smoothMulH1Compl g b (smoothToH1Compl g w)) =
      smoothMulH1Compl g (a*b) (smoothToH1Compl g w)
    rw [smoothMulH1Compl_smoothToH1Compl, smoothMulH1Compl_smoothToH1Compl,
      smoothMulH1Compl_smoothToH1Compl]
    congr 1
    apply SmoothScalar.ext
    funext x
    exact (mul_assoc (a x) (b x) (w.toFun x)).symm

/-- The weighted weak equation becomes a genuine resolvent equation after
multiplication by a nonvanishing square root of the density. -/
theorem weightedWeak_groundState_resolvent (g : SmoothRiemannianMetric I M)
    (a b : C^∞⟮I, M; ℝ⟯) (hab : ∀ x, a x * b x = 1)
    (h u : H1Compl g)
    (hu : ∀ v : H1Compl g,
      weightedDirichletForm g (a*a) u v = weightedL2Form g (a*a) h v) :
    smoothMulH1Compl g a u = resolvent g (H1ComplToLp g
      (smoothMulH1Compl g (groundStateCoefficient g a * b * b) (smoothMulH1Compl g a u) +
        smoothMulH1Compl g a h)) := by
  have haab : (a*a)*b = a := by
    ext x
    change (a x * a x) * b x = a x
    rw [mul_assoc, hab x, mul_one]
  have hcba : (groundStateCoefficient g a * b * b) * a =
      groundStateCoefficient g a * b := by
    ext x
    change ((groundStateCoefficient g a x * b x) * b x) * a x =
      groundStateCoefficient g a x * b x
    calc
      _ = (groundStateCoefficient g a x * b x) * (a x * b x) := by ring
      _ = _ := by rw [hab x, mul_one]
  apply ext_inner_right ℝ
  intro v
  rw [resolvent_inner_eq_lpFunctional, map_add, inner_add_right]
  rw [← weightedL2Form_eq_inner, ← weightedL2Form_eq_inner]
  have he := groundState_pairing g a u (smoothMulH1Compl g b v)
  rw [smoothMulH1Compl_cancel g a b hab, hu, weightedL2Form_mul_right,
    weightedL2Form_mul_right, haab] at he
  rw [weightedL2Form_mul_left, hcba]
  linarith

end RicciFlow.Analysis
