import IndexTheory.Geometry.VolumeCurvatureTensor
import IndexTheory.Integration.MetricVolumeCovariant
import IndexTheory.Tensor.TensorProductNabla

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.AngularForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
private theorem totalNabla_trace_orthonormal {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    totalNabla0SFun s (LeviCivita g) (metricTraceFirstTwoField g A) x (Fin.cons X v) =
      ∑ i, totalNabla0SFun (s + 2) (LeviCivita g) A x
        (Fin.cons X (Fin.cons (b i) (Fin.cons (b i) v))) := by
  rw [nabla_metricTraceFirstTwo0S (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) A b _
    (metricInverseInBasis_of_orthonormal g b hb)]
  simp [identityInvMetric, diagonalInvMetric]
  rfl

/-- Differentiating the canonical volume–curvature contraction differentiates
only the curvature: both the metric contraction and oriented volume are parallel. -/
theorem volumeCurvatureTensor_totalNabla_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin 4 → TangentSpace I x) :
    totalNabla0SFun 4 (LeviCivita g) (volumeCurvatureTensor g o) x (Fin.cons X v) =
      ∑ j, ∑ i, metricVolumeFormAt g o x ![v 0, v 1, b i, b j] *
        totalNabla0SFun 4 (LeviCivita g) (metricRm04 g) x
          ![X, v 2, v 3, b j, b i] := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [volumeCurvatureTensor, totalNabla_trace_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [totalNabla_trace_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  conv_lhs =>
    arg 2
    equals Fin.cons X ![v 0, v 1, b i, b j, v 2, v 3, b j, b i] =>
      funext k
      fin_cases k <;> rfl
  change totalNabla0SFun 8 (LeviCivita g)
    (tensor0SFieldProduct ∞ (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (metricVolumeForm g o))
      (metricRm04 g)) x (Fin.cons X ![v 0, v 1, b i, b j, v 2, v 3, b j, b i]) = _
  erw [totalNabla0SFun_product_apply (s := 4) (q := 4)
    (LeviCivita g) (metricCov_smooth g), metricVolumeForm_totalNabla_eq_zero]
  simp only [zero_apply, zero_mul, zero_add]
  have hhead : ![v 0, v 1, b i, b j, v 2, v 3, b j, b i] ∘ Fin.castAdd 4 =
      ![v 0, v 1, b i, b j] := by
    funext k
    fin_cases k <;> rfl
  have htail : ![v 0, v 1, b i, b j, v 2, v 3, b j, b i] ∘ Fin.natAdd 4 =
      ![v 2, v 3, b j, b i] := by
    funext k
    fin_cases k <;> rfl
  rw [hhead, htail]
  change metricVolumeForm g o x ![v 0, v 1, b i, b j] *
    totalNabla0SFun 4 (LeviCivita g) (metricRm04 g) x ![X, v 2, v 3, b j, b i] = _
  rw [metricVolumeForm_apply]

/-- The second Bianchi identity for the actual volume–curvature tensor. -/
theorem volumeCurvatureTensor_second_bianchi
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (u v X Y Z : TangentSpace I x) :
    totalNabla0SFun 4 (LeviCivita g) (volumeCurvatureTensor g o) x ![X, u, v, Y, Z] +
      totalNabla0SFun 4 (LeviCivita g) (volumeCurvatureTensor g o) x ![Y, u, v, Z, X] +
      totalNabla0SFun 4 (LeviCivita g) (volumeCurvatureTensor g o) x ![Z, u, v, X, Y] = 0 := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hX := volumeCurvatureTensor_totalNabla_apply_orthonormal g o x b hb X ![u,v,Y,Z]
  have hY := volumeCurvatureTensor_totalNabla_apply_orthonormal g o x b hb Y ![u,v,Z,X]
  have hZ := volumeCurvatureTensor_totalNabla_apply_orthonormal g o x b hb Z ![u,v,X,Y]
  change totalNabla0SFun 4 (LeviCivita g) (volumeCurvatureTensor g o) x ![X,u,v,Y,Z] = _ at hX
  change totalNabla0SFun 4 (LeviCivita g) (volumeCurvatureTensor g o) x ![Y,u,v,Z,X] = _ at hY
  change totalNabla0SFun 4 (LeviCivita g) (volumeCurvatureTensor g o) x ![Z,u,v,X,Y] = _ at hZ
  rw [hX,hY,hZ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← mul_add, ← mul_add]
  have h := levi_civita_second_bianchi g (x := x) X Y Z (b j) (b i)
  have hvec (a b c d e : TangentSpace I x) : vec5 a b c d e = ![a,b,c,d,e] := by
    funext k
    fin_cases k <;> rfl
  simp only [hvec] at h
  change totalNabla0SFun 4 (LeviCivita g) (metricRm04 g) x ![X,Y,Z,b j,b i] +
    totalNabla0SFun 4 (LeviCivita g) (metricRm04 g) x ![Y,Z,X,b j,b i] +
    totalNabla0SFun 4 (LeviCivita g) (metricRm04 g) x ![Z,X,Y,b j,b i] = 0 at h
  exact (congrArg (fun r : ℝ => metricVolumeFormAt g o x ![u,v,b i,b j] * r) h).trans (mul_zero _)

omit [I.Boundaryless] in
/-- The two volume inputs of the canonical contraction are alternating. -/
theorem volumeCurvatureTensor_skew_first
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (u v w z : TangentSpace I x) :
    volumeCurvatureTensor g o x ![v,u,w,z] = -volumeCurvatureTensor g o x ![u,v,w,z] := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  rw [volumeCurvatureTensor_apply_orthonormal g o x b hb,
    volumeCurvatureTensor_apply_orthonormal g o x b hb, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hs := (metricVolumeFormAt g o x).map_swap (v := ![u,v,b i,b j])
    (i := 0) (j := 1) (by decide)
  have he : ![u,v,b i,b j] ∘ Equiv.swap (0 : Fin 4) 1 = ![v,u,b i,b j] := by
    funext k
    fin_cases k <;> rfl
  rw [he] at hs
  change metricVolumeFormAt g o x ![v,u,b i,b j] = -metricVolumeFormAt g o x ![u,v,b i,b j] at hs
  change metricVolumeFormAt g o x ![v,u,b i,b j] * metricRm04At g x (vec4 w z (b j) (b i)) =
    -(metricVolumeFormAt g o x ![u,v,b i,b j] * metricRm04At g x (vec4 w z (b j) (b i)))
  rw [hs, neg_mul]

omit [I.Boundaryless] in
/-- Covariant differentiation preserves the alternating curvature inputs. -/
theorem volumeCurvatureTensor_totalNabla_skew_last
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (X u v w z : TangentSpace I x) :
    totalNabla0SFun 4 (LeviCivita g) (volumeCurvatureTensor g o) x ![X,u,v,z,w] =
      -totalNabla0SFun 4 (LeviCivita g) (volumeCurvatureTensor g o) x ![X,u,v,w,z] := by
  obtain ⟨Xsec,hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  have hskew : ∀ y : M, Rm04OutputSkewAt (volumeCurvatureTensor g o y) := by
    intro y a b c d
    have hv (a b c d : TangentSpace I y) : vec4 a b c d = ![a,b,c,d] := by
      funext k
      fin_cases k <;> rfl
    rw [hv, hv]
    exact volumeCurvatureTensor_skew_last g o y a b d c
  have h := covariant_derivative_preserves_output_skew (LeviCivita g) Xsec
    (volumeCurvatureTensor g o) x hskew u v z w
  rw [← totalNabla0SFun_apply_section, ← totalNabla0SFun_apply_section, hX] at h
  have hv (a b c d : TangentSpace I x) : vec4 a b c d = ![a,b,c,d] := by
    funext k
    fin_cases k <;> rfl
  simp only [hv] at h
  exact h

end IndexTheory.AngularForm
