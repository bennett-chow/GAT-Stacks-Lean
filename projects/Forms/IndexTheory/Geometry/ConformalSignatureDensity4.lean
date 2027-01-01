import IndexTheory.Geometry.MetricCurvatureCoordinates4
import IndexTheory.Geometry.SignatureCurvatureDensity4
import IndexTheory.Geometry.PontryaginForm4
import IndexTheory.Integration.MetricVolumeForm
import IndexTheory.Algebra.HodgeCurvatureBlocks4
import DifferentialGeometry.Geometry.Metric.Conformal.Curvature
import DifferentialGeometry.Geometry.Curvature.MetricPairing

/-!
# Conformal invariance of the signature density

For a smooth function `u` and the conformal metric `e^{2u} g` on an oriented four-manifold, the
frame curvature coefficients change by the factor `e^{-2u}` and a Kulkarni–Nomizu term, which
does not affect the Weyl blocks. Hence the signature density scales by `e^{-4u}`, the volume form
by `e^{4u}`, the top form `L₁ = metricSignatureDensity4 • dV` is pointwise unchanged, and so is the
first Pontryagin form.
-/
noncomputable section
open scoped BigOperators Matrix
open DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory.CurvatureCoordinates4

/-- The Kulkarni–Nomizu product `h ⊙ δ` in the slot convention of `tensor`:
`(h ⊙ δ)ᵢⱼₖₗ = hᵢₖ δⱼₗ + hⱼₗ δᵢₖ - hᵢₗ δⱼₖ - hⱼₖ δᵢₗ`. -/
def knTensor (h : Matrix (Fin 4) (Fin 4) ℝ) (i j k l : Fin 4) : ℝ :=
  h i k * (1 : Matrix (Fin 4) (Fin 4) ℝ) j l + h j l * (1 : Matrix (Fin 4) (Fin 4) ℝ) i k -
    h i l * (1 : Matrix (Fin 4) (Fin 4) ℝ) j k - h j k * (1 : Matrix (Fin 4) (Fin 4) ℝ) i l

private theorem weylMatrix_kn_row0 (c : Coefficients) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (h10 : h 1 0 = h 0 1) (h20 : h 2 0 = h 0 2) (h30 : h 3 0 = h 0 3) (h21 : h 2 1 = h 1 2)
    (h31 : h 3 1 = h 1 3) (h32 : h 3 2 = h 2 3) (s : ℝ) (q : Fin 6) :
    weylMatrix (ofTensor fun i j k l => s * (tensor c i j k l + knTensor h i j k l)) 0 q =
      s * weylMatrix c 0 q := by
  fin_cases q <;>
    simp [weylMatrix, matrix, ofTensor, tensor, twoFormValue, knTensor, twoFormActionMatrix,
      ricciMatrix_eq, scalar, Matrix.one_apply, h10, h20, h30, h21, h31, h32] <;> ring

private theorem weylMatrix_kn_row1 (c : Coefficients) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (h10 : h 1 0 = h 0 1) (h20 : h 2 0 = h 0 2) (h30 : h 3 0 = h 0 3) (h21 : h 2 1 = h 1 2)
    (h31 : h 3 1 = h 1 3) (h32 : h 3 2 = h 2 3) (s : ℝ) (q : Fin 6) :
    weylMatrix (ofTensor fun i j k l => s * (tensor c i j k l + knTensor h i j k l)) 1 q =
      s * weylMatrix c 1 q := by
  fin_cases q <;>
    simp [weylMatrix, matrix, ofTensor, tensor, twoFormValue, knTensor, twoFormActionMatrix,
      ricciMatrix_eq, scalar, Matrix.one_apply, h10, h20, h30, h21, h31, h32] <;> ring

private theorem weylMatrix_kn_row2 (c : Coefficients) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (h10 : h 1 0 = h 0 1) (h20 : h 2 0 = h 0 2) (h30 : h 3 0 = h 0 3) (h21 : h 2 1 = h 1 2)
    (h31 : h 3 1 = h 1 3) (h32 : h 3 2 = h 2 3) (s : ℝ) (q : Fin 6) :
    weylMatrix (ofTensor fun i j k l => s * (tensor c i j k l + knTensor h i j k l)) 2 q =
      s * weylMatrix c 2 q := by
  fin_cases q <;>
    simp [weylMatrix, matrix, ofTensor, tensor, twoFormValue, knTensor, twoFormActionMatrix,
      ricciMatrix_eq, scalar, Matrix.one_apply, h10, h20, h30, h21, h31, h32] <;> ring

private theorem weylMatrix_kn_row3 (c : Coefficients) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (h10 : h 1 0 = h 0 1) (h20 : h 2 0 = h 0 2) (h30 : h 3 0 = h 0 3) (h21 : h 2 1 = h 1 2)
    (h31 : h 3 1 = h 1 3) (h32 : h 3 2 = h 2 3) (s : ℝ) (q : Fin 6) :
    weylMatrix (ofTensor fun i j k l => s * (tensor c i j k l + knTensor h i j k l)) 3 q =
      s * weylMatrix c 3 q := by
  fin_cases q <;>
    simp [weylMatrix, matrix, ofTensor, tensor, twoFormValue, knTensor, twoFormActionMatrix,
      ricciMatrix_eq, scalar, Matrix.one_apply, h10, h20, h30, h21, h31, h32] <;> ring

private theorem weylMatrix_kn_row4 (c : Coefficients) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (h10 : h 1 0 = h 0 1) (h20 : h 2 0 = h 0 2) (h30 : h 3 0 = h 0 3) (h21 : h 2 1 = h 1 2)
    (h31 : h 3 1 = h 1 3) (h32 : h 3 2 = h 2 3) (s : ℝ) (q : Fin 6) :
    weylMatrix (ofTensor fun i j k l => s * (tensor c i j k l + knTensor h i j k l)) 4 q =
      s * weylMatrix c 4 q := by
  fin_cases q <;>
    simp [weylMatrix, matrix, ofTensor, tensor, twoFormValue, knTensor, twoFormActionMatrix,
      ricciMatrix_eq, scalar, Matrix.one_apply, h10, h20, h30, h21, h31, h32] <;> ring

private theorem weylMatrix_kn_row5 (c : Coefficients) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (h10 : h 1 0 = h 0 1) (h20 : h 2 0 = h 0 2) (h30 : h 3 0 = h 0 3) (h21 : h 2 1 = h 1 2)
    (h31 : h 3 1 = h 1 3) (h32 : h 3 2 = h 2 3) (s : ℝ) (q : Fin 6) :
    weylMatrix (ofTensor fun i j k l => s * (tensor c i j k l + knTensor h i j k l)) 5 q =
      s * weylMatrix c 5 q := by
  fin_cases q <;>
    simp [weylMatrix, matrix, ofTensor, tensor, twoFormValue, knTensor, twoFormActionMatrix,
      ricciMatrix_eq, scalar, Matrix.one_apply, h10, h20, h30, h21, h31, h32] <;> ring

/-- **Algebraic conformal law for Weyl.** Rescaling a curvature tensor and adding a
Kulkarni–Nomizu term `h ⊙ δ` with symmetric `h` rescales the Weyl operator and does not
otherwise change it. -/
theorem weylMatrix_ofTensor_smul_add_knTensor (c : Coefficients)
    (h : Matrix (Fin 4) (Fin 4) ℝ) (hh : h.IsSymm) (s : ℝ) :
    weylMatrix (ofTensor fun i j k l => s * (tensor c i j k l + knTensor h i j k l)) =
      s • weylMatrix c := by
  have e : ∀ i j, h j i = h i j := fun i j => by
    simpa using congrFun (congrFun hh i) j
  ext p q
  rw [Matrix.smul_apply, smul_eq_mul]
  fin_cases p
  · exact weylMatrix_kn_row0 c h (e 0 1) (e 0 2) (e 0 3) (e 1 2) (e 1 3) (e 2 3) s q
  · exact weylMatrix_kn_row1 c h (e 0 1) (e 0 2) (e 0 3) (e 1 2) (e 1 3) (e 2 3) s q
  · exact weylMatrix_kn_row2 c h (e 0 1) (e 0 2) (e 0 3) (e 1 2) (e 1 3) (e 2 3) s q
  · exact weylMatrix_kn_row3 c h (e 0 1) (e 0 2) (e 0 3) (e 1 2) (e 1 3) (e 2 3) s q
  · exact weylMatrix_kn_row4 c h (e 0 1) (e 0 2) (e 0 3) (e 1 2) (e 1 3) (e 2 3) s q
  · exact weylMatrix_kn_row5 c h (e 0 1) (e 0 2) (e 0 3) (e 1 2) (e 1 3) (e 2 3) s q


theorem selfDualWeylBlock_ofTensor_smul_add_knTensor (c : Coefficients)
    (h : Matrix (Fin 4) (Fin 4) ℝ) (hh : h.IsSymm) (s : ℝ) :
    selfDualWeylBlock (ofTensor fun i j k l => s * (tensor c i j k l + knTensor h i j k l)) =
      s • selfDualWeylBlock c := by
  have H := hodgeBasis_conj_weylMatrix
    (ofTensor fun i j k l => s * (tensor c i j k l + knTensor h i j k l))
  rw [weylMatrix_ofTensor_smul_add_knTensor c h hh s, Matrix.mul_smul, Matrix.smul_mul,
    hodgeBasis_conj_weylMatrix c] at H
  ext i j
  have := congrFun (congrFun H (Fin.castAdd 3 i)) (Fin.castAdd 3 j)
  simp only [Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁,
    Matrix.smul_apply] at this
  exact this.symm

theorem antiSelfDualWeylBlock_ofTensor_smul_add_knTensor (c : Coefficients)
    (h : Matrix (Fin 4) (Fin 4) ℝ) (hh : h.IsSymm) (s : ℝ) :
    antiSelfDualWeylBlock (ofTensor fun i j k l => s * (tensor c i j k l + knTensor h i j k l)) =
      s • antiSelfDualWeylBlock c := by
  have H := hodgeBasis_conj_weylMatrix
    (ofTensor fun i j k l => s * (tensor c i j k l + knTensor h i j k l))
  rw [weylMatrix_ofTensor_smul_add_knTensor c h hh s, Matrix.mul_smul, Matrix.smul_mul,
    hodgeBasis_conj_weylMatrix c] at H
  ext i j
  have := congrFun (congrFun H (Fin.natAdd 3 i)) (Fin.natAdd 3 j)
  simp only [Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂,
    Matrix.smul_apply] at this
  exact this.symm

end IndexTheory.CurvatureCoordinates4

namespace IndexTheory
open CurvatureCoordinates4 MetricCurvature4

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

open scoped Matrix.Norms.Frobenius in
private theorem norm_smul_sq {m n : Type*} [Fintype m] [Fintype n] (s : ℝ)
    (A : Matrix m n ℝ) : ‖s • A‖ ^ 2 = s ^ 2 * ‖A‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- If the curvature coordinates of `ĝ` in a positive `ĝ`-orthonormal frame are those of `g` in a
positive `g`-orthonormal frame, rescaled by `s` and corrected by a symmetric Kulkarni–Nomizu
term, then the signature density rescales by `s²`. -/
theorem metricSignatureDensity4_eq_sq_mul_of_coefficients
    (g ĝ : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (e ê : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hpos : e.orientation = o.orientation x)
    (hÔN : ∀ i j, ĝ.inner x (ê i) (ê j) = if i = j then 1 else 0)
    (hpôs : ê.orientation = o.orientation x)
    (h : Matrix (Fin 4) (Fin 4) ℝ) (hh : h.IsSymm) (s : ℝ)
    (hc : coefficients ĝ x ê =
      ofTensor fun i j k l => s * (tensor (coefficients g x e) i j k l + knTensor h i j k l)) :
    metricSignatureDensity4 ĝ o x = s ^ 2 * metricSignatureDensity4 g o x := by
  rw [metricSignatureDensity4_eq_weyl_norm ĝ o x ê hÔN hpôs,
    metricSignatureDensity4_eq_weyl_norm g o x e hON hpos, hc,
    selfDualWeylBlock_ofTensor_smul_add_knTensor _ h hh s,
    antiSelfDualWeylBlock_ofTensor_smul_add_knTensor _ h hh s, norm_smul_sq, norm_smul_sq]
  ring

omit [T2Space M] in
/-- Rescaling an orthonormal frame by a positive constant `a`: the volume form of a metric for
which the rescaled frame is orthonormal is `a⁻⁴` times the original one. -/
theorem metricVolumeFormAt_eq_of_unitsSMul
    (g ĝ : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hpos : e.orientation = o.orientation x) (a : ℝ) (ha : 0 < a)
    (hÔN : ∀ i j, ĝ.inner x ((e.unitsSMul fun _ => Units.mk0 a ha.ne') i)
      ((e.unitsSMul fun _ => Units.mk0 a ha.ne') j) = if i = j then 1 else 0) :
    (e.unitsSMul fun _ => Units.mk0 a ha.ne').orientation = o.orientation x ∧
      metricVolumeFormAt ĝ o x = (a ^ 4)⁻¹ • metricVolumeFormAt g o x := by
  set ê := e.unitsSMul fun _ => Units.mk0 a ha.ne'
  have hor : ê.orientation = o.orientation x := by
    rw [← hpos]
    refine ((Module.Basis.orientation_eq_iff_det_pos e ê).mpr ?_).symm
    rw [Module.Basis.det_unitsSMul_self]
    simp only [Units.val_mk0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    positivity
  refine ⟨hor, ?_⟩
  have h1 : metricVolumeFormAt ĝ o x ê = 1 := metricVolumeFormAt_apply_basis ĝ o x ê hÔN hor
  have h2 : metricVolumeFormAt g o x ê = a ^ 4 := by
    have hv : (⇑ê) = fun i => a • e i := by
      funext i
      rw [Module.Basis.unitsSMul_apply]
      rfl
    rw [hv]
    change (metricVolumeFormAt g o x).toAlternatingMap (fun i => a • e i) = _
    rw [AlternatingMap.map_smul_univ]
    change (∏ _i : Fin 4, a) • metricVolumeFormAt g o x e = _
    rw [metricVolumeFormAt_apply_basis g o x e hON hpos]
    simp
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (metricVolumeFormAt ĝ o x).toAlternatingMap =
    (a ^ 4)⁻¹ • (metricVolumeFormAt g o x).toAlternatingMap
  rw [(metricVolumeFormAt ĝ o x).toAlternatingMap.eq_smul_basis_det ê,
    (metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det ê]
  change metricVolumeFormAt ĝ o x ê • ê.det =
    (a ^ 4)⁻¹ • (metricVolumeFormAt g o x ê • ê.det)
  rw [h1, h2, smul_smul, inv_mul_cancel₀ (by positivity)]

end IndexTheory

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace IndexTheory
open CurvatureCoordinates4 MetricCurvature4

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The Hessian `∇²u(v, w) = g(∇_v ∇u, w)`. -/
def conformalHessian (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (x : M) (v w : TangentSpace 𝓘(ℝ, Euclidean4) x) : ℝ :=
  g.inner x (LeviCivita g (gradientFun g u) x v) w

/-- In a frame `e`, the symmetric matrix `-(∇²u - du ⊗ du + ½|du|² g)` whose Kulkarni–Nomizu
product is the conformal change of curvature. -/
def conformalKNMatrix (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (x : M)
    (e : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => -(conformalHessian g u x (e a) (e b) -
    mvfderiv 𝓘(ℝ, Euclidean4) (u : M → ℝ) x (e a) * mvfderiv 𝓘(ℝ, Euclidean4) (u : M → ℝ) x (e b) +
      (1 / 2 : ℝ) * normGradSqFun g u x * (1 : Matrix (Fin 4) (Fin 4) ℝ) a b)

/-- **Conformal change of the frame curvature tensor.** For `ĝ = e^{2u} g` and a `g`-orthonormal
frame `e`, in the `ĝ`-orthonormal frame `e^{-u} e`. -/
theorem frameTensor_conformalMetric (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (x : M)
    (e : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hsym : ∀ a b, conformalHessian g u x (e a) (e b) = conformalHessian g u x (e b) (e a))
    (i j k l : Fin 4) :
    frameTensor (conformalMetric g u) x (fun a => Real.exp (-u x) • e a) i j k l =
      Real.exp (-2 * u x) * (frameTensor g x e i j k l + knTensor (conformalKNMatrix g u x e) i j k l) := by
  have hkj := hsym k j
  have hli := hsym l i
  have hlj := hsym l j
  have hki := hsym k i
  unfold conformalHessian at hkj hli hlj hki
  have hON' : ∀ a b, g.inner x (e a) (e b) = (1 : Matrix (Fin 4) (Fin 4) ℝ) b a := by
    intro a b
    rw [hON, Matrix.one_apply]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, Ne.symm hab]
  have hE : Real.exp (-2 * u x) = Real.exp (-u x) ^ 4 * Real.exp (2 * u x) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  rw [hE]
  simp only [frameTensor, DifferentialGeometry.PDE.RicciFlow.metricRm04At_inner]
  change (conformalMetric g u).inner x (riemannOp (LeviCivita (conformalMetric g u)) x _ _ _) _ =
    _ * (g.inner x (riemannOp (LeviCivita g) x _ _ _) _ + _)
  simp only [map_smul, smul_apply, riemannOp_conformalMetric, conformalMetric_inner]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    inner_gradientFun, hON', knTensor, conformalKNMatrix, conformalHessian, hkj, hli, hlj, hki]
  ring

private theorem conformalHessian_symm_sections (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯)
    (X Y : Cₛ^∞⟮𝓘(ℝ, Euclidean4); Euclidean4, (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _)⟯)
    (x : M) :
    g.inner x (LeviCivita g (gradientFun g u) x (X x)) (Y x) =
      g.inner x (LeviCivita g (gradientFun g u) x (Y x)) (X x) := by
  have hgrad := gradientFun_mdiffAt g u.contMDiff x
  have hxy := (LeviCivita_isMetricCompatible g).apply
    hgrad Y.mdifferentiableAt (X x)
  have hyx := (LeviCivita_isMetricCompatible g).apply
    hgrad X.mdifferentiableAt (Y x)
  change mvfderiv 𝓘(ℝ, Euclidean4) (fun y => g.inner y (gradientFun g u y) (Y y)) x (X x) = _ at hxy
  change mvfderiv 𝓘(ℝ, Euclidean4) (fun y => g.inner y (gradientFun g u y) (X y)) x (Y x) = _ at hyx
  simp_rw [inner_gradientFun] at hxy hyx
  have hbr := DifferentialGeometry.Geometry.Connection.mvfderiv_apply_mlieBracket
    X.mdifferentiableAt Y.mdifferentiableAt
    (u.contMDiff.contMDiffAt.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by norm_cast))
    ((𝓘(ℝ, Euclidean4).isInteriorPoint_iff (x := x)).mp BoundarylessManifold.isInteriorPoint)
  have ht := (CovariantDerivative.torsion_eq_zero_iff (LeviCivita g)).mp
    (LeviCivita_torsion_eq_zero g) (x := x) X.mdifferentiableAt Y.mdifferentiableAt
  change LeviCivita g Y x (X x) - LeviCivita g X x (Y x) =
    VectorField.mlieBracket 𝓘(ℝ, Euclidean4) X Y x at ht
  rw [← ht, map_sub] at hbr
  change mvfderiv 𝓘(ℝ, Euclidean4) (fun y => mvfderiv 𝓘(ℝ, Euclidean4) (u : M → ℝ) y (Y y)) x (X x) = _ at hxy
  change mvfderiv 𝓘(ℝ, Euclidean4) (fun y => mvfderiv 𝓘(ℝ, Euclidean4) (u : M → ℝ) y (X y)) x (Y x) = _ at hyx
  linarith

/-- The Hessian of a smooth function is symmetric. -/
theorem conformalHessian_symm (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (x : M) (v w : TangentSpace 𝓘(ℝ, Euclidean4) x) :
    conformalHessian g u x v w = conformalHessian g u x w v := by
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, Euclidean4)) (n := (⊤ : ℕ∞))
    (F := Euclidean4) (V := (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _)) x v
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, Euclidean4)) (n := (⊤ : ℕ∞))
    (F := Euclidean4) (V := (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _)) x w
  have h := conformalHessian_symm_sections g u X Y x
  rw [hX, hY] at h
  exact h

theorem conformalKNMatrix_isSymm (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (x : M)
    (e : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) : (conformalKNMatrix g u x e).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, conformalKNMatrix]
  rw [conformalHessian_symm g u x (e b) (e a), Matrix.one_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; ring
  · simp [hab, Ne.symm hab, mul_comm]

/-- **Pointwise conformal law for the signature density and the volume form.** For
`ĝ = e^{2u} g` on an oriented four-manifold, `L₁(ĝ) = e^{-4u} L₁(g)` and `dV_ĝ = e^{4u} dV_g`. -/
theorem metricSignatureDensity4_conformalMetric (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    metricSignatureDensity4 (conformalMetric g u) o x =
        Real.exp (-4 * u x) * metricSignatureDensity4 g o x ∧
      metricVolumeFormAt (conformalMetric g u) o x =
        Real.exp (4 * u x) • metricVolumeFormAt g o x := by
  obtain ⟨e, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  have ha : 0 < Real.exp (-u x) := Real.exp_pos _
  set ê := e.unitsSMul fun _ => Units.mk0 (Real.exp (-u x)) ha.ne'
  have hê : (⇑ê) = fun a => Real.exp (-u x) • e a := by
    funext a
    rw [Module.Basis.unitsSMul_apply]
    rfl
  have hÔN : ∀ i j, (conformalMetric g u).inner x (ê i) (ê j) = if i = j then 1 else 0 := by
    intro i j
    rw [hê, conformalMetric_inner]
    simp only [map_smul, smul_apply, smul_eq_mul, hON]
    have : Real.exp (2 * u x) * (Real.exp (-u x) * Real.exp (-u x)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show 2 * u x + (-u x + -u x) = 0 by ring, Real.exp_zero]
    split_ifs
    · rw [mul_one, this]
    · simp
  obtain ⟨hpôs, hvol⟩ := metricVolumeFormAt_eq_of_unitsSMul g (conformalMetric g u) o x e hON hpos
    (Real.exp (-u x)) ha hÔN
  have hc : coefficients (conformalMetric g u) x ê =
      ofTensor fun i j k l => Real.exp (-2 * u x) *
        (tensor (coefficients g x e) i j k l + knTensor (conformalKNMatrix g u x e) i j k l) := by
    change ofTensor (frameTensor (conformalMetric g u) x ê) = _
    rw [hê]
    congr 1
    funext i j k l
    rw [frameTensor_conformalMetric g u x e hON (fun a b => conformalHessian_symm g u x _ _),
      tensor_coefficients]
  refine ⟨?_, ?_⟩
  · rw [metricSignatureDensity4_eq_sq_mul_of_coefficients g (conformalMetric g u) o x e ê hON hpos
      hÔN hpôs _ (conformalKNMatrix_isSymm g u x e) _ hc, ← Real.exp_nat_mul]
    ring_nf
  · rw [hvol, ← Real.exp_nat_mul, ← Real.exp_neg]
    ring_nf

/-- **Conformal invariance of the signature top form.** `L₁(ĝ) dV_ĝ = L₁(g) dV_g`. -/
theorem metricSignatureDensity4_smul_metricVolumeFormAt_conformalMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    metricSignatureDensity4 (conformalMetric g u) o x •
        metricVolumeFormAt (conformalMetric g u) o x =
      metricSignatureDensity4 g o x • metricVolumeFormAt g o x := by
  obtain ⟨h1, h2⟩ := metricSignatureDensity4_conformalMetric g u o x
  rw [h1, h2, smul_smul]
  congr 1
  have hx : Real.exp (-4 * u x) * Real.exp (4 * u x) = 1 := by rw [← Real.exp_add]; simp
  linear_combination metricSignatureDensity4 g o x * hx

/-- **Conformal invariance of the Chern–Weil Pontryagin form** `p₁ = 3 L₁` in dimension four. -/
theorem pontryaginFormAt_conformalMetric (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (u : C^∞⟮𝓘(ℝ, Euclidean4), M; ℝ⟯) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    pontryaginFormAt (conformalMetric g u) x = pontryaginFormAt g x := by
  rw [pontryaginFormAt_eq_smul_metricVolumeFormAt _ o, pontryaginFormAt_eq_smul_metricVolumeFormAt _ o,
    mul_smul, mul_smul, metricSignatureDensity4_smul_metricVolumeFormAt_conformalMetric]

end IndexTheory
