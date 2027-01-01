/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.DistributionalSolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CutoffGraph

/-! # Scalar components of an intrinsic weak first jet

Testing value and derivative coordinates against compact smooth frame fields
defines bounded operators even though our common orthonormal frame is merely
measurable. The factors `exp(-f/2)` undo the weight used in the Hilbert model.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "V₄" => EuclideanSpace ℝ ι
local notation "D₄" => EuclideanSpace ℝ (ι × ι)
local notation "G" => Lp V₄ 2 μ × Lp D₄ 2 μ
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "D" => dirichletTestFields (univ : Set M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (F : MeasurableTangentFrame g) (f : C^∞⟮I₄, M; ℝ⟯)

omit [T3Space M] [SigmaCompactSpace M] in
theorem inner_outer_homCoords (x : M) (A : TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x)
    (u w : TangentSpace I₄ x) :
    inner ℝ (euclideanOuter (F.coords x u) (F.coords x w)) (F.homCoords x A) =
      g.inner x w (A u) := by
  have he (i : ι) : ∑ j, F.homCoords x A (i,j) *
      euclideanOuter (F.coords x u) (F.coords x w) (i,j) =
      F.coords x u i * g.inner x w (A (F.vec i x)) := by
    rw [← F.coords_inner, PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ * (F.coords x u i * F.coords x w j) = F.coords x u i *
      (F.coords x (A (F.vec i x)) j * F.coords x w j)
    change F.coords x (A (F.vec i x)) j * _ = _
    ring
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  change (∑ i, ∑ j, F.homCoords x A (i,j) *
    euclideanOuter (F.coords x u) (F.coords x w) (i,j)) = _
  simp only [he]
  conv_rhs => rw [← F.fromCoords_coords x u]
  simp only [MeasurableTangentFrame.fromCoords, map_sum, map_smul, smul_eq_mul]

theorem compactCoords_memLinfty (a : M → ℝ) (ha : Continuous a) (Y : D) :
    MemLp (fun x => a x • F.coords x (Y.val x)) ⊤ μ := by
  let b := fun x => |a x| * Real.sqrt (g.inner x (Y.val x) (Y.val x))
  have hb : Continuous b := ha.abs.mul (vectorPairing g Y.val Y.val).contMDiff.continuous.sqrt
  have hC := dirichletTestFields_hasCompactSupport Y
  have hc : HasCompactSupport b := by
    apply HasCompactSupport.of_support_subset_isCompact hC
    intro x hx
    by_contra hn
    have hz : Y.val x = (0 : TangentSpace I₄ x) := image_eq_zero_of_notMem_tsupport hn
    exact hx (by change |a x| * Real.sqrt (g.inner x (Y.val x) (Y.val x)) = 0; simp [hz])
  apply (hb.memLp_top_of_hasCompactSupport hc μ).mono'
    (ha.aestronglyMeasurable.smul (F.measurable_coords Y.val).aestronglyMeasurable)
  exact .of_forall fun x => by
    change ‖a x • F.coords x (Y.val x)‖ ≤ |a x| * Real.sqrt (g.inner x (Y.val x) (Y.val x))
    rw [norm_smul, Real.norm_eq_abs, ← F.coords_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Metric pairing with a compact smooth field, as a map from the weighted value slot. -/
def componentL2 (Y : D) : Lp V₄ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (innerSL ℝ : V₄ →L[ℝ] V₄ →L[ℝ] ℝ).holderL μ ⊤ 2 2
    ((compactCoords_memLinfty F _
      (Real.continuous_exp.comp (f.contMDiff.continuous.div_const 2).neg) Y).toLp _)

theorem componentL2_ae (Y : D) (v : Lp V₄ 2 μ) :
    componentL2 F f Y v =ᵐ[μ] fun x =>
      Real.exp (-(f x / 2)) * inner ℝ (F.coords x (Y.val x)) (v x) := by
  let a := fun x => Real.exp (-(f x / 2))
  have ha : Continuous a := Real.continuous_exp.comp (f.contMDiff.continuous.div_const 2).neg
  have hY := compactCoords_memLinfty F a ha Y
  let B : V₄ →L[ℝ] V₄ →L[ℝ] ℝ := innerSL ℝ
  filter_upwards [B.coeFn_holder (r := 2) (hY.toLp _) v, hY.coeFn_toLp] with x hx hy
  exact hx.trans (by
    change inner ℝ (hY.toLp _ x) (v x) = _
    rw [hy, real_inner_smul_left])

/-- Recover the directional covariant derivative by two compact frame fields. -/
def covComponentL2 (X Y : D) : Lp D₄ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  let hX := compactCoords_memLinfty F (fun _ => (1 : ℝ)) continuous_const X
  let hY := compactCoords_memLinfty F _
    (Real.continuous_exp.comp (f.contMDiff.continuous.div_const 2).neg) Y
  let XY := euclideanOuter.holder (⊤ : ℝ≥0∞) (hX.toLp _) (hY.toLp _)
  (innerSL ℝ : D₄ →L[ℝ] D₄ →L[ℝ] ℝ).holderL μ ⊤ 2 2 XY

theorem covComponentL2_ae (X Y : D) (v : Lp D₄ 2 μ) :
    covComponentL2 F f X Y v =ᵐ[μ] fun x => Real.exp (-(f x/2)) *
      inner ℝ (euclideanOuter (F.coords x (X.val x)) (F.coords x (Y.val x))) (v x) := by
  let a := fun x => Real.exp (-(f x/2))
  have ha : Continuous a := Real.continuous_exp.comp (f.contMDiff.continuous.div_const 2).neg
  have hX := compactCoords_memLinfty F (fun _ => (1 : ℝ)) continuous_const X
  have hY := compactCoords_memLinfty F a ha Y
  let XY := euclideanOuter.holder (⊤ : ℝ≥0∞) (hX.toLp _) (hY.toLp _)
  let B : D₄ →L[ℝ] D₄ →L[ℝ] ℝ := innerSL ℝ
  filter_upwards [B.coeFn_holder (r := 2) XY v, euclideanOuter.coeFn_holder (r := ⊤)
    (hX.toLp _) (hY.toLp _), hX.coeFn_toLp, hY.coeFn_toLp] with x hx hxy hxx hyy
  exact hx.trans (by change inner ℝ (XY x) (v x) = _; rw [hxy, hxx, hyy, one_smul,
    map_smul, real_inner_smul_left])

/-- The directional derivative of a test field is again compactly supported. -/
def compactNablaAlong (X Y : D) : D :=
  ⟨smoothNablaAlong g X.val Y.val, by
    obtain ⟨K, hK, hsub, hx⟩ := X.property
    refine ⟨K, hK, hsub, fun x h => ?_⟩
    change (LeviCivita g) Y.val x (X.val x) = 0
    rw [hx x h, map_zero]⟩

/-- Weak directional derivative of the scalar component `g(U,Y)` in direction `X`. -/
def scalarDerivativeL2 (X Y : D) : G →L[ℝ] Lp ℝ 2 μ :=
  (covComponentL2 F f X Y).comp (ContinuousLinearMap.snd _ _ _) +
    (componentL2 F f (compactNablaAlong (g := g) X Y)).comp (ContinuousLinearMap.fst _ _ _)

private theorem exp_half_cancel (t a : ℝ) : Real.exp (-(t/2)) * (Real.exp (t/2) * a) = a := by
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem componentL2_test {Ω : Set M} (Y : D) (U : dirichletTestFields Ω) :
    componentL2 F f Y (F.valueL2 f U) =ᵐ[μ] fun x => g.inner x (U.val x) (Y.val x) := by
  filter_upwards [componentL2_ae F f Y (F.valueL2 f U),
    (F.weightedCoords_memLp f U.val (dirichletTestFields_hasCompactSupport U)).coeFn_toLp]
    with x h1 h2
  rw [h1, MeasurableTangentFrame.valueL2, h2, real_inner_smul_right, F.coords_inner,
    exp_half_cancel, g.symm]

theorem scalarDerivativeL2_test {Ω : Set M} (X Y : D) (U : dirichletTestFields Ω) :
    scalarDerivativeL2 F f X Y (F.testGraphMap f Ω U) =ᵐ[μ] fun x =>
      mvfderiv I₄ (vectorPairing g U.val Y.val) x (X.val x) := by
  let P := covComponentL2 F f X Y (F.derivL2 f U)
  let R := componentL2 F f (compactNablaAlong (g := g) X Y) (F.valueL2 f U)
  filter_upwards [Lp.coeFn_add P R, covComponentL2_ae F f X Y (F.derivL2 f U),
    (F.weightedHomCoords_memLp f U.val (dirichletTestFields_hasCompactSupport U)).coeFn_toLp,
    componentL2_test F f (compactNablaAlong (g := g) X Y) U] with x hx hP hU hR
  change (P+R) x = _
  rw [hx, Pi.add_apply, show P x = _ from hP, show R x = _ from hR,
    MeasurableTangentFrame.derivL2, hU, real_inner_smul_right, inner_outer_homCoords,
    exp_half_cancel, g.symm x (Y.val x)]
  exact ((LeviCivita_isMetricCompatible g).mvfderiv_inner (X.val x)
    U.val.mdifferentiableAt Y.val.mdifferentiableAt).symm

end BryantBlueprint
