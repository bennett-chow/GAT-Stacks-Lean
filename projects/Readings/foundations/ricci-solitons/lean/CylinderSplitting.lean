/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.RicciSoliton.CylinderRigidity
import DifferentialGeometry.Bundle.SmoothSubbundle.Kernel
import DifferentialGeometry.Geometry.Curvature.RicciSharpSmooth
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciNullity
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciNullity
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Basic
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Subbundle
import DifferentialGeometry.Geometry.Metric.UniversalCover.ParallelLineSplitting
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ProductCover

/-! # From parallel normalized Ricci to the cylinder

The line is the kernel of the Ricci endomorphism. Its invariance follows
by differentiating on two smooth slots. On the universal cover we keep
the unit field, its primitive and the product isometry together.
The geometric argument starts at parallelism. The last two theorems
use the earlier weighted proof to establish that input.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

open RicciFlow.Geometry.CylinderRigidity
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
open DifferentialGeometry.Geometry.Curvature.DimensionThree.NormedSpace
open DifferentialGeometry.Topology.Morse
namespace RicciFlow.Geometry.CylinderSplitting

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance regular_one : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
private local instance regular_two : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
private local instance regular_three : IsManifold I 3 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [T2Space M] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma directional_zero {n : ℕ} (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (I := I) (M := M) ∞ n)
    (ht : ∀ x, totalNabla0SFun n (LeviCivita g) T x = 0)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    nabla0SFun n (LeviCivita g) X T x = 0 := by
  apply tensor0SSpace_ext n x
  intro v
  rw [← totalNabla0SFun_apply_section, ht, Tensor0SSpace.zero_apply, Tensor0SSpace.zero_apply]

omit [SigmaCompactSpace M] in
private lemma ratio_null (g : SmoothRiemannianMetric I M) (hR : ∀ x, 0 < metricScalarAt g x)
    (x : M) (v : TangentSpace I x) :
    v ∈ (ricciSharp g x).ker ↔ ∀ w, ricciRatio g hR x (vec2 v w) = 0 := by
  have eval (w : TangentSpace I x) :
      ricciRatio g hR x (vec2 v w) =
        (metricScalarAt g x)⁻¹ * g.inner x (ricciSharp g x v) w := by
    unfold ricciRatio
    rw [tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
      inner_ricciSharp, ← metricRicciAt_apply_eq_ricciTensor]
    rfl
  constructor
  · intro hv w
    change ricciSharp g x v = 0 at hv
    rw [eval, hv]
    simp
  · intro hv
    change ricciSharp g x v = 0
    by_contra hn
    have he := hv (ricciSharp g x v)
    rw [eval] at he
    exact (mul_pos (inv_pos.mpr (hR x)) (g.pos x _ hn)).ne' he

omit [SigmaCompactSpace M] in
/-- The left kernel of the Ricci tensor is closed under covariant differentiation
of local sections. Constant rank is unnecessary for this step. -/
-- BEGIN READER kernel_invariant
theorem kernel_invariant (g : SmoothRiemannianMetric I M) (hR : ∀ x, 0 < metricScalarAt g x)
    (ht : ∀ x, totalNabla0SFun 2 (LeviCivita g) (ricciRatio g hR) x = 0) :
    IsCovariantlyInvariantSubmoduleFamily (LeviCivita g) (fun x => (ricciSharp g x).ker) := by
  intro Y U hopen hY x hx v
  rw [ratio_null g hR]
  intro w
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w
  let T := ricciRatio g hR
  let V := ![Y, Z]
  have hslots (p : M) : (fun a => V a p) = vec2 (Y p) (Z p) := by
    funext i
    fin_cases i <;> rfl
  have hl : (fun p => T p (fun a => V a p)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with p hp
    rw [hslots]
    exact (ratio_null g hR p _).mp (hY p hp) (Z p)
  have hd := nabla0SFun_eval_smooth_slots (LeviCivita g) X V T x
  rw [directional_zero g T ht, Tensor0SSpace.zero_apply,
    DifferentialGeometry.Tensor.Coordinates.mvfderiv_congr_eventually _ hl,
    mvfderiv_real_eq_mfderiv, mfderiv_const, Fin.sum_univ_two] at hd
  let DY := LeviCivita g Y x v
  let DZ := LeviCivita g Z x v
  have ha : Function.update (fun a => V a x) 0 DY = vec2 DY (Z x) := by
    funext i
    fin_cases i <;> simp [V, vec2]
  have hb : Function.update (fun a => V a x) 1 DZ = vec2 (Y x) DZ := by
    funext i
    fin_cases i <;> simp [V, vec2]
  rw [hX] at hd
  change 0 = (0 : ℝ) - (T x (Function.update (fun a => V a x) 0 DY) +
    T x (Function.update (fun a => V a x) 1 DZ)) at hd
  have hlast : T x (vec2 (Y x) DZ) = 0 := (ratio_null g hR x _).mp (hY x hx) DZ
  rw [ha, hb, hlast, hZ, add_zero, zero_sub, eq_neg_iff_add_eq_zero, zero_add] at hd
  exact hd
-- END READER kernel_invariant

omit [SigmaCompactSpace M] in
/-- The rank-one Ricci kernel is a smooth line preserved by Levi-Civita
transport. The metric need not be complete or satisfy a soliton equation. -/
-- BEGIN READER parallel_line
theorem parallel_line (g : SmoothRiemannianMetric I M) (hR : ∀ x, 0 < metricScalarAt g x)
    (ht : ∀ x, totalNabla0SFun 2 (LeviCivita g) (ricciRatio g hR) x = 0)
    (hd : ∀ x, Module.finrank ℝ (ricciSharp g x).ker = 1) :
    ∃ S : ContMDiffVectorSubbundle (I := I) (F := E) (V := TangentSpace I) (n := ∞),
      S.rank = 1 ∧ (∀ x, S.fiber x = (ricciSharp g x).ker) ∧
      IsParallelSubmoduleFamily g S.fiber := by
  obtain ⟨S, hr, he⟩ := ContMDiffVectorSubbundle.exists_smooth_subbundle_of_locally_eq_kernel
    (I := I) (F₁ := E) (F₂ := E) (V₁ := TangentSpace I) (V₂ := TangentSpace I) (n := ∞)
    (fun x => (ricciSharp g x).ker) 1 (fun _ =>
      ⟨Set.univ, ricciSharp g, isOpen_univ, Set.mem_univ _, (ricciSharp_contMDiff g).contMDiffOn,
        fun x _ => hd x, fun _ _ => rfl⟩)
  refine ⟨S, hr, he, ?_⟩
  apply Connection.ContMDiffVectorSubbundle.isParallelSubmoduleFamily_of_rank_eq_one g S hr
  rw [show S.fiber = fun x => (ricciSharp g x).ker from funext he]
  exact kernel_invariant g hR ht
-- END READER parallel_line

variable [ConnectedSpace M]

omit [SigmaCompactSpace M] in
private lemma parallel_norm {n : ℕ} (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ n)
    (hA : ∀ (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M),
      nabla0SFun n (LeviCivita g) X A y = 0) (x p : M) :
    normSq0S g x n (A x) = normSq0S g p n (A p) := by
  let u (y : M) := normSq0S g y n (A y)
  have hu := (DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth g A).mdifferentiable
    (by simp)
  have hzero (y : M) : mfderiv I 𝓘(ℝ, ℝ) u y = 0 := by
    ext v
    obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) y v
    have hm := LeviCivita_isMetricCompatible g
    have hd := normSq0S_nabla _ g hm A X y
    have hi : inner0S g y n 0 (A y) = 0 := by
      simpa using inner0S_smul_left g y n (0 : ℝ) (A y) (A y)
    rw [hA X y, hi, mul_zero, mvfderiv_real_eq_mfderiv, hX] at hd
    exact hd
  have hl : IsLocallyConstant u := isLocallyConstant_of_mfderiv_eq_zero (I := I) hu hzero
  exact hl.apply_eq_of_preconnectedSpace x p

omit [SigmaCompactSpace M] in
/-- A parallel tensor agreeing with a constant multiple of the metric at
one point agrees with that multiple everywhere. -/
-- BEGIN READER propagate
theorem propagate (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (I := I) (M := M) ∞ 2)
    (ht : ∀ x, totalNabla0SFun 2 (LeviCivita g) T x = 0)
    (c : ℝ) (p : M) (hp : T p = c • metricTensorField g p) (x : M) :
    T x = c • metricTensorField g x := by
  let A := T + (-c) • metricTensorField g
  have ha (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
      nabla0SFun 2 (LeviCivita g) X A y = 0 := by
    dsimp only [A]
    rw [nabla0SFun_add, nabla0SFun_smul, directional_zero g T ht,
      nabla_metric_zero _ g (LeviCivita_isMetricCompatible g), smul_zero, zero_add]
  let u (y : M) := normSq0S g y 2 (A y)
  have eq (y : M) : u y = 0 ↔ T y = c • metricTensorField g y := by
    have ha : A y = T y + (-c) • metricTensorField g y := rfl
    unfold u
    rw [normSq0S_eq_zero_iff, ha, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
  exact (eq x).mp ((parallel_norm g A ha x p).trans ((eq p).mpr hp))
-- END READER propagate

omit [SigmaCompactSpace M] in
/-- On a soliton, the parallel normalized tensor itself forces zero reaction.
This step uses neither a cutoff nor a decay assumption. -/
-- BEGIN READER defect
theorem defect {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : gradientRicciSoliton g f 1) (hdim : Module.finrank ℝ E = 3)
    (hR : ∀ x : M, 0 < metricScalarAt g x)
    (ht : ∀ x, totalNabla0SFun 2 (LeviCivita g) (ricciRatio g hR) x = 0)
    (x : M) : ricciReactionDefectAt g x = 0 := by
  let T := ricciRatio g hR
  let R : C^∞⟮I, M; ℝ⟯ := ⟨fun y => metricScalarAt g y, metricScalar_smooth g⟩
  let c := normSq0S g x 2 (T x)
  have hconst : ricciNormSqScalarRatio g hR = ContMDiffMap.const c := by
    ext y
    change normSq0S g y 2 (metricRicci g y) * metricScalarAt g y ^ (-2 : ℝ) = c
    rw [show c = normSq0S g y 2 (T y) from parallel_norm g T (directional_zero g T ht) x y]
    dsimp only [T, ricciRatio]
    rw [tensor0SField_smulByFun_apply, normSq0S_eq_inner, normSq0S_eq_inner,
      inner0S_smul_left, inner0S_smul_right, Real.rpow_neg (hR y).le, Real.rpow_two,
      ← inv_pow]
    ring
  have he : weightedLaplacian g f (ricciNormSqScalarRatio g hR) x +
      2 * R x ^ (-1 : ℝ) * g.inner x (gradFun g R x)
        (gradFun g (ricciNormSqScalarRatio g hR) x) =
      2 * R x ^ (-4 : ℝ) * normSq0S g x 3 (ricciGradientCouplingAt g x) +
        4 * R x ^ (-3 : ℝ) * ricciReactionDefectAt g x :=
    gradientRicciSoliton_ricci_norm_sq_scalar_ratio_identity h hR x
  have hg : gradFun g (ricciNormSqScalarRatio g hR) x = 0 := by
    rw [hconst]
    exact Operator.gradFun_const g c x
  rw [hg, hconst, weightedLaplacian_const, map_zero, mul_zero, zero_add] at he
  have hr : 0 < R x := hR x
  have hd := ricciReactionDefectAt_nonneg_of_finrank_eq_three g x hdim
  have hu := normSq0S_nonneg g x 3 (ricciGradientCouplingAt g x)
  have ha : 0 < 2 * R x ^ (-4 : ℝ) := by positivity
  have hb : 0 < 4 * R x ^ (-3 : ℝ) := by positivity
  have hb0 := ((add_eq_zero_iff_of_nonneg (mul_nonneg ha.le hu)
    (mul_nonneg hb.le hd)).mp he.symm).2
  exact (mul_eq_zero.mp hb0).resolve_left hb.ne'
-- END READER defect

omit [ConnectedSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma operator_nonnegative (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (x : M) : metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
  rw [mem_algebraicCurvatureOperatorNonnegativeCone]
  intro n c v w
  obtain ⟨a, b, _, he⟩ :=
    DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.three_bivector_quadratic_realized
      g x hdim (metricAlgebraicCurvatureTensorAt g x) c v w
  rw [← he]
  exact hsec x a b

omit [ConnectedSpace M] [SigmaCompactSpace M] in
private lemma nullity_one (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (x : M) (hx : metricCurvatureOperatorRankAt g x hdim = 1) :
    Module.finrank ℝ (ricciSharp g x).ker = 1 := by
  rw [← curvatureOperatorImageAnnihilatorAt_eq_ker_ricciSharp g x
    (operator_nonnegative g hdim hsec x)]
  apply curvatureOperatorImageAnnihilatorAt_finrank hdim
  rw [← metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank g x hdim]
  exact hx

/-- A null direction exists at every point. In the alternative, parallelism
would propagate the round value to a point with a nontrivial Ricci kernel. -/
-- BEGIN READER nullity
theorem nullity [NoncompactSpace M] {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hc : RiemannianMetricComplete g) (h : gradientRicciSoliton g f 1)
    (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x)
    (ht : ∀ x, totalNabla0SFun 2 (LeviCivita g) (ricciRatio g hR) x = 0)
    (x : M) : Module.finrank ℝ (ricciSharp g x).ker = 1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hzero := defect h hdim hR ht
  apply nullity_one g hdim hsec x
  by_contra hnone
  have cone := operator_nonnegative g hdim hsec
  have hein : ∀ v w : TangentSpace I x, metricRicciAt g x (vec2 v w) =
      metricScalarAt g x / 3 * g.inner x v w := by
    apply metricRicciAt_eq_scalar_div_three_of_ricciReactionDefectAt_eq_zero_of_sectional_pos
      g x hdim (hzero x)
    intro v w hvw
    by_contra! hn
    have hpair : vec2 (I := I) v w = ![v, w] := by
      funext i
      fin_cases i <;> simp [vec2]
    rw [hpair] at hvw
    have hg := Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hvw
    rw [Riemannian.sectionalCurvatureDenominator_def] at hg
    rcases NormedSpace.metricCurvatureOperatorRankAt_eq_zero_or_one_of_null_sectional
        g x hdim (cone x) (hzero x) hg (le_antisymm hn (hsec x v w)) with hz | ho
    · exact (hR x).ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero g x
        ((metricCurvatureOperatorRankAt_eq_zero_iff g x hdim).mp hz))
    · exact hnone ho
  have hp : ricciRatio g hR x = (1 / 3 : ℝ) • metricTensorField g x := by
    apply tensor0SSpace_ext 2 x
    intro a
    have hpair : vec2 (I := I) (a 0) (a 1) = a := by
      funext i
      fin_cases i <;> rfl
    have he := hein (a 0) (a 1)
    rw [hpair] at he
    unfold ricciRatio
    rw [tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply, Tensor0SSpace.smul_apply,
      metricTensorField_apply, smul_eq_mul, smul_eq_mul]
    change (metricScalarAt g x)⁻¹ * metricRicciAt g x a = _
    rw [he]
    field_simp [(hR x).ne']
  obtain ⟨p, hr⟩ := rank_one g hc hdim hsec hR hzero
  have hdimK := nullity_one g hdim hsec p hr
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (ricciSharp g p).ker ≠ ⊥ by
      intro hz
      rw [hz, finrank_bot] at hdimK
      exact Nat.zero_ne_one hdimK)
  have hh := (ratio_null g hR p v).mp hv v
  rw [propagate g _ ht _ x hp p, Tensor0SSpace.smul_apply, smul_eq_mul,
    metricTensorField_apply] at hh
  exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 3) (g.pos p v hv0)).ne' hh
-- END READER nullity

/-- Along every C² curve the transport isomorphism takes precisely the
Ricci-null vectors to the Ricci-null vectors. -/
-- BEGIN READER transport
theorem transport [NoncompactSpace M] {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hc : RiemannianMetricComplete g) (h : gradientRicciSoliton g f 1)
    (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x)
    (ht : ∀ x, totalNabla0SFun 2 (LeviCivita g) (ricciRatio g hR) x = 0)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {a b : ℝ} (hab : a < b) (v : TangentSpace I (γ a)) :
    ricciSharp g (γ b) (Riemannian.Variation.parallelTransportLinearEquivBetween
      g γ hγ hab v) = 0 ↔ ricciSharp g (γ a) v = 0 := by
  obtain ⟨S, _, he, hp⟩ := parallel_line g hR ht (nullity hc h hdim hsec hR ht)
  have hv := hp.parallelTransportBetween_mem_iff (v := v) hγ hab
  rw [he, he] at hv
  exact hv
-- END READER transport

omit [ConnectedSpace M] [SigmaCompactSpace M] in
/-- Evaluate the ratio in terms of either choice of unit axis. -/
-- BEGIN READER axis_formula
theorem axis_formula (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x)
    (x : M) (e : TangentSpace I x) (he : ricciSharp g x e = 0) (hu : g.inner x e e = 1)
    (v w : TangentSpace I x) :
    ricciRatio g hR x (vec2 v w) =
      (g.inner x v w - g.inner x v e * g.inner x e w) / 2 := by
  have hn := (mem_curvatureOperatorImageAnnihilatorAt_iff_ricciSharp_eq_zero g x
    (operator_nonnegative g hdim hsec x) e).mpr he
  have h := ricciTensor_eq_half_scalar_sub_of_unit_curvature_nullity hdim g x e hn hu v w
  unfold ricciRatio
  rw [tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply, smul_eq_mul]
  change (metricScalarAt g x)⁻¹ * metricRicciAt g x (vec2 v w) = _
  rw [metricRicciAt_apply_eq_ricciTensor, h]
  field_simp [(hR x).ne']
-- END READER axis_formula

/-- Parallel transport preserves the normalized Ricci pairing on arbitrary
vectors, including along loops on the quotient. -/
-- BEGIN READER tensor_transport
theorem tensor_transport [NoncompactSpace M] {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (hc : RiemannianMetricComplete g) (h : gradientRicciSoliton g f 1)
    (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x)
    (ht : ∀ x, totalNabla0SFun 2 (LeviCivita g) (ricciRatio g hR) x = 0)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {a b : ℝ} (hab : a < b) (v w : TangentSpace I (γ a)) :
    let P := Riemannian.Variation.parallelTransportLinearEquivBetween g γ hγ hab
    ricciRatio g hR (γ b) (vec2 (P v) (P w)) = ricciRatio g hR (γ a) (vec2 v w) := by
  have hK := nullity hc h hdim hsec hR ht (γ a)
  obtain ⟨u, hu, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (ricciSharp g (γ a)).ker ≠ ⊥ by
      intro hz
      rw [hz, finrank_bot] at hK
      exact Nat.zero_ne_one hK)
  let e := (Real.sqrt (g.inner (γ a) u u))⁻¹ • u
  have he : ricciSharp g (γ a) e = 0 := (ricciSharp g (γ a)).ker.smul_mem _ hu
  have hunit : g.inner (γ a) e e = 1 := by
    have hpos := g.pos (γ a) u hn
    have hp := Real.sqrt_pos_of_pos hpos
    dsimp only [e]
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
    nlinarith [Real.sq_sqrt hpos.le]
  have hm := Riemannian.Variation.parallelTransportLinearEquivBetween_inner g γ hγ hab
  have hp := (transport hc h hdim hsec hR ht γ hγ hab e).mpr he
  dsimp only
  rw [axis_formula g hdim hsec hR _ _ hp ((hm e e).trans hunit),
    axis_formula g hdim hsec hR _ _ he hunit, hm, hm, hm]
-- END READER tensor_transport

open Riemannian.Topology

variable [LocallyPathConnectedSpace M] [Riemannian.Topology.SemilocallySimplyConnectedSpace M]
  [Inhabited M]

omit [ConnectedSpace M] in
/-- Choose a sign on the universal cover. Its global unit field spans
the lifted line and has zero covariant derivative in every direction. -/
-- BEGIN READER lift_axis
theorem lift_axis (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle (I := I) (F := E) (V := TangentSpace I) (n := ∞))
    (hr : S.rank = 1) (hp : IsParallelSubmoduleFamily g S.fiber) :
    let k := liftedMetric g
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : UniversalCover M → Type _)⟯,
      (∀ x, (liftTangentSubbundle S).fiber x = ℝ ∙ X x) ∧
      (∀ x, k.inner x (X x) (X x) = 1) ∧
      ∀ x, ∀ v : TangentSpace I x, LeviCivita k X x v = 0 := by
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let L := liftTangentSubbundle S
  have hl : L.rank = 1 := hr
  have ht := liftTangentSubbundle_isParallel_of_rank_eq_one g S hr hp
  obtain ⟨X, hx, hu, hd⟩ :=
    Connection.ContMDiffVectorSubbundle.exists_global_parallel_unit_section_of_rank_eq_one
      (liftedMetric g) L hl ht
  refine ⟨X, ?_, hu, hd⟩
  intro x
  have hn : X x ≠ 0 := by
    intro hz
    have he := hu x
    rw [hz] at he
    simp at he
  have hf : Module.finrank ℝ (L.fiber x) = 1 := (L.finrank_fiber x).trans hl
  exact eq_span_singleton_of_mem_of_finrank_eq_one hf (hx x) hn
-- END READER lift_axis

end General

open Riemannian.Topology

section Surface

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (MorseModel 3) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

/-- On the universal cover the lifted Ricci kernel is the real factor of an
isometric product. The height is dual to a parallel unit field and is exactly
the second coordinate of this product. -/
-- BEGIN READER splitting
theorem splitting {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hc : RiemannianMetricComplete g) (h : gradientRicciSoliton g f 1)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x)
    (ht : ∀ x, totalNabla0SFun 2 (LeviCivita g) (ricciRatio g hR) x = 0) :
    let k := liftedMetric g
    ∃ (P : GlobalSurfaceProductSplitting g)
      (X : Cₛ^∞⟮I; MorseModel 3, (TangentSpace I : UniversalCover M → Type _)⟯)
      (s : C^∞⟮I, UniversalCover M; ℝ⟯),
      (∀ x, P.line.fiber x = (ricciSharp g (proj x)).ker) ∧
      (∀ x, P.line.fiber x = ℝ ∙ X x) ∧
      (∀ x, k.inner x (X x) (X x) = 1) ∧
      (∀ x, ∀ v : TangentSpace I x, LeviCivita k X x v = 0) ∧
      (∀ x, ∀ v : TangentSpace I x, mvfderiv (I := I) s x v = k.inner x (X x) v) ∧
      ∀ (y : P.N) (t : ℝ), s (P.F (y, t)) = t := by
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hdim : Module.finrank ℝ (MorseModel 3) = 3 := by simp [MorseModel]
  obtain ⟨S, hr, he, hp⟩ := parallel_line g hR ht (nullity hc h hdim hsec hR ht)
  let k := liftedMetric g
  obtain ⟨X, hx, hu, hd⟩ := lift_axis g S hr hp
  have hk := liftedMetric_complete g hc
  obtain ⟨s, hs, hds, _, hcs, hman, hσ, l, hl, F, hF, hdir, hcon, hsim, hiso⟩ :=
    exists_global_product_diffeomorph_with_potential_from_parallel_unit_section
      (m := 2) k hk X hu hd
  let _ := hcs
  let _ := hman
  let _ := hσ
  let P : GlobalSurfaceProductSplitting g := {
    N := LevelSetSpace s 0
    metricN := l
    connectedN := hcon
    simplyConnectedN := hsim
    completeN := hl
    F := F
    line := liftTangentSubbundle S
    line_rank := hr
    line_parallel := liftTangentSubbundle_isParallel_of_rank_eq_one g S hr hp
    line_compatibility := by
      intro y t
      rw [hdir y t 1, one_smul]
      exact hx _
    isometry := hiso
  }
  refine ⟨P, X, ⟨s, hs⟩, fun x => he (proj x), hx, hu, hd, hds, ?_⟩
  intro y t
  change s (F (y, t)) = t
  rw [hF, globalIntegralCurve_potential_eq_add k X _ s hs hds hu, y.property, zero_add]
-- END READER splitting

/-- Now the two-dimensional factor is complete, simply connected and
positively curved. Apply the surface result to the actual product. -/
-- BEGIN READER surface
theorem surface {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x)
    (ht : ∀ x, totalNabla0SFun 2 (LeviCivita g) (ricciRatio g hR) x = 0) :
    ∃ cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric
        roundThreeCylinderShrinkerPotential g f cover := by
  obtain ⟨P, _⟩ := splitting h.1 h.2.1 hsec hR ht
  let _ := P.topologyN
  let _ := P.chartedN
  let _ := P.manifoldN
  let _ := P.t2N
  let _ := P.sigmaN
  let _ := P.simplyConnectedN
  have hpos (y : P.N) : 0 < metricScalarAt P.metricN y := by
    have he := congrArg (fun q => metricScalarAt q (y, (0 : ℝ))) (P.pullbackMetric_eq_prod g)
    rw [metricScalarAt_prod_flat, DifferentialGeometry.CheegerGromovCompactness.metricScalar_cross,
      metricScalarAt_lifted] at he
    rw [← he]
    exact hR _
  have hpull : Diffeomorph.pullbackMetricCross (liftedMetric g) P.F =
      P.metricN.prod (euclideanMetric (E := ℝ)) := by
    simpa only [flatModelMetric] using P.pullbackMetric_eq_prod g
  obtain ⟨y⟩ := (inferInstance : Nonempty P.N)
  exact exists_roundThreeCylinder_solitonModelCovering_of_product_diffeomorph
    h P.completeN P.F hpull (by simp [MorseModel]) ⟨y, hpos y⟩
-- END READER surface

end Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]

/-- Apply the weighted parallelism theorem in Euclidean model coordinates.
Only the model vector space changes. -/
-- BEGIN READER direct_cover
theorem direct_cover {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x) :
    ∃ cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric
        roundThreeCylinderShrinkerPotential g f cover := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  let L : E ≃L[ℝ] MorseModel 3 :=
    (toEuclidean (E := E)).trans
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)).toContinuousLinearEquiv.trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)))
  let J := I.transContinuousLinearEquiv L
  let Phi : M ≃ₘ⟮I, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I M L
  let k : SmoothRiemannianMetric J M := g.transContinuousLinearEquiv L
  let u : C^∞⟮J, M; ℝ⟯ := f.comp Phi.symm.toContMDiffMap
  have hu : normalizedGradientRicciSoliton k u := by
    refine ⟨RiemannianMetricComplete.pullbackCross g Phi.symm h.1,
      gradientRicciSoliton_pullbackCross h.2.1 Phi.symm, ?_⟩
    intro x
    change metricScalarAt (g.transContinuousLinearEquiv L) x +
      normGradSqFun (g.transContinuousLinearEquiv L) f x = f x
    rw [metricScalarAt_transContinuousLinearEquiv,
      normGradSqFun_transContinuousLinearEquiv g L f x (f.contMDiff.mdifferentiableAt (by simp))]
    exact h.2.2 x
  have hRk (x : M) : 0 < metricScalarAt k x := by
    dsimp only [k]
    rw [metricScalarAt_transContinuousLinearEquiv]
    exact hR x
  have hs (x : M) (v w : TangentSpace J x) : 0 ≤ metricRm04StandardAt k x v w w v := by
    change 0 ≤ metricRm04StandardAt (Diffeomorph.pullbackMetricCross g Phi.symm) x v w w v
    rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric, metricRm04StandardAt_localPullMetric]
    exact hsec _ _ _
  have ht := parallel_ratio hu (by simp [MorseModel]) hs hRk
  obtain ⟨cover, hcover⟩ := surface hu hs hRk ht
  refine ⟨cover, hcover.1, h, ?_, hcover.2.2.2.1, hcover.2.2.2.2.1, ?_, ?_⟩
  · change IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) I ∞ ((Phi.symm : M → M) ∘ cover)
    exact isLocalDiffeomorph_comp Phi.symm.isLocalDiffeomorph hcover.2.2.1
  · intro x v w
    have hm := solitonModelCovering_metric hcover x v w
    rw [show k = g.transContinuousLinearEquiv L from rfl,
      SmoothRiemannianMetric.transContinuousLinearEquiv_inner] at hm
    have hchain := mfderiv_comp x
      (Phi.symm.contMDiff.mdifferentiableAt (by simp))
      ((solitonModelCovering_contMDiff hcover).mdifferentiableAt (by simp))
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I cover x =
      (mfderiv J I id (cover x)).comp (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) J cover x) at hchain
    rw [DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv] at hchain
    rw [hchain]
    exact hm
  · intro x
    exact solitonModelCovering_potential hcover x
-- END READER direct_cover

/-- Oriented cylinder rigidity, including the metric and the shifted potential
on both possible quotients. The input potential has arbitrary additive constant. -/
-- BEGIN READER direct_rigidity
theorem direct_rigidity
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hc : RiemannianMetricComplete g) (h : gradientRicciSoliton g f 1)
    (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v)
    (hR : ∀ x : M, 0 < metricScalarAt g x)
    (hΩ : ∃ Ω : DifferentialForm I M 3, ∀ x, Ω x ≠ 0) :
    ∃ C : ℝ,
      let F := f + ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ)) (M := M) (n := ∞) C
      normalizedGradientRicciSoliton g F ∧
      ∃ cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M,
        solitonModelCovering roundThreeCylinderShrinkerMetric
          roundThreeCylinderShrinkerPotential g F cover ∧
        ((coveringDeckGroup cover = ⊥ ∧
          ∃ e : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) ≃ₘ⟮
              (𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ M,
            (∀ x, e x = cover x) ∧
            Diffeomorph.pullbackMetricCross g e = roundThreeCylinderShrinkerMetric ∧
            ∀ x, F (e x) = 1 + x.2 ^ 2 / 4) ∨
        (coveringDeckGroup cover = cylinderDiagonalGroup ∧
          ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, I⟯ M,
            (∀ x, e (cylinderDiagonalQuotientDiffeomorph
              (cylinderDiagonalQuotientMap x)) = cover x) ∧
            Diffeomorph.pullbackMetricCross g
              (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
            ∀ x, F (e (cylinderDiagonalQuotientDiffeomorph x)) =
              cylinderDiagonalQuotientPotential x)) := by
  obtain ⟨C, hC⟩ := gradientRicciSoliton_hamilton_constant h
  let F := f + ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ)) (M := M) (n := ∞) C
  have hn : normalizedGradientRicciSoliton g F := by
    refine ⟨hc, gradientRicciSoliton_add_const h C, ?_⟩
    intro x
    have he : normGradSqFun g ((f : M → ℝ) + (fun _ : M => C)) x =
        normGradSqFun g f x := by
      simp only [normGradSqFun_def]
      rw [Operator.gradFun_add g ((f.contMDiff x).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := C)), Operator.gradFun_const]
      simp
    change metricScalarAt g x + normGradSqFun g ((f : M → ℝ) + (fun _ : M => C)) x = f x + C
    rw [he]
    have hx := hC x
    change metricScalarAt g x + normGradSqFun g f x - 1 * f x = C at hx
    linarith
  obtain ⟨cover, hπ⟩ := direct_cover hn hdim hsec hR
  refine ⟨C, hn, cover, hπ, ?_⟩
  exact
   solitonModelCovering_roundThreeCylinder_target_isometry_dichotomy_of_exists_nonvanishing_top_form
      hπ hΩ
-- END READER direct_rigidity

end RicciFlow.Geometry.CylinderSplitting
