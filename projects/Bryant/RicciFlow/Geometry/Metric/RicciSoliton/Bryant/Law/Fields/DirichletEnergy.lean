/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.WeightedCoercivity
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology

/-! # The weighted zero Dirichlet energy of a tangent section

The Hilbert–Schmidt energy uses the Levi-Civita covariant derivative and the
given metric on both tangent slots. Smoothness follows by computing the trace
in one smooth local orthonormal frame. Hamilton's bound on the drift vector
and the directional Poincaré inequality give a uniform spectral gap.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- The trace pairing of first covariant derivatives is smooth in the base point. -/
theorem vectorDerivativePairing_contMDiff (g : SmoothRiemannianMetric I₄ M) (V W : Vec) :
    ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ (vectorDerivativePairing g V W) := by
  intro x
  let E (i : Fin (Module.finrank ℝ (Euc 4))) : Vec :=
    ⟨smoothOrthoFrame g x i, smoothOrthoFrame_isSmooth g x i⟩
  let u (i : Fin (Module.finrank ℝ (Euc 4))) :=
    vectorPairing g (smoothNablaAlong g (E i) V) (smoothNablaAlong g (E i) W)
  have hs : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i, u i y) :=
    ContMDiff.sum (fun i _ => (u i).contMDiff)
  apply (hs x).congr_of_eventuallyEq
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I₄) x] with y hy
  let L := (g.inner y).bilinearComp ((LeviCivita g) V y) ((LeviCivita g) W y)
  exact (orthonormal_basis_bilin_trace g y L _ (smoothOrthoFrame_orthonormal_at_center g y)).trans
    (orthonormal_basis_bilin_trace g y L _ (smoothOrthoFrame_orthonormal g x hy)).symm

omit [SigmaCompactSpace M] [T3Space M] in
/-- The size of the derivative in direction `v` is bounded by its true Hilbert–Schmidt
norm times the length of `v`. -/
theorem covariantDerivative_direction_le (g : SmoothRiemannianMetric I₄ M) (V : Vec)
    (x : M) (v : TangentSpace I₄ x) :
    g.inner x ((LeviCivita g) V x v) ((LeviCivita g) V x v) ≤
      g.inner x v v * vectorDerivativePairing g V V x := by
  classical
  let D := (tangentMetricData g x).metric
  obtain ⟨T, hT⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := Euc 4)) (by rfl)
  have hn (z : TangentSpace I₄ x) : g.inner x z z = ‖T z‖ ^ 2 := by
    rw [← (tangentMetricData g x).inner_eq, ← hT, MetricFiberData.ofInnerProductSpace_inner,
      real_inner_self_eq_norm_sq]
  let F := fun i => smoothOrthoFrame g x i x
  let c := fun i => g.inner x (F i) v
  let A := (LeviCivita g) V x
  have hF := smoothOrthoFrame_orthonormal_at_center g x
  have hdecomp : v = ∑ i, c i • F i :=
    Riemannian.expand_orthonormal g x (by rw [Fintype.card_fin]; rfl) F hF v
  have hcv : g.inner x v v = ∑ i, c i ^ 2 := by
    exact (congrArg (fun z => g.inner x z z) hdecomp).trans
      (Riemannian.inner_sum_orthonormal g x F hF c)
  have he : vectorDerivativePairing g V V x = ∑ i, ‖T (A (F i))‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => hn _
  have ht : T (A v) = ∑ i, c i • T (A (F i)) := by
    conv_lhs => rw [hdecomp, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |c i|) (fun i => ‖T (A (F i))‖)
  simp only [sq_abs] at hcs
  rw [hn, hcv, he]
  refine le_trans ?_ hcs
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (norm_nonneg _))).mpr
  rw [show (LeviCivita g) V x v = A v from rfl, ht]
  simpa only [norm_smul, Real.norm_eq_abs] using
    norm_sum_le Finset.univ (fun i => c i • T (A (F i)))

/-- Friedrichs inequality with constant four for the weighted compactly supported
Dirichlet energy. This estimate is independent of the support and the sublevel. -/
theorem PositiveSolitonChart.weighted_vector_poincare (h : PositiveSolitonChart g f)
    (V : Vec) (hV : HasCompactSupport V) :
    ∫ x, Real.exp (f x) * g.inner x (V x) (V x) ∂(riemannianVolumeMeasure I₄ M g) ≤
      4 * ∫ x, Real.exp (f x) * vectorDerivativePairing g V V x
        ∂(riemannianVolumeMeasure I₄ M g) := by
  let μ := riemannianVolumeMeasure I₄ M g
  let D := smoothNablaAlong g (gradG g f) V
  let e := fun x => Real.exp (f x)
  let q := fun x : M => e x * vectorPairing g D D x
  let E := fun x : M => e x * vectorDerivativePairing g V V x
  have he : Continuous e := Real.continuous_exp.comp f.contMDiff.continuous
  have hzero (x : M) (hx : x ∉ tsupport V) : (LeviCivita g) V x = 0 := by
    have hlocal : ∀ᶠ y in 𝓝 x, V y = (0 : TangentSpace I₄ y) :=
      Filter.eventually_of_mem ((isClosed_tsupport V).isOpen_compl.mem_nhds hx)
        fun _ hy => image_eq_zero_of_notMem_tsupport hy
    exact ((LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq V.mdifferentiableAt
      ((0 : Vec).mdifferentiableAt (x := x)) Filter.univ_mem hlocal).trans
      (congrFun (LeviCivita g).zero x)
  have hqI : Integrable q μ := by
    apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (he.mul (vectorPairing g D D).contMDiff.continuous)
    apply HasCompactSupport.of_support_subset_isCompact hV
    intro x hx
    by_contra hn
    exact hx (by simp [D, vectorPairing, smoothNablaAlong, covApply_apply, hzero x hn])
  have hEI : Integrable E μ := by
    apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (he.mul (vectorDerivativePairing_contMDiff g V V).continuous)
    apply HasCompactSupport.of_support_subset_isCompact hV
    intro x hx
    by_contra hn
    exact hx (by simp [vectorDerivativePairing, hzero x hn])
  apply (h.weighted_directional_poincare V hV).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono hqI hEI
  intro x
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hgrad : g.inner x (gradFun g f x) (gradFun g f x) ≤ 1 := by
    linarith [h.hamilton x, (h.scalar_pos x)]
  exact (covariantDerivative_direction_le g V x (gradFun g f x)).trans
    (mul_le_of_le_one_left (Finset.sum_nonneg (fun i _ => metric_inner_self_nonneg g x _)) hgrad)

/-- The normalized complete soliton specialization. -/
theorem NormalizedSmoothSoliton.weighted_vector_poincare (h : NormalizedSmoothSoliton g f)
    (V : Vec) (hV : HasCompactSupport V) :
    ∫ x, Real.exp (f x) * g.inner x (V x) (V x) ∂(riemannianVolumeMeasure I₄ M g) ≤
      4 * ∫ x, Real.exp (f x) * vectorDerivativePairing g V V x
        ∂(riemannianVolumeMeasure I₄ M g) :=
  h.toChart.weighted_vector_poincare V hV

end BryantBlueprint
