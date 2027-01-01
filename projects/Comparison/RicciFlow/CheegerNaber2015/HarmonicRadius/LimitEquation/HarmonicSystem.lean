/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.LimitEquation.Bochner
import RicciFlow.CheegerNaber2015.HarmonicRadius.LimitEquation.WeakFlux

/-! # The limit gauge and the quasilinear inverse-metric equation -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Geometry.Operator Tensor0SBundle
open Tensor.Coordinates

variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
    {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)}
    {σ : ℕ → ℕ} {G : C(coordinateBall n r, MetricCoefficients n)}

local notation "E" => Coordinates n
local notation "I" => ModelIndex n

theorem IsHolderChartLimit.continuousOn_connection (H : IsHolderChartLimit h σ G) (i j k : I) :
    ContinuousOn (limitConnection G i j k) (ball 0 r) := by
  have hD a b d : ContinuousOn (partialDeriv d (limitEntry G a b)) (ball 0 r) :=
    ((H.contDiff a b).fderiv_of_isOpen (m := 0) isOpen_ball (by simp)).continuousOn.clm_apply
      continuousOn_const
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun l _ =>
    (H.contDiff_inverse k l).continuousOn.mul (((hD l j i).add (hD l i j)).sub (hD i j l)))

theorem IsHolderChartLimit.joint_inverseBochnerSource (H : IsHolderChartLimit h σ G) {x : E}
    (hx : x ∈ ball 0 r) (i j : I) :
    Tendsto (fun p : ℕ × E => inverseBochnerSource
      (fun a b => parameterScalar ((h (σ p.1)).chart.inverseEntry a b))
      (h (σ p.1)).chart.parameterConnection i j p.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (inverseBochnerSource (limitInverseEntry G) (limitConnection G) i j x)) :=
  (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    (H.joint_partial_inverse hx a a b).mul (H.joint_partial_inverse hx b i j)).add
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ =>
          (((H.joint_inverse hx a c).mul (H.joint_inverse hx b d)).mul
            (H.joint_connection hx a b i)).mul (H.joint_connection hx c d j)))

theorem IsHolderChartLimit.continuousOn_inverseBochnerSource (H : IsHolderChartLimit h σ G)
    (i j : I) : ContinuousOn (inverseBochnerSource (limitInverseEntry G) (limitConnection G) i j)
      (ball 0 r) := by
  have hD a b d : ContinuousOn (partialDeriv d (limitInverseEntry G a b)) (ball 0 r) :=
    ((H.contDiff_inverse a b).fderiv_of_isOpen (m := 0) isOpen_ball
      (by simp)).continuousOn.clm_apply continuousOn_const
  exact (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
    (hD a b a).mul (hD i j b)).add (continuousOn_const.mul
      (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
        continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun d _ =>
          ((((H.contDiff_inverse a c).continuousOn.mul (H.contDiff_inverse b d).continuousOn).mul
            (H.continuousOn_connection a b i)).mul (H.continuousOn_connection c d j))))

variable [∀ i, SigmaCompactSpace (M i)]

theorem IsChart.contracted_parameterConnection {P : Type*} [TopologicalSpace P]
    [ChartedSpace (Coordinates n) P] [IsManifold (𝓡 n) ∞ P] [T2Space P] [SigmaCompactSpace P]
    {g' : SmoothRiemannianMetric (𝓡 n) P} {o' : P} {φ' : OpenPartialHomeomorph (Coordinates n) P}
    (C : IsChart g' o' r φ') (z : coordinateBall n r) (k : I) :
    ∑ i, ∑ j, parameterScalar (C.inverseEntry i j) (z : E) *
      C.parameterConnection i j k (z : E) = 0 := by
  apply Eq.trans _ (C.contracted_christoffel_eq_zero z k)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [parameterScalar_apply, C.chartChristoffel_eqOn z i j k z.property]

theorem IsHolderChartLimit.contracted_connection (H : IsHolderChartLimit h σ G) {x : E}
    (hx : x ∈ ball 0 r) (k : I) :
    ∑ a, ∑ b, limitInverseEntry G a b x * limitConnection G a b k x = 0 := by
  let f (p : ℕ × E) := ∑ a, ∑ b,
    parameterScalar ((h (σ p.1)).chart.inverseEntry a b) p.2 *
      (h (σ p.1)).chart.parameterConnection a b k p.2
  have ht : Tendsto f (atTop ×ˢ 𝓝 x)
      (𝓝 (∑ a, ∑ b, limitInverseEntry G a b x * limitConnection G a b k x)) :=
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      (H.joint_inverse hx a b).mul (H.joint_connection hx a b k)
  have hf : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x, f p = 0 := by
    filter_upwards [tendsto_snd.eventually (isOpen_ball.mem_nhds hx)] with p hp
    exact (h (σ p.1)).chart.contracted_parameterConnection ⟨p.2, hp⟩ k
  exact tendsto_nhds_unique ht ((tendsto_congr' hf).mpr tendsto_const_nhds)

variable [NeZero (Module.finrank ℝ (Coordinates n))]

theorem IsHolderChartLimit.inverseEquation (H : IsHolderChartLimit h σ G)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g (σ s)) (φ (σ s) z) 2 (metricRicciAt (g (σ s)) (φ (σ s) z))) ≤ e s)
    (i j : I) : HasCoordinateDivergence (ball 0 r)
      (coordinateFlux (limitInverseEntry G) (limitInverseEntry G i j))
      (inverseBochnerSource (limitInverseEntry G) (limitConnection G) i j) := by
  let A s a b := parameterScalar ((h (σ s)).chart.inverseEntry a b)
  let Y s := coordinateFlux (A s) (A s i j)
  let B s := inverseBochnerSource (A s) (h (σ s)).chart.parameterConnection i j
  let Q := limitInverseEntry G
  have hA s a b := contDiffOn_parameterScalar ((h (σ s)).chart.contMDiff_inverseEntry a b)
  have hY s k : ContDiffOn ℝ ∞ (Y s k) (ball 0 r) :=
    contDiffOn_coordinateFlux isOpen_ball (hA s) (hA s i j) k
  refine HasCoordinateDivergence.of_joint_limit isOpen_ball
    (fun s => hasCoordinateDivergence_of_contDiffOn isOpen_ball (hY s))
    (fun s k => (hY s k).continuousOn)
    (fun s => (contDiffOn_coordinateDiv isOpen_ball (hY s)).continuousOn) ?_
    (H.continuousOn_inverseBochnerSource i j) ?_ ?_
  · intro k
    exact continuousOn_finsetSum _ fun l _ => (H.contDiff_inverse k l).continuousOn.mul
      (((H.contDiff_inverse i j).fderiv_of_isOpen (m := 0) isOpen_ball
        (by simp)).continuousOn.clm_apply
        continuousOn_const)
  · intro x hx k
    exact tendsto_finsetSum _ fun l _ =>
      (H.joint_inverse hx k l).mul (H.joint_partial_inverse hx l i j)
  · intro x hx
    let L' := (atTop : Filter ℕ) ×ˢ 𝓝 x
    have herr : Tendsto (fun p : ℕ × E => coordinateDiv (Y p.1) p.2 - B p.1 p.2) L' (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (g := fun p : ℕ × E => (2 * e p.1) * coordinateInverseBound n m)
      · filter_upwards [tendsto_snd.eventually (isOpen_ball.mem_nhds hx)] with p hp
        exact (h (σ p.1)).chart.abs_inverseBochner_error (h (σ p.1)).ellipticity
          ⟨p.2, hp⟩ (hR p.1 _) i j
      · have he' : Tendsto (fun p : ℕ × E => e p.1) L' (𝓝 0) := he.comp
          (tendsto_fst : Tendsto (Prod.fst : ℕ × E → ℕ) L' atTop)
        simpa only [mul_zero, zero_mul] using
          (he'.const_mul 2).mul_const (coordinateInverseBound n m)
    have hh := herr.add (H.joint_inverseBochnerSource hx i j)
    simpa only [B, A, L', sub_add_cancel, zero_add] using hh

end DifferentialGeometry.HarmonicRadius
