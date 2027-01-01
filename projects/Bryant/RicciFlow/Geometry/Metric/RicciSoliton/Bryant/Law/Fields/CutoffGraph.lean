/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CutoffEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.LinearGraph
import Mathlib.MeasureTheory.Function.Holder

/-! # Multiplication by a compact cutoff on the weighted first Sobolev space

A common measurable orthonormal frame turns the Leibniz correction into the
outer product of the gradient of the cutoff with the value of the section.
Hölder multiplication from `L∞ × L²` to `L²` then extends the cutoff to the
closed graph of the covariant derivative.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

/-- Outer product in orthonormal components, with the derivative slot first. -/
def euclideanOuter {ι : Type*} [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (ι × ι) := by
  let B (a b : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι × ι) :=
    WithLp.toLp 2 (fun ij => a ij.1 * b ij.2)
  have h : IsBilinearMap ℝ B := by
    constructor
    · intro x y z; ext i; exact add_mul (x i.1) (y i.1) (z i.2)
    · intro r x y; ext i; exact mul_assoc r (x i.1) (y i.2)
    · intro x y z; ext i; exact mul_add (x i.1) (y i.2) (z i.2)
    · intro r x y; ext i; exact mul_left_comm (x i.1) r (y i.2)
  exact h.toContinuousBilinearMap

theorem euclideanOuter_norm_sq {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℝ ι) :
    ‖euclideanOuter a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (a i * b j)^2 = _
  ring

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "V₄" => EuclideanSpace ℝ ι
local notation "D₄" => EuclideanSpace ℝ (ι × ι)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (F : MeasurableTangentFrame g) (χ : C^∞⟮I₄, M; ℝ⟯) (hχ : HasCompactSupport χ)

include hχ in
private theorem cutoffGrad_memLp :
    MemLp (fun x => F.coords x (gradFun g χ x)) ⊤ μ := by
  have hG := hasCompactSupport_grad_g g χ hχ
  let q := vectorPairing g (gradG g χ) (gradG g χ)
  have hqc : HasCompactSupport (fun x => Real.sqrt (q x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hG
    intro x hx
    by_contra hn
    have hz := image_eq_zero_of_notMem_tsupport hn
    exact hx (by
      change Real.sqrt (g.inner x (gradG g χ x) (gradG g χ x)) = 0
      rw [hz]
      change Real.sqrt (g.inner x (0 : TangentSpace I₄ x) (0 : TangentSpace I₄ x)) = 0
      rw [(g.inner x 0).map_zero, Real.sqrt_zero])
  have hq := q.contMDiff.continuous.sqrt.memLp_top_of_hasCompactSupport hqc μ
  apply hq.mono' (F.measurable_coords (gradG g χ)).aestronglyMeasurable
  exact .of_forall fun x => by
    change ‖F.coords x (gradFun g χ x)‖ ≤ Real.sqrt (g.inner x (gradFun g χ x) (gradFun g χ x))
    rw [← F.coords_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The gradient of a smooth compactly supported cutoff as bounded measurable coordinates. -/
def cutoffGradientLinfty : Lp V₄ ⊤ μ := (cutoffGrad_memLp F χ hχ).toLp _

/-- Scalar cutoff multiplication on square-integrable functions. -/
def cutoffL2 {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] :
    Lp D 2 μ →L[ℝ] Lp D 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] D →L[ℝ] D).holderL μ ⊤ 2 2
    ((χ.contMDiff.continuous.memLp_top_of_hasCompactSupport hχ μ).toLp _)

/-- The part of the localized derivative in which the derivative falls on the cutoff. -/
def cutoffGradientL2 : Lp V₄ 2 μ →L[ℝ] Lp D₄ 2 μ :=
  euclideanOuter.holderL μ ⊤ 2 2 (cutoffGradientLinfty F χ hχ)

theorem cutoffL2_apply {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (v : Lp D 2 μ) : cutoffL2 χ hχ v =ᵐ[μ] fun x => χ x • v x := by
  have h := χ.contMDiff.continuous.memLp_top_of_hasCompactSupport hχ μ
  let B : ℝ →L[ℝ] D →L[ℝ] D := ContinuousLinearMap.lsmul ℝ ℝ
  filter_upwards [B.coeFn_holder (r := 2) (h.toLp _) v, h.coeFn_toLp] with x hx he
  exact hx.trans (by change h.toLp _ x • v x = χ x • v x; rw [he])

theorem cutoffGradientL2_apply (v : Lp V₄ 2 μ) :
    cutoffGradientL2 F χ hχ v =ᵐ[μ] fun x => euclideanOuter (F.coords x (gradFun g χ x)) (v x) := by
  have h := cutoffGrad_memLp F χ hχ
  filter_upwards [euclideanOuter.coeFn_holder (r := 2) (h.toLp _) v, h.coeFn_toLp] with x hx he
  exact hx.trans (by rw [he])

local notation "G" => Lp V₄ 2 μ × Lp D₄ 2 μ

/-- The value and Leibniz derivative of a localized weak section. -/
def cutGraph (Z : G) : G :=
  (cutoffL2 χ hχ Z.1, cutoffL2 χ hχ Z.2 + cutoffGradientL2 F χ hχ Z.1)

theorem cutGraph_continuous : Continuous (cutGraph F χ hχ) :=
  ((cutoffL2 χ hχ).continuous.comp continuous_fst).prodMk
    (((cutoffL2 χ hχ).continuous.comp continuous_snd).add
      ((cutoffGradientL2 F χ hχ).continuous.comp continuous_fst))

end BryantBlueprint
