/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.Ray
import RicciFlow.Geometry.Operator.EuclideanHessianConnection
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.LocalExtension
import DifferentialGeometry.Geometry.Metric.Euclidean.Construction
import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Metric

/-! # Cartesian Gram field and quantitative connection estimate on a transported end

The pullback has a smooth local extension near each exterior point. Koszul's formula
bounds the true Christoffel term using only a lower metric bound and the first Gram jet.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Continuous bilinear form in the fixed Cartesian potential chart. -/
def gram (x : Euc 4) : Euc 4 →L[ℝ] Euc 4 →L[ℝ] ℝ :=
  (g.inner (C.chart x)).bilinearComp (mfderiv I₄ I₄ C.chart x) (mfderiv I₄ I₄ C.chart x)

@[simp] theorem gram_apply (x v w : Euc 4) : C.gram x v w = chartForm g C.chart x v w := rfl

/-- A genuine smooth Riemannian metric on the model realizes the given chart as a metric
pullback on a neighborhood of the specified point. -/
theorem exists_metric_germ [T2Space M] {x : Euc 4} (hx : x ∈ C.chart.source) :
    ∃ h : SmoothRiemannianMetric I₄ (Euc 4),
      (fun y : Euc 4 => tangentBilinearFormToModel y (h.inner y)) =ᶠ[𝓝 x] C.gram := by
  obtain ⟨h, U, hxU, _, hh⟩ := exists_model_metric_eq_pullback_on_nhds g C.chart hx
  refine ⟨h, ?_⟩
  filter_upwards [U.isOpen.mem_nhds hxU] with y hy
  ext v w
  exact hh y hy v w

/-- Smoothness of the true pulled-back bilinear form throughout the open exterior. -/
theorem gram_smooth [T2Space M] : ContDiffOn ℝ ∞ C.gram C.chart.source := by
  intro x hx
  obtain ⟨h, hh⟩ := C.exists_metric_germ hx
  have hc := (contDiff_metric_inner h).contDiffAt (x := x)
  exact (hc.congr_of_eventuallyEq hh.symm).contDiffWithinAt

/-- At a chart point the local Levi-Civita connection has its Euclidean Koszul covector. -/
theorem koszul_of_germ [T2Space M] {x : Euc 4} (hx : x ∈ C.chart.source)
    (h : SmoothRiemannianMetric I₄ (Euc 4))
    (hh : (fun y : Euc 4 => tangentBilinearFormToModel y (h.inner y)) =ᶠ[𝓝 x] C.gram)
    (v w z : Euc 4) :
    C.gram x ((LeviCivita h) (fun _ : Euc 4 => w) x v) z =
      MetricKoszul.koszulCov (fderiv ℝ C.gram x) v w z := by
  have hd := (C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  exact DFunLike.congr_fun (const_flat_eq_nhds h C.gram hh hd v w) z

local instance : NormedAddCommGroup (Euc 4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedSpace ℝ (Euc 4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

local instance : NormedAddCommGroup (Euc 4 →L[ℝ] Euc 4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedSpace ℝ (Euc 4 →L[ℝ] Euc 4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance : NormedAddCommGroup (Euc 4 →L[ℝ] Euc 4 →L[ℝ] Euc 4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Operator norm of the first Cartesian derivative of the metric Gram field. -/
def gramDerivativeNorm (x : Euc 4) := ‖fderiv ℝ C.gram x‖

theorem gramDerivativeNorm_nonneg (x : Euc 4) : 0 ≤ C.gramDerivativeNorm x := norm_nonneg _

/-- The Euclidean norm of the actual connection term is controlled by the inverse
ellipticity and first derivative of the pullback metric, pointwise. -/
theorem connection_bound [T2Space M] {x : Euc 4} (hx : x ∈ C.chart.source)
    (h : SmoothRiemannianMetric I₄ (Euc 4))
    (hh : (fun y : Euc 4 => tangentBilinearFormToModel y (h.inner y)) =ᶠ[𝓝 x] C.gram)
    {J : ℝ} (hJ : 0 ≤ J) (hco : ∀ z : Euc 4, ‖z‖ ^ 2 ≤ J * C.gram x z z)
    (v w : Euc 4) :
    ‖(LeviCivita h) (fun _ : Euc 4 => w) x v‖ ≤
      J * (3 / 2 * C.gramDerivativeNorm x * ‖v‖ * ‖w‖) := by
  unfold gramDerivativeNorm
  let Γ : Euc 4 := (LeviCivita h) (fun _ : Euc 4 => w) x v
  let D := fderiv ℝ C.gram x
  let K := MetricKoszul.koszulCov D v w
  have hK : ‖K‖ ≤ 3 / 2 * ‖D‖ * ‖v‖ * ‖w‖ := by
    apply MetricKoszul.koszul_cov_norm_le D (norm_nonneg _)
    intro a b c
    exact ((D a).le_opNorm₂ b c).trans (by gcongr; exact D.le_opNorm a)
  have hΓ : ‖Γ‖ ^ 2 ≤ J * (‖K‖ * ‖Γ‖) := by
    apply (hco Γ).trans
    apply mul_le_mul_of_nonneg_left _ hJ
    have he : C.gram x Γ Γ = K Γ := C.koszul_of_germ hx h hh v w Γ
    rw [he]
    exact (le_abs_self _).trans (K.le_opNorm Γ)
  change ‖Γ‖ ≤ _
  rcases eq_or_ne Γ 0 with hzero | hne
  · rw [hzero, norm_zero]
    positivity
  · have hpos := norm_pos_iff.mpr hne
    rw [sq, ← mul_assoc, mul_le_mul_iff_left₀ hpos] at hΓ
    exact hΓ.trans (mul_le_mul_of_nonneg_left hK hJ)

end BryantBlueprint.NormalEndChart
