/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartFourthEnergy
import RicciFlow.Analysis.Manifold.ChartGradientBound
import RicciFlow.Analysis.Sobolev.LocalFourthEnergyMorrey
import DifferentialGeometry.Geometry.Measure.PartialDiffeomorphComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Local chart energy and physical two-dimensional oscillation

The lower metric bound transports the actual measure, and the upper metric
bound transports the actual derivative. No chart-energy or oscillation
estimate is supplied as a geometric hypothesis.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Manifold

section Weighted
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- In dimension two, the lower chart-metric bound transports arbitrary
nonnegative weights with factor `Q`. The pointwise weight comparison and
exact change of variables suffice, without measurability of either weight. -/
theorem lintegral_le_of_diffeomorph_metric_lower
    (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (φ : M ≃ₘ⟮I, J⟯ N) {Q : ℝ} (hQ : 0 < Q)
    (hlower : ∀ x v, g.inner x v v ≤ Q *
      h.inner (φ x) (mfderiv I J φ x v) (mfderiv I J φ x v))
    {a : M → ℝ≥0∞} {b : N → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ (∞ : ℝ≥0∞))
    (hpoint : ∀ x, a x ≤ C * b (φ x)) :
    (∫⁻ x, a x ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
      (C * ENNReal.ofReal Q) * ∫⁻ y, b y
        ∂riemannianVolumeMeasure (I := J) (M := N) h := by
  let q := Diffeomorph.pullbackMetricCross h φ
  have hm := volumeMeasure_restrict_le q g hQ MeasurableSet.univ
    (fun x _ v => by
      simpa only [q, Diffeomorph.pullbackMetricCross_inner] using hlower x v)
  simp only [Measure.restrict_univ, hdim, Real.sqrt_sq hQ.le] at hm
  calc
    _ ≤ ∫⁻ x, C * b (φ x) ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      lintegral_mono hpoint
    _ ≤ ∫⁻ x, C * b (φ x)
        ∂(ENNReal.ofReal Q • riemannianVolumeMeasure (I := I) (M := M) q) :=
      lintegral_mono' hm (fun _ => le_rfl)
    _ = _ := by
      have hφ : MeasurableEmbedding (φ.symm : N → M) :=
        φ.symm.toHomeomorph.measurableEmbedding
      rw [lintegral_smul_measure, lintegral_const_mul' _ _ hC,
        riemannianVolumeMeasure_pullback_cross h φ, hφ.lintegral_map]
      simp only [φ.apply_symm_apply, smul_eq_mul]
      ring
end Weighted

section Chart
variable {E H N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance {X : Type*} [TopologicalSpace X] (U : TopologicalSpace.Opens X) :
    MeasurableSpace U := borel U
private local instance {X : Type*} [TopologicalSpace X] (U : TopologicalSpace.Opens X) :
    BorelSpace U := ⟨rfl⟩

/-- Actual fourth derivative energy on the physical chart ball is controlled
by the actual intrinsic fourth-gradient energy on its doubled image. -/
private theorem fourth_derivative_energy_le_of_partial_chart_metric_bounds_borel
    [mEucl : MeasurableSpace (EuclideanSpace ℝ (Fin 2))]
    [BorelSpace (EuclideanSpace ℝ (Fin 2))]
    (g : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J
      (EuclideanSpace ℝ (Fin 2)) N ∞)
    {u : N → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.ball c (2 * r) ⊆ Φ.source)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q)
    (hlower : ∀ z ∈ Metric.ball c (2 * r), ∀ v,
      ‖v‖ ^ 2 ≤ Q * g.inner (Φ z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v))
    (hupper : ∀ z ∈ Metric.ball c (2 * r), ∀ v,
      g.inner (Φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v) ≤ P * ‖v‖ ^ 2) :
    (∫⁻ z in Metric.ball c r, ENNReal.ofReal (‖fderiv ℝ (u ∘ Φ) z‖ ^ 4)) ≤
      ENNReal.ofReal (P ^ 2 * Q) *
        ∫⁻ y in Φ '' Metric.ball c (2 * r), ENNReal.ofReal (normGradSqFun g u y ^ 2)
          ∂riemannianVolumeMeasure (I := J) (M := N) g := by
  borelize (EuclideanSpace ℝ (Fin 2))
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball c (2 * r), Metric.isOpen_ball⟩
  let V : TopologicalSpace.Opens N := ⟨Φ '' (U : Set _), image_opens_isOpen Φ hsource⟩
  let _ : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U.isOpen)
  let _ : SigmaCompactSpace V :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen J V.isOpen)
  let e : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), J⟯ V :=
    PartialDiffeomorph.toOpensDiffeo Φ hsource
  let flat := euclideanMetric (E := EuclideanSpace ℝ (Fin 2))
  let a : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (‖fderiv ℝ (u ∘ Φ) z‖ ^ 4)
  let b : N → ℝ≥0∞ := fun y => ENNReal.ofReal (normGradSqFun g u y ^ 2)
  have hlo (z : U) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z) :
      (flat.restrictOpen U).inner z v v ≤ Q *
        (g.restrictOpen V).inner (e z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e z v) := by
    rw [PartialDiffeomorph.mfderiv_toOpensDiffeo]
    change @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ v v ≤
      Q * g.inner (Φ (z : EuclideanSpace ℝ (Fin 2)))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ (z : EuclideanSpace ℝ (Fin 2)) v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ (z : EuclideanSpace ℝ (Fin 2)) v)
    have hv : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ v v = ‖v‖ ^ 2 :=
      @real_inner_self_eq_norm_sq (EuclideanSpace ℝ (Fin 2)) _ _ v
    exact hv.trans_le (hlower z z.2 v)
  have hpoint (z : U) : a z ≤ ENNReal.ofReal (P ^ 2) * b (e z) := by
    have hs := Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hsource z.2))
    have hb := norm_fderiv_comp_sq_le_of_chart_metric_upper g
      (hs.mdifferentiableAt (by simp)) (hu.mdifferentiable (by simp) (Φ z)) hP
      (by intro v; exact hupper z z.2 _)
    have hsq := (sq_le_sq₀ (sq_nonneg _) (mul_nonneg hP
      (metric_inner_self_nonneg g (Φ z) _))).mpr hb
    change (‖fderiv ℝ (u ∘ Φ) (z : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ^ 2 ≤
      (P * normGradSqFun g u (Φ (z : EuclideanSpace ℝ (Fin 2)))) ^ 2 at hsq
    change ENNReal.ofReal (‖fderiv ℝ (u ∘ Φ) z‖ ^ 4) ≤ _
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change ‖fderiv ℝ (u ∘ Φ) (z : EuclideanSpace ℝ (Fin 2))‖ ^ 4 ≤
      P ^ 2 * normGradSqFun g u (Φ (z : EuclideanSpace ℝ (Fin 2))) ^ 2
    nlinarith only [hsq]
  have he := lintegral_le_of_diffeomorph_metric_lower (by simp)
    (flat.restrictOpen U) (g.restrictOpen V) e hQ hlo
    (a := fun z : U => a z) (b := fun y : V => b y)
    (C := ENNReal.ofReal (P ^ 2)) ENNReal.ofReal_ne_top hpoint
  have hU := setLIntegral_restrictOpen flat U
    (A := (U : Set (EuclideanSpace ℝ (Fin 2)))) U.isOpen.measurableSet Subset.rfl a
  have hV := setLIntegral_restrictOpen g V
    (A := (V : Set N)) V.isOpen.measurableSet Subset.rfl b
  have hpreU : (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) ⁻¹' (U : Set _) = univ := by
    ext x
    exact iff_true_intro x.property
  have hpreV : (Subtype.val : V → N) ⁻¹' (V : Set N) = univ := by
    ext x
    exact iff_true_intro x.property
  dsimp only at hU hV
  simp only [hpreU, hpreV, Measure.restrict_univ] at hU hV
  rw [hU, hV] at he
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (M := EuclideanSpace ℝ (Fin 2)) flat
  have hμ : μ.restrict (Metric.ball c r) ≤ μ.restrict (Metric.ball c (2 * r)) :=
    Measure.restrict_mono_set μ (Metric.ball_subset_ball (by linarith : r ≤ 2 * r))
  have hfull : (∫⁻ z in Metric.ball c (2 * r), a z ∂μ) ≤
      ENNReal.ofReal (P ^ 2 * Q) * ∫⁻ y in Φ '' Metric.ball c (2 * r), b y
        ∂riemannianVolumeMeasure (I := J) (M := N) g := by
    simpa only [μ, U, V, TopologicalSpace.Opens.coe_mk,
      ENNReal.ofReal_mul (sq_nonneg P)] using he
  have hbound := (lintegral_mono' hμ (fun _ => le_rfl)).trans hfull
  have hvol : μ = (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    by simpa only [μ, flat] using
      (riemannianVolumeMeasure_euclideanMetric (E := EuclideanSpace ℝ (Fin 2)))
  rw [hvol] at hbound
  exact hbound

/-- Actual fourth derivative energy on the canonical Euclidean chart ball,
from the actual intrinsic fourth energy and two-sided chart metric bounds. -/
theorem fourth_derivative_energy_le_of_partial_chart_metric_bounds
    (g : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J
      (EuclideanSpace ℝ (Fin 2)) N ∞)
    {u : N → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.ball c (2 * r) ⊆ Φ.source)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q)
    (hlower : ∀ z ∈ Metric.ball c (2 * r), ∀ v,
      ‖v‖ ^ 2 ≤ Q * g.inner (Φ z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v))
    (hupper : ∀ z ∈ Metric.ball c (2 * r), ∀ v,
      g.inner (Φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v) ≤ P * ‖v‖ ^ 2) :
    (∫⁻ z in Metric.ball c r, ENNReal.ofReal (‖fderiv ℝ (u ∘ Φ) z‖ ^ 4)) ≤
      ENNReal.ofReal (P ^ 2 * Q) *
        ∫⁻ y in Φ '' Metric.ball c (2 * r), ENNReal.ofReal (normGradSqFun g u y ^ 2)
          ∂riemannianVolumeMeasure (I := J) (M := N) g := by
  apply fourth_derivative_energy_le_of_partial_chart_metric_bounds_borel
    g Φ hu c hr hsource hP hQ hlower hupper



/-- Physical-scale oscillation at actual points of a two-dimensional chart,
from its metric bounds and the intrinsic fourth energy on that same patch.
The only chart input is a genuine partial diffeomorphism with metric control. -/
theorem oscillation_le_of_partial_chart_metric_bounds
    (g : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J
      (EuclideanSpace ℝ (Fin 2)) N ∞)
    {u : N → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.ball c (2 * r) ⊆ Φ.source)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q)
    (hlower : ∀ z ∈ Metric.ball c (2 * r), ∀ v,
      ‖v‖ ^ 2 ≤ Q * g.inner (Φ z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v))
    (hupper : ∀ z ∈ Metric.ball c (2 * r), ∀ v,
      g.inner (Φ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J Φ z v) ≤ P * ‖v‖ ^ 2)
    {Henergy : ℝ} (hHenergy : 0 ≤ Henergy)
    (henergy : (∫⁻ y in Φ '' Metric.ball c (2 * r),
      ENNReal.ofReal (normGradSqFun g u y ^ 2)
        ∂riemannianVolumeMeasure (I := J) (M := N) g) ≤ ENNReal.ofReal Henergy)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball c r) (hy : y ∈ Metric.ball c r) :
    |u (Φ x) - u (Φ y)| ≤
      RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant * r ^ (1 / 2 : ℝ) *
        (P ^ 2 * Q * Henergy) ^ (1 / 4 : ℝ) := by
  have htransfer := fourth_derivative_energy_le_of_partial_chart_metric_bounds
    g Φ hu c hr hsource hP hQ hlower hupper
  have hbound : (∫⁻ z in Metric.ball c r,
      ENNReal.ofReal (‖fderiv ℝ (u ∘ Φ) z‖ ^ 4)) ≤
        ENNReal.ofReal (P ^ 2 * Q * Henergy) := by
    calc
      _ ≤ ENNReal.ofReal (P ^ 2 * Q) * ENNReal.ofReal Henergy :=
        htransfer.trans (mul_le_mul_right henergy _)
      _ = _ := (ENNReal.ofReal_mul (mul_nonneg (sq_nonneg P) hQ.le)).symm
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ Φ) (Metric.ball c (2 * r)) :=
    (hu.comp_contMDiffOn (Φ.contMDiffOn_toFun.mono hsource)).contDiffOn
  exact RicciFlow.Analysis.Sobolev.local_two_dimensional_oscillation_le_of_fourth_energy
    c hr hs (mul_nonneg (mul_nonneg (sq_nonneg P) hQ.le) hHenergy) hbound hx hy

end Chart
end RicciFlow.Analysis.Manifold
