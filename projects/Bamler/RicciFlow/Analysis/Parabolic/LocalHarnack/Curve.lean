/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Harnack.HamiltonDifferentialHarnack
import DifferentialGeometry.Geometry.Metric.CurveEnergy

/-! # Heat Harnack along an actual smooth curve from local differential control -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis.Parabolic.Harnack
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A parameter-two differential Li--Yau bound along the actual curve gives
heat Harnack. No curvature hypothesis is added by this integration step. -/
theorem heat_harnack_along_curve_of_liYau
    {D : RealTimeInterval} (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hreg : Icc a b ⊆ D.regular)
    (hly : ∀ t ∈ Icc a b,
      normGradSqFun g (fun y => Real.log (u t y)) (γ t) / 2 - C / t ≤
        deriv (fun s => Real.log (u s (γ t))) t) :
    u a (γ a) ≤ (b / a) ^ C * Real.exp (curveEnergy g γ a b / 2) * u b (γ b) := by
  let f : ℝ → M → ℝ := fun s y => Real.log (u s y)
  let derivative : ℝ → ℝ := fun t => deriv (fun s => u s (γ s)) t
  have hlog : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (D.regular ×ˢ univ) := by
    intro p hp
    exact ((Real.contDiffAt_log.2
      (hpos p.1 (D.regular_subset hp.1) p.2).ne').comp_contMDiffAt (x := p)
        (hu.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp))).contMDiffWithinAt
  have huc : ContDiffOn ℝ ∞ (fun s => u s (γ s)) D.regular := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact hu.comp ((contMDiff_id.prodMk hγ).contMDiffOn)
      (fun s hs => ⟨hs, mem_univ (γ s)⟩)
  have hdc : ContinuousOn derivative (Icc a b) := by
    have hh := huc.continuousOn_iteratedDerivWithin (by norm_num : (1 : ℕ) ≤ ∞)
      D.regular_isOpen.uniqueDiffOn
    refine (hh.mono hreg).congr ?_
    intro t ht
    rw [iteratedDerivWithin_one]
    exact (derivWithin_of_mem_nhds (D.regular_isOpen.mem_nhds (hreg ht))).symm
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => u s (γ s)) (derivative t) t :=
    ((huc.contDiffAt (D.regular_isOpen.mem_nhds (hreg ht))).differentiableAt (by simp)).hasDerivAt
  let speed : ℝ → ℝ := fun t =>
    g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
  have hspeed : Continuous speed := by
    have hone : Continuous (fun s : ℝ =>
        (TotalSpace.mk' ℝ s (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      ((contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ => (1 : ℝ))).mpr
        (contDiff_const (n := 0))).continuous
    have hv := (hγ.continuous_tangentMap (by simp)).comp hone
    have hc : Continuous (fun t => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
        (γ t) (speed t)) :=
      (g.contMDiff.continuous.comp hγ.continuous).clm_bundle_apply₂
        (F₁ := E) (F₂ := E) hv hv
    rw [continuous_iff_continuousAt]
    intro t
    have hh := hc.continuousAt (x := t)
    rw [FiberBundle.continuousAt_totalSpace] at hh
    exact hh.2
  have hmain := harnack_endpoint_of_derivative_lower_bound_with_time_pole
    (derivative := derivative) (error := fun t => speed t / 2) (c := C) ha hab
    (fun t ht => hpos t (D.regular_subset (hreg ht)) (γ t)) hdc
    (hspeed.div_const 2).continuousOn hd
  suffices hlower : ∀ t ∈ Icc a b,
      -(C / t + speed t / 2) ≤ derivative t / u t (γ t) by
    have hh := hmain hlower
    rw [intervalIntegral.integral_div] at hh
    exact hh
  intro t ht
  have hpath := deriv_along_curve_eq_on (D := D) g hlog hγ (hreg ht)
  have hone : realTangentOne t = (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective
    rw [fromTangentSpace_realTangentOne]
    rfl
  rw [hone] at hpath
  have hcurve : deriv (fun s => Real.log (u s (γ s))) t =
      deriv (fun s => Real.log (u s (γ t))) t +
      g.inner (γ t) (gradientFun g (f t) (γ t)) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
    exact hpath
  have hratio := ((hd t ht).log (hpos t (D.regular_subset (hreg ht)) (γ t)).ne').deriv
  have hnon := metric_inner_nonneg g (γ t)
    (gradientFun g (f t) (γ t) + mfderiv 𝓘(ℝ, ℝ) I γ t 1)
  simp only [map_add, add_apply] at hnon
  rw [g.symm (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (gradientFun g (f t) (γ t))] at hnon
  have hly' := hly t ht
  change g.inner (γ t) (gradientFun g (f t) (γ t)) (gradientFun g (f t) (γ t)) / 2 -
    C / t ≤ _ at hly'
  rw [← hratio, hcurve]
  change -(C / t + g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
    (mfderiv 𝓘(ℝ, ℝ) I γ t 1) / 2) ≤ _
  nlinarith only [hly', hnon]

end RicciFlow.Analysis.Parabolic
