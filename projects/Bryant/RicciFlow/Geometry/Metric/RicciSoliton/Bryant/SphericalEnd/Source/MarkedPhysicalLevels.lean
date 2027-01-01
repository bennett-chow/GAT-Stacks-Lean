/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedBandDiagonal
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.FiniteBandInducedMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.Normalization

/-! # The marked physical center lies on the compact regular level -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions BryantLaw
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- In charts marked at a prescribed angular point, one exact transported potential
level on each sufficiently late stage contains the mark itself. Its induced metric
converges on the entire sphere in the given physical scale. -/
theorem exists_levels_through_mark (hs : gradientRicciSoliton g (-f) 0)
    {E : ℝ} (hp : 0 < E) (hE : ∀ x, hamiltonEnergy g f x = E)
    (C : MarkedRoundCylinderConvergence g) (q : RoundLink) :
    ∃ (σ : ℕ → ℕ) (h : ℕ → RoundLink → ℝ) (_ : StrictMono σ)
      (hr : ∀ n, IsRegularSphericalLevelGraph g f (C.chart (σ n))
        (f (C.chart (σ n) (q,0))) (h n)),
      (∀ n, h n q = 0) ∧
      let L := scaleMetric C.linkScale C.linkScale_pos roundLinkMetric
      MetricCInfConvergenceOnCompacts
        (fun n => markedGraphMetric g f (C.chart (σ n)) (hr n) (C.scale (σ n)) (C.scale_pos _))
        L L := by
  let G := scaleMetric E hp g
  have he : f - ContMDiffMap.const (0 : ℝ) = f := by ext x; change f x - 0 = f x; ring
  have hnorm : SteadySolitonEquations G f := by
    refine ⟨he ▸ steady_scale_shift hs 0 hp, fun y => ?_⟩
    change hamiltonEnergy (scaleMetric E hp g) f y = 1
    rw [← he, hamiltonEnergy_scale_shift, hE, inv_mul_cancel₀ hp.ne']
  obtain ⟨B, hB, H⟩ := exists_intrinsic_level_spheres_of_finite_band (g := G) (f := f)
  let d n := C.scale n / Real.sqrt E
  have hd n : 0 < d n := div_pos (C.scale_pos n) (Real.sqrt_pos.mpr hp)
  have hz : Tendsto d atTop (𝓝 0) := by
    simpa only [zero_div] using C.scale_zero.div_const (Real.sqrt E)
  obtain ⟨σ,h,hσ,hreg,hconv⟩ := H hnorm C.chart (C.contains_slabs B (by linarith))
    d hd hz q C.linkScale C.linkScale_pos (fun a ha i j => by
      apply (C.gram a ha i j).congr (isOpen_univ.prod isOpen_Ioo) _ (fun _ _ => rfl)
      intro n z _
      simp only [markedProductGram, G, d, scaleMetric_inner, div_pow, Real.sq_sqrt hp.le]
      field_simp)
  have hr (n : ℕ) : IsRegularSphericalLevelGraph g f (C.chart (σ n))
      (f (C.chart (σ n) (q, 0))) (h n) := by
    obtain ⟨ha, hb, hi, hm, hgrad, hu⟩ := hreg n
    refine ⟨ha, hb, hi, hm, fun θ hz => ?_, hu⟩
    let z := C.chart (σ n) (θ, h n θ)
    have hh : 0 < normGradSqFun G f z := G.pos _ _ (hgrad θ)
    rw [show G = scaleMetric E hp g from rfl, normGradSqFun_scaleMetric] at hh
    change 0 < E⁻¹ * g.inner z (gradFun g f z) (gradFun g f z) at hh
    rw [show gradFun g f z = 0 from hz] at hh
    simp at hh
  refine ⟨σ,h,hσ,hr,fun n => ?_,?_⟩
  · exact ((hr n).2.2.2.2.2 _ 0 (by constructor <;> norm_num)).mp rfl |>.symm
  have hmetric (n : ℕ) : markedGraphMetric G f (C.chart (σ n)) (hreg n) (d (σ n)) (hd _) =
      markedGraphMetric g f (C.chart (σ n)) (hr n) (C.scale (σ n)) (C.scale_pos _) := by
    ext x v w
    simp only [markedGraphMetric, SmoothRiemannianMetric.pullbackOfImmersion_inner,
      G, d, scaleMetric_inner, div_pow, Real.sq_sqrt hp.le]
    field_simp
  simp only [hmetric] at hconv
  exact hconv

end BryantBlueprint.SphericalEnd
