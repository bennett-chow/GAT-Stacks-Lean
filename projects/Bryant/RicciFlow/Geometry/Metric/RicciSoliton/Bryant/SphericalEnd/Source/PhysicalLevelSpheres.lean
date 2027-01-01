/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FixedPolarBandCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.FiniteBandInducedMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.Normalization

/-! # Exact transverse spheres in the original steady manifold, from a single strong polar band -/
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

/-- Actual finite-time collar embeddings supply compact level spheres of the unshifted physical
potential, with the globally converging induced metrics at the original dilation scales.
No prior Hamilton normalization enters the statement. The images use the given polar sheets. -/
theorem exists_physical_level_spheres (hs : gradientRicciSoliton g (-f) 0)
    {E : ℝ} (hp : 0 < E) (hE : ∀ x, hamiltonEnergy g f x = E)
    (t : Iio (0 : ℝ)) (q : RoundLink) :
    ∃ A : ℝ, 3 < A ∧ ∀ (c : ℕ → ℝ) (hc : ∀ n, 0 < c n), Tendsto c atTop (𝓝 0) →
      ∀ (Φ : ℕ → roundBandOpen (-A) A → M)
        (hf : ∀ n, IsLocalDiffeomorph I₄ I₄ ∞ (Φ n)), (∀ n, Injective (Φ n)) →
        MetricCInfConvergenceOnCompacts
          (fun n => localPullMetric (scaleMetric (c n ^ 2) (sq_pos_of_pos (hc n)) g) (Φ n) (hf n))
          (roundBandMetric t (-A) A) (roundBandMetric t (-A) A) →
      ∃ (σ : ℕ → ℕ) (ψ : ℕ → PartialDiffeomorph Ic I₄ RoundCylinder M ∞)
        (h : ℕ → RoundLink → ℝ) (_ : StrictMono σ)
        (hreg : ∀ n, IsRegularSphericalLevelGraph g f (ψ n) (f (ψ n (q, 0))) (h n)),
        (∀ n (z : cylinderWindow A), ψ n z.val =
          Φ (σ n) ⟨roundPolarMap z.val, mem_image_of_mem _ z.2⟩) ∧
        let R := scaleMetric (-4*(t : ℝ)) (by linarith [show (t : ℝ) < 0 from t.2]) roundLinkMetric
        MetricCInfConvergenceOnCompacts
          (fun n => markedGraphMetric g f (ψ n) (hreg n) (c (σ n)) (hc _)) R R := by
  let G := scaleMetric E hp g
  have he : f - ContMDiffMap.const (0 : ℝ) = f := by ext x; change f x - 0 = f x; ring
  have hnorm : SteadySolitonEquations G f := by
    refine ⟨he ▸ steady_scale_shift hs 0 hp, fun y => ?_⟩
    change hamiltonEnergy (scaleMetric E hp g) f y = 1
    rw [← he, hamiltonEnergy_scale_shift, hE, inv_mul_cancel₀ hp.ne']
  obtain ⟨B, hB, H⟩ := exists_intrinsic_level_spheres_of_finite_band (g := G) (f := f)
  let A := B+1
  have hA : 3 < A := hB.trans (lt_add_one _)
  refine ⟨A, hA, ?_⟩
  intro c hc hc₀ Φ hf hi hm
  obtain ⟨ψ, hψ, hcoord, hgram⟩ := exists_fixed_polar_markings g t q hA c hc Φ hf hi hm
  let d n := c n / Real.sqrt E
  have hd n : 0 < d n := div_pos (hc n) (Real.sqrt_pos.mpr hp)
  have hsrc n : univ ×ˢ Icc (-B) B ⊆ (ψ n).source := by
    rw [hψ]
    exact fun z hz => ⟨mem_univ _, by change - (B+1) < z.2 ∧ z.2 < B+1
                                      constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hk : 0 < -4*(t : ℝ) := by linarith [show (t : ℝ) < 0 from t.2]
  have hzero : Tendsto d atTop (𝓝 0) := by simpa only [zero_div] using hc₀.div_const (Real.sqrt E)
  obtain ⟨σ, h, hσ, hreg, hconv⟩ := H hnorm ψ (.of_forall hsrc) d hd hzero q _ hk
    (fun a ha i j => by
    apply (hgram a ha i j).congr (isOpen_univ.prod isOpen_Ioo) _ (fun _ _ => rfl)
    intro n z _
    simp only [markedProductGram, G, d, scaleMetric_inner, div_pow, Real.sq_sqrt hp.le]
    field_simp)
  have hr (n : ℕ) : IsRegularSphericalLevelGraph g f (ψ (σ n)) (f (ψ (σ n) (q, 0))) (h n) := by
    obtain ⟨ha, hb, hi, hm, hgrad, hu⟩ := hreg n
    refine ⟨ha, hb, hi, hm, fun θ hz => ?_, hu⟩
    let z := ψ (σ n) (θ, h n θ)
    have hh : 0 < normGradSqFun G f z := G.pos _ _ (hgrad θ)
    rw [show G = scaleMetric E hp g from rfl, normGradSqFun_scaleMetric] at hh
    change 0 < E⁻¹ * g.inner z (gradFun g f z) (gradFun g f z) at hh
    rw [show gradFun g f z = 0 from hz] at hh
    simp at hh
  refine ⟨σ, ψ ∘ σ, h, hσ, hr, fun n => hcoord (σ n), ?_⟩
  have hmetric (n : ℕ) : markedGraphMetric G f (ψ (σ n)) (hreg n) (d (σ n)) (hd _) =
      markedGraphMetric g f (ψ (σ n)) (hr n) (c (σ n)) (hc _) := by
    ext x v w
    simp only [markedGraphMetric, SmoothRiemannianMetric.pullbackOfImmersion_inner,
      G, d, scaleMetric_inner, div_pow, Real.sq_sqrt hp.le]
    field_simp
  simp only [hmetric] at hconv
  exact hconv

end BryantBlueprint.SphericalEnd
