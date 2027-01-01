/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow
import HarmonicMaps.Analysis.Sobolev.ParametricH1Bounds
import HarmonicMaps.Analysis.Sobolev.OpenIntrinsicEnergy

import HarmonicMaps.Analysis.Sobolev.UniformOpenNormalDisplacement
import HarmonicMaps.Analysis.Sobolev.OpenRadialIntegralComparison

/-! # A single original-source normal chart for every displacement

Choose the ambient chart and its corestriction from geometry once, before the
map. Construct one H1 witness before every smaller radius and shifted center.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Enlarge the radial comparison to the doubled ball about the actual shifted
center, and the image energy to the original ball about the chart center. -/
theorem exists_uniform_open_normal_chart_displacement_radial_energy
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (x : U) (hx : x.val ∈ riemannianBallOf g p 1) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let c := (159 / 160 : ℝ) ^ d
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψ.source = Metric.ball (0 : E) (2 * ρ) ∧
      Ψ.target = Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) ∧
      (∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x z) ∧
      (∀ z ∈ Ψ.source, mfderiv 𝓘(ℝ, E) I Ψ z =
        mfderiv 𝓘(ℝ, E) I (framedExpMap g x) z) ∧
      ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
        ∃ hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source,
          (∀ a z i, (hv a).weakGrad z i = (g.restrictOpen U).inner (Ψ z)
            ((hu a).weakGrad (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z (EuclideanSpace.single i 1))) ∧
          ∀ {r : ℝ}, 0 < r → r < ρ → ∀ ξ : E, ‖ξ‖ ≤ r →
            IntegrableOn (fun z => ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2)
              (Metric.ball (0 : E) r) volume ∧
            (∫ z in Metric.ball (0 : E) r, ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2) ≤
              (2 / c) * intrinsicRadialEnergy hu (Ψ ξ) (2 * r) +
              (2 * ((46 / 15 : ℝ) * K ^ 2 * r ^ 3) ^ 2 / c) *
                (∫ q in riemannianBallOf g x.val r,
                  ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
                    ∂riemannianVolumeMeasure I M g) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let c := (159 / 160 : ℝ) ^ d
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_displacement_energy g p U hBU hK hι hinj hsec x.val hx
  obtain ⟨hρ, hρ1, hgeo⟩ := squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  have hx' : x.val ∈ riemannianBallOf g p (3 / 2) :=
    riemannianBallOf_mono g p (by norm_num : (1 : ℝ) ≤ 3 / 2) hx
  have hi : InjOn (framedExpMap g x.val) (Metric.ball (0 : E) (2 * ρ)) := by
    intro a ha b hb hab
    have ha' : a ∈ Ψ.source := hsrc.symm ▸ ha
    have hb' : b ∈ Ψ.source := hsrc.symm ▸ hb
    apply Ψ.injOn ha' hb'
    apply Subtype.ext
    rw [hval a ha', hval b hb']
    exact hab
  have hlength (w : E) (hw : w ∈ Ψ.source) :
      riemannianEDistOf g x.val (Ψ w : M) ≤ ENNReal.ofReal ‖w‖ := by
    have hb := riemannianEDistOf_expMap_le g x.val (exp_dom_of_inj g x.val hi (hsrc ▸ hw))
    rw [normalFrame_sqrt] at hb
    change riemannianEDistOf g x.val (framedExpMap g x.val w) ≤ _ at hb
    rw [hval w hw]
    exact hb
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hres⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro r hr hrρ ξ hξ
  have hc : 0 < c := by dsimp only [c]; positivity
  have hξΨ : ξ ∈ Ψ.source := by
    rw [hsrc, Metric.mem_ball, dist_zero_right]
    exact hξ.trans_lt (by linarith : r < 2 * ρ)
  have hbΨ : Metric.ball (0 : E) r ⊆ Ψ.source := by
    rw [hsrc]; exact Metric.ball_subset_ball (by linarith)
  have hxy : riemannianEDistOf g x.val (Ψ ξ : M) ≤ ENNReal.ofReal r :=
    (hlength ξ hξΨ).trans (ENNReal.ofReal_le_ofReal hξ)
  have hxyfin : riemannianEDistOf g x.val (Ψ ξ : M) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxy
  have hy : (Ψ ξ : M) ∈ riemannianBallOf g p (3 / 2) := by
    have hxy' : (Ψ ξ : M) ∈ riemannianBallOf g x.val (2 * ρ) := by
      change Ψ ξ ∈ Subtype.val ⁻¹' riemannianBallOf g x.val (2 * ρ)
      exact htgt ▸ Ψ.map_source hξΨ
    calc riemannianEDistOf g p (Ψ ξ : M)
        ≤ riemannianEDistOf g p x.val + riemannianEDistOf g x.val (Ψ ξ : M) :=
          riemannianEDistOf_triangle g p x.val (Ψ ξ : M)
      _ < ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal (2 * ρ) := ENNReal.add_lt_add hx hxy'
      _ = ENNReal.ofReal (1 + 2 * ρ) :=
          (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).symm
      _ ≤ ENNReal.ofReal (3 / 2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hSy : Ψ '' Metric.ball (0 : E) r ⊆
      (Subtype.val : U → M) ⁻¹' riemannianBallOf g (Ψ ξ : M) (2 * r) := by
    rintro q ⟨z, hz, rfl⟩
    have hzn : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hxz : riemannianEDistOf g x.val (Ψ z : M) < ENNReal.ofReal r :=
      (hlength z (hbΨ hz)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hzn)
    calc riemannianEDistOf g (Ψ ξ : M) (Ψ z : M)
        ≤ riemannianEDistOf g x.val (Ψ ξ : M) + riemannianEDistOf g x.val (Ψ z : M) := by
          simpa only [riemannianEDistOf_comm g (Ψ ξ : M) x.val] using
            riemannianEDistOf_triangle g (Ψ ξ : M) x.val (Ψ z : M)
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
          ENNReal.add_lt_add_of_le_of_lt hxyfin hxy hxz
      _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
  have hball (y : M) (hy' : y ∈ riemannianBallOf g p (3 / 2)) :
      riemannianBallOf g y (2 * ρ) ⊆ U := by
    intro q hq
    exact hBU ((hgeo y hy').1 (riemannianBallOf_mono g y (by linarith) hq))
  have hY := integral_restrictOpen_gradient_direction_le_intrinsicRadialEnergy g U (Ψ ξ)
    (by positivity : 0 < 2 * ρ) (by linarith : 2 * r < 2 * ρ)
    (hgeo (Ψ ξ) hy).2.1 (hball (Ψ ξ) hy) (hgeo (Ψ ξ) hy).2.2.1 hSy hu
  have hSx : Ψ '' Metric.ball (0 : E) r ⊆
      (Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val r := by
    rintro q ⟨z, hz, rfl⟩
    have hzn : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact (hlength z (hbΨ hz)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hzn)
  have hE := setIntegral_mono_set
    ((integrable_weakIntrinsicEnergyDensity hu).integrableOn
      (s := (Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val r))
    (Filter.Eventually.of_forall (weakIntrinsicEnergyDensity_nonneg hu))
    (Filter.Eventually.of_forall fun q hq => hSx hq)
  have hsm : MeasurableSet (riemannianBallOf g x.val r) :=
    (isOpen_lt (continuous_riemannianEDist g x.val) continuous_const).measurableSet
  have hballr : riemannianBallOf g x.val r ⊆ U :=
    (riemannianBallOf_mono g x.val (by linarith : r ≤ 2 * ρ)).trans (hball x.val hx')
  have he := setIntegral_restrictOpen g U hsm hballr
    ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0)
  simp only [Subtype.val_injective.extend_apply] at he
  rw [he] at hE
  obtain ⟨hI, hb⟩ := hres hr hrρ ξ hξ
  refine ⟨hI, hb.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hY.2 (by positivity))
    (mul_le_mul_of_nonneg_left hE (by positivity))

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
