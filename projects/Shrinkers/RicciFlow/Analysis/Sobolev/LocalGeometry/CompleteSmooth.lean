/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalGeometry.Closed
import RicciFlow.Analysis.Sobolev.PositiveDensityTest
import RicciFlow.Geometry.Metric.Neighborhood.Closed
import RicciFlow.Geometry.Metric.CoreRicciLower
import RicciFlow.Geometry.Metric.CoreSobolevTransfer

/-! # Complete-manifold local Sobolev with the exact original local geometry -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry.Metric
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Complete-manifold local Sobolev for smooth compact tests, using only Ricci
on the twice-radius ball. The actual closed neighborhood, no-shortcut metric
projection, ball/volume/Ricci transport and test-energy transport are all
constructed internally. The original model may be any finite-dimensional normed space. -/
theorem complete_local_sobolev_smooth
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (d : ℕ) (hd : 2 < d) (hnd : Module.finrank ℝ E ≤ d) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ riemannianBallOf g o r) :
    (∫ x, |f x| ^ (2 * (d : ℝ) / (d - 2)) ∂riemannianVolumeMeasure I M g) ^
        (((d : ℝ) - 2) / d) ≤
      (localSobolevConstant (Module.finrank ℝ E) d *
        Real.exp (localSobolevConstant (Module.finrank ℝ E) d * Real.sqrt κ * r) *
        r ^ 2 / ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) ^
          (2 / (d : ℝ))) *
        ((∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
          (r⁻¹) ^ 2 * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e
  obtain ⟨N, tN, cN, mN, hTN, hCN, G, j, hj, hinj, hcontract,
    U, V, c, hKU, Φ, hgraph, hmetric⟩ :=
    exists_closed_metric_neighborhood g (hc.closedEBall_isCompact o (2 * r)) e
  let := tN
  let := cN
  let := mN
  let := hTN
  let := hCN
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := by simp [F]
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [hdim]; omega⟩
  have ho : o ∈ U := hKU (by
    change riemannianEDistOf g o o ≤ ENNReal.ofReal (2 * r)
    rw [riemannianEDistOf_self]
    exact bot_le)
  let p : U := ⟨o, ho⟩
  have hball {ρ : ℝ} (hρ : ρ ≤ 2 * r) : riemannianBallOf g o ρ ⊆ U := by
    intro x hx
    exact hKU (hx.le.trans (ENNReal.ofReal_le_ofReal hρ))
  have hballs {ρ : ℝ} (hρ : ρ ≤ 2 * r) :=
    riemannianBallOf_eq_core_image_of_product_sheet g G U V Φ hmetric hj hinj c
      hgraph hcontract p (hball hρ)
  have hRicG := ricci_lower_on_core_ball g G U V Φ hmetric p (hballs le_rfl) hRic
  have hvol := volume_riemannianBallOf_eq_of_product_sheet g G U V Φ hmetric hj hinj c
    hgraph hcontract p (hball (by linarith : r ≤ 2 * r))
  have hreal := congrArg ENNReal.toReal hvol
  change (riemannianVolumeMeasure J N G).real (riemannianBallOf G (Φ p).val r) =
    (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) at hreal
  have hq : 0 < 2 * (d : ℝ) / (d - 2) := by
    have hd' : (2 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hcap : ∀ v : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
      tsupport v ⊆ riemannianBallOf G (Φ p).val r →
      (∫ x, |v x| ^ (2 * (d : ℝ) / (d - 2)) ∂riemannianVolumeMeasure J N G) ^
        (((d : ℝ) - 2) / d) ≤
      (localSobolevConstant (Module.finrank ℝ E) d *
        Real.exp (localSobolevConstant (Module.finrank ℝ E) d * Real.sqrt κ * r) *
        r ^ 2 / ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) ^
          (2 / (d : ℝ))) *
        ((∫ x, G.inner x (gradientFun G v x) (gradientFun G v x)
          ∂riemannianVolumeMeasure J N G) +
          (r⁻¹) ^ 2 * ∫ x, v x ^ 2 ∂riemannianVolumeMeasure J N G) := by
    intro v hv _ hvs
    have hh := closed_local_sobolev G (by rwa [hdim]) hκ hr (Φ p).val hRicG d hd
      (by rwa [hdim]) (chart_locallyLipschitz_of_contMDiff hv)
      ((subset_tsupport v).trans hvs)
    rw [hdim, hreal] at hh
    exact hh
  have hinverse := Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hmetric
  have hback (x : U) (hx : x.val ∈ riemannianBallOf g o r) :
      (Φ.symm.symm x).val ∈ riemannianBallOf G (Φ p).val r := by
    rw [hballs (by linarith : r ≤ 2 * r)]
    exact ⟨x, hx, rfl⟩
  exact sobolev_inequality_on_core_image G g V U Φ.symm hinverse
    (hball (by linarith : r ≤ 2 * r)) hback hq hcap f hf hfc hfs

end RicciFlow.Analysis.Sobolev
