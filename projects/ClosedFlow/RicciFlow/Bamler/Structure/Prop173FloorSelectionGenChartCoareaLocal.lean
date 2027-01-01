/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChartCoarea

/-! # The local chart coarea inequality, over its product-slice form

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`, lines
6942–6975.

This file proves the frozen `SplitFiberChartCoareaLocalStatementGen E n`
(`Prop173FloorSelectionGenChartCoarea`) from one named child,
`SplitFiberChartProductSliceStatementGen` (steps 1–3 of the argument: the product chart
`Ψ(v, b)`, the change of variables with the Gram identity, and Fubini, packaged as a lower
bound of the tube integral by the iterated slice integral over `B(v₀, ε) × B_∞(a, ρ)`).

Proved here (step 4, the cube average): if `h(v, b)` is continuous on the compact
`B̄(v₀, ε) × B̄_∞(a, ρ₀)` and `∫_{B_∞(a,ρ)} ∫_{B(v₀,ε)} h(v, b) dv db ≤ T(ρ)` for `ρ ≤ ρ₀`, then
`∫_{B(v₀,ε)} h(v, a) dv ≤ liminf_{ρ → 0+} (2ρ)^{-k} T(ρ)`, by uniform continuity of `h`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The child -/

/-- **Child: the product slice bound.** Bamler III, proof of `Prop_Slicing`, lines
6942–6975. Hypotheses as in `SplitFiberChartCoareaLocalStatementGen`. Conclusion: every
`v₀ ∈ B(0, R)` has `ε, ρ₀ > 0` with `B̄(v₀, ε) ⊆ B(0, R)`, a map `Ψ(v, b)` and a density
`J(v, b) ≥ 0`, both continuous on `B̄(v₀, ε) × B̄_∞(a, ρ₀)`, with `Ψ(v, a) = Φ v` and
`J(v, a) = J_Φ(v) = √det(⟨∂_iΦ, ∂_jΦ⟩)` on `B̄(v₀, ε)`, such that for every continuous
`w ≥ 0` and `0 < ρ ≤ ρ₀`,
`∫_{B_∞(a,ρ)} ∫_{B(v₀,ε)} w(Ψ(v,b)) J(v,b) dv db ≤ ∫_{U ∩ {|y - a|_∞ < ρ}} w |ω_k| dg`.

Why true: `y(t, ·)` is a submersion at `Φ v₀` (`RegularSplitFiber`), so in a chart at `Φ v₀`
the inverse function theorem for `x ↦ (y(x), K x)` (`K` a linear complement of `ker dy`;
`exists_local_inverse_gen` in `Coarea/FiberChartGraphParamGen`) gives a smooth local
inverse `e⁻¹(b, p)` with `y(e⁻¹(b, p)) = b`. Witness `Ψ(v, b) = e⁻¹(b, K(Φ v))` and
`J(v, b) = J_{Ψ(·, b)}(v)`. Since `dΦ(v₀)` is onto `ker dy` (dimension two), `K ∘ Φ` is a
local diffeomorphism at `v₀`, so for small `ε, ρ₀` the map `Ψ` is a smooth injective local
diffeomorphism of `B̄(v₀, ε) × B̄_∞(a, ρ₀)` into the open `U` (as `Φ(B̄(v₀, ε)) ⊆ U` is
compact), and `Ψ(B(v₀, ε) × B_∞(a, ρ)) ⊆ U ∩ {|y - a|_∞ < ρ}`. The model change
`E ≃ ℝ² × ℝ^k` plus `riemVol_param_lint` (DifferentialGeometry,
`Integration/Measure/Parametric/Evaluation`) gives the change of variables, the Gram
identity `|ω_k|(Ψ) · Jac Ψ = J_{Ψ(·, b)}` holds as `dy ∘ dΨ = (0 | Id)`, and Tonelli
(`lintegral_prod`) gives the iterated form; `w ≥ 0` gives the inequality on the subset.

Size: 600–1000 lines (the parametrized inverse function theorem in a chart, the
change of variables through `E ≃ ℝ² × ℝ^k`, the `k`-form Gram identity, Tonelli). -/
def SplitFiberChartProductSliceStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ClosedUnitRicciSource.{u} E) (y : Fin (n - 2) → ℝ → X.data.M → ℝ) (t : ℝ)
    (a : Fin (n - 2) → ℝ),
    (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j t)) →
    RegularSplitFiber X y t a →
    ∀ U : Set X.data.M, IsOpen U →
    ∀ (Φ : EuclideanSpace ℝ (Fin 2) → X.data.M) (R : ℝ),
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Φ (Metric.ball 0 R) →
      InjOn Φ (Metric.ball 0 R) → MapsTo Φ (Metric.ball 0 R) (splitFiber y t a ∩ U) →
      (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v)) →
      ∀ v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ∃ ε > 0, ∃ ρ₀ > 0,
        Metric.closedBall v₀ ε ⊆ Metric.ball 0 R ∧
        ∃ (Ψ : EuclideanSpace ℝ (Fin 2) → (Fin (n - 2) → ℝ) → X.data.M)
          (J : EuclideanSpace ℝ (Fin 2) → (Fin (n - 2) → ℝ) → ℝ),
          ContinuousOn (fun p => Ψ p.1 p.2) (Metric.closedBall v₀ ε ×ˢ Metric.closedBall a ρ₀) ∧
          ContinuousOn (fun p => J p.1 p.2) (Metric.closedBall v₀ ε ×ˢ Metric.closedBall a ρ₀) ∧
          (∀ v b, 0 ≤ J v b) ∧
          (∀ v ∈ Metric.closedBall v₀ ε, Ψ v a = Φ v ∧
            J v a = Real.sqrt (Matrix.of fun i j : Fin 2 =>
              (X.data.S.base.metric t).inner (Φ v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single i 1))
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v
                (EuclideanSpace.single j 1))).det) ∧
          ∀ w : X.data.M → ℝ, Continuous w → (∀ x, 0 ≤ w x) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
            ∫⁻ b in Metric.ball a ρ, ∫⁻ v in Metric.ball v₀ ε,
                ENNReal.ofReal (w (Ψ v b) * J v b) ≤
              ∫⁻ x in U ∩ {x | ∀ j, |y j t x - a j| < ρ},
                ENNReal.ofReal (w x * splitPrefixJacobianGen X y (Fin.last (n - 2)) t x)
                ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (X.data.S.base.metric t)

/-! ## The cube average -/

/-- **The cube-average step.** A function `h` continuous on `B̄(v₀, ε) × B̄_∞(a, ρ₀)` whose
iterated integrals over `B(v₀, ε) × B_∞(a, ρ)` are at most `T ρ` for `0 < ρ ≤ ρ₀` satisfies
`∫_{B(v₀,ε)} h(v, a) dv ≤ liminf_{ρ → 0+} (2ρ)^{-k} T ρ`. -/
private theorem chartCoareaLocal_cube_average {k : ℕ} (h : EuclideanSpace ℝ (Fin 2) →
    (Fin k → ℝ) → ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (a : Fin k → ℝ) {ε ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀)
    (hc : ContinuousOn (fun p => h p.1 p.2) (Metric.closedBall v₀ ε ×ˢ Metric.closedBall a ρ₀))
    (T : ℝ → ℝ≥0∞) (hT : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      ∫⁻ b in Metric.ball a ρ, ∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v b) ≤ T ρ) :
    ∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v a) ≤
      liminf (fun ρ : ℝ => ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) * T ρ) (𝓝[>] 0) := by
  have hV : volume (Metric.ball v₀ ε) < (⊤ : ℝ≥0∞) := measure_ball_lt_top
  have hK : IsCompact (Metric.closedBall v₀ ε ×ˢ Metric.closedBall a ρ₀) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have key : ∀ η : ℝ, 0 < η → ∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v a) ≤
      liminf (fun ρ : ℝ => ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) * T ρ) (𝓝[>] 0) +
        ENNReal.ofReal η * volume (Metric.ball v₀ ε) := by
    intro η hη
    obtain ⟨δ, hδ, hδh⟩ :=
      Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hc) η hη
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v a)) -
        ENNReal.ofReal η * volume (Metric.ball v₀ ε) ≤
        ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) * T ρ := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hρ₀)] with ρ hρ
      obtain ⟨hρ0, hρ1⟩ := hρ
      have hρδ : ρ < δ := hρ1.trans_le (min_le_left _ _)
      have hρρ₀ : ρ ≤ ρ₀ := (hρ1.trans_le (min_le_right _ _)).le
      have hpt : ∀ b ∈ Metric.ball a ρ, ∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v a) ≤
          (∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v b)) +
            ENNReal.ofReal η * volume (Metric.ball v₀ ε) := by
        intro b hb
        rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun v hv => ?_
        have hvK : (v, a) ∈ Metric.closedBall v₀ ε ×ˢ Metric.closedBall a ρ₀ :=
          ⟨Metric.ball_subset_closedBall hv, Metric.mem_closedBall_self hρ₀.le⟩
        have hbK : (v, b) ∈ Metric.closedBall v₀ ε ×ˢ Metric.closedBall a ρ₀ :=
          ⟨Metric.ball_subset_closedBall hv,
            Metric.ball_subset_closedBall (Metric.ball_subset_ball hρρ₀ hb)⟩
        have hd : dist (v, b) (v, a) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact (Metric.mem_ball.1 hb).trans hρδ
        have h1 := hδh (v, b) hbK (v, a) hvK hd
        rw [Real.dist_eq] at h1
        calc ENNReal.ofReal (h v a) ≤ ENNReal.ofReal (h v b + η) :=
              ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.1 h1).1])
          _ ≤ ENNReal.ofReal (h v b) + ENNReal.ofReal η := ENNReal.ofReal_add_le
      have hvol : volume (Metric.ball a ρ) = ENNReal.ofReal ((2 * ρ) ^ k) := by
        simpa using Real.volume_pi_ball a hρ0
      have hint : (∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v a)) *
          ENNReal.ofReal ((2 * ρ) ^ k) ≤
          T ρ + ENNReal.ofReal η * volume (Metric.ball v₀ ε) * ENNReal.ofReal ((2 * ρ) ^ k) := by
        calc (∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v a)) * ENNReal.ofReal ((2 * ρ) ^ k)
            = ∫⁻ _ in Metric.ball a ρ, ∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v a) := by
              rw [setLIntegral_const, hvol]
          _ ≤ ∫⁻ b in Metric.ball a ρ, ((∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v b)) +
              ENNReal.ofReal η * volume (Metric.ball v₀ ε)) :=
              setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
          _ = (∫⁻ b in Metric.ball a ρ, ∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v b)) +
              ENNReal.ofReal η * volume (Metric.ball v₀ ε) * ENNReal.ofReal ((2 * ρ) ^ k) := by
              rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol]
          _ ≤ T ρ + ENNReal.ofReal η * volume (Metric.ball v₀ ε) *
              ENNReal.ofReal ((2 * ρ) ^ k) := by
              gcongr
              exact hT ρ hρ0 hρρ₀
      have hc1 : ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) * ENNReal.ofReal ((2 * ρ) ^ k) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
          ENNReal.ofReal_one]
      rw [tsub_le_iff_right]
      calc ∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v a)
          = ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) * ((∫⁻ v in Metric.ball v₀ ε,
              ENNReal.ofReal (h v a)) * ENNReal.ofReal ((2 * ρ) ^ k)) := by
            rw [mul_comm (∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (h v a)), ← mul_assoc, hc1,
              one_mul]
        _ ≤ ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) * (T ρ + ENNReal.ofReal η *
              volume (Metric.ball v₀ ε) * ENNReal.ofReal ((2 * ρ) ^ k)) := by gcongr
        _ = ENNReal.ofReal (((2 * ρ) ^ k)⁻¹) * T ρ +
              ENNReal.ofReal η * volume (Metric.ball v₀ ε) := by
            rw [mul_add, mul_comm (ENNReal.ofReal η * volume (Metric.ball v₀ ε)), ← mul_assoc,
              hc1, one_mul]
    exact tsub_le_iff_right.1 (le_liminf_of_le (by isBoundedDefault) hev)
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hV' : 0 < (volume (Metric.ball v₀ ε)).toReal + 1 := by positivity
  refine (key (η / ((volume (Metric.ball v₀ ε)).toReal + 1)) (by positivity)).trans
    (add_le_add le_rfl ?_)
  have hm : ENNReal.ofReal (η / ((volume (Metric.ball v₀ ε)).toReal + 1)) *
      volume (Metric.ball v₀ ε) = ENNReal.ofReal (η / ((volume (Metric.ball v₀ ε)).toReal + 1) *
        (volume (Metric.ball v₀ ε)).toReal) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hV.ne]
  rw [hm, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hV']
  exact mul_le_mul_of_nonneg_left (by linarith) η.2

/-! ## The local chart coarea inequality -/

/-- **The local chart coarea inequality, over its product-slice form.** -/
theorem splitFiberChartCoareaLocalGen_of_productSlice {n : ℕ}
    (hps : SplitFiberChartProductSliceStatementGen.{u} E n) :
    SplitFiberChartCoareaLocalStatementGen.{u} E n := by
  intro hn h2 X y t a hy hreg U hU Φ R hΦ hinj hmaps himm v₀ hv₀
  obtain ⟨ε, hε, ρ₀, hρ₀, hεR, Ψ, J, hΨc, hJc, -, hΨa, hslice⟩ :=
    hps hn h2 X y t a hy hreg U hU Φ R hΦ hinj hmaps himm v₀ hv₀
  refine ⟨ε, hε, Metric.ball_subset_closedBall.trans hεR, fun w hw hw0 => ?_⟩
  have hcube := chartCoareaLocal_cube_average (fun v b => w (Ψ v b) * J v b) v₀ a hρ₀
    ((hw.comp_continuousOn hΨc).mul hJc) _ (hslice w hw hw0)
  refine le_of_eq_of_le (setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
    fun v hv => ?_) hcube
  obtain ⟨h1, h2⟩ := hΨa v (Metric.ball_subset_closedBall hv)
  simp only [h1, h2]

end RicciFlow.Bamler.Structure
