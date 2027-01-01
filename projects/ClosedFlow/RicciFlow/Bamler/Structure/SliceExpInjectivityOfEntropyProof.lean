/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsInjOnChildren
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.Regularity.EntropyInjectivity
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Analysis.Heat.Evolving.KernelOverlapUniqueness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLowerBound

/-! # Injectivity of `exp` near a noncollapsed nearly flat point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147 (`HKThmNLC`, Bamler I,
arXiv:2008.07093, Theorem 6.1, in its injectivity-radius form). This proves
`SliceExpInjectivityOfEntropyStatement` over the library theorem
`exists_uniform_expMap_injOn_of_pointedNashEntropy_lower_bound`, applied at the entropy floor
`Y + √n`.

For `q ∈ B_t(p, ρ)`: the supplied kernel agrees on `[a, t]` with the regular-slab kernel
`X.atRegularPole a t`; the scalar lower bound `R(σ) ≥ -n/(2(σ - a))` and the Nash Lipschitz
estimate at the reference `σ` give `𝒩_σ(q, t) ≥ 𝒩_σ(p, t) - √n`; monotonicity in the scale
moves the reference to `t - ρ²`; and `B_t(q, ρ) ⊆ B_t(p, 2ρ)` carries `|Rm| ≤ ρ⁻²`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Lipschitz loss over a `ρ`-ball with both reference gaps at least `100ρ²` is at most
`√n`. -/
private theorem lipschitz_loss_le {n a σ t ρ d : ℝ} (hn : 0 ≤ n) (hρ : 0 < ρ)
    (haσ : a + 100 * ρ ^ 2 ≤ σ) (hσt : σ + 100 * ρ ^ 2 ≤ t) (hd0 : 0 ≤ d) (hd : d < ρ) :
    Real.sqrt (n / (2 * (t - σ)) - -n / (2 * (σ - a))) * d ≤ Real.sqrt n := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1 : 0 < 2 * (t - σ) := by linarith
  have h2 : 0 < 2 * (σ - a) := by linarith
  set u := n / (2 * (t - σ)) with hu
  set v := n / (2 * (σ - a)) with hv
  have hu0 : 0 ≤ u := div_nonneg hn h1.le
  have hv0 : 0 ≤ v := div_nonneg hn h2.le
  have hu1 : u * (2 * (t - σ)) = n := div_mul_cancel₀ n h1.ne'
  have hv1 : v * (2 * (σ - a)) = n := div_mul_cancel₀ n h2.ne'
  have hsum : (u - -n / (2 * (σ - a))) = u + v := by rw [neg_div]; ring
  rw [hsum]
  have huv : 0 ≤ u + v := by linarith
  have hd2 : d ^ 2 ≤ ρ ^ 2 := by nlinarith
  have hbound : (u + v) * d ^ 2 ≤ n := by
    have hu2 : u * ρ ^ 2 ≤ n := by nlinarith
    have hv2 : v * ρ ^ 2 ≤ n := by nlinarith
    have : (u + v) * d ^ 2 ≤ (u + v) * ρ ^ 2 := mul_le_mul_of_nonneg_left hd2 huv
    nlinarith
  have hsq : (Real.sqrt (u + v) * d) ^ 2 = (u + v) * d ^ 2 := by
    rw [mul_pow, Real.sq_sqrt huv]
  calc Real.sqrt (u + v) * d = Real.sqrt ((Real.sqrt (u + v) * d) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hd0)).symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (hsq ▸ hbound)

/-- **`SliceExpInjectivityOfEntropyStatement`** (Bamler III TeX line 7147): an entropy floor
at a reference `100ρ²`-separated from both ends of a regular window, and `|Rm| ≤ ρ⁻²` on
`B_t(p, 2ρ)`, give `exp_q` injective on the `ιρ`-ball at every `q ∈ B_t(p, ρ)`, with `ι`
chosen from the floor alone. -/
theorem sliceExpInjectivityOfEntropy : SliceExpInjectivityOfEntropyStatement.{u} E := by
  intro _ Y
  obtain ⟨ι, hι, hinj⟩ := exists_uniform_expMap_injOn_of_pointedNashEntropy_lower_bound
    𝓘(ℝ, E) (Y + Real.sqrt (Module.finrank ℝ E))
  refine ⟨ι, hι, ?_⟩
  intro X p a σ t ρ hka hreg htX hρ haσ hσt hN hRm q hq
  have hn : 0 < Module.finrank ℝ E := NeZero.pos _
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 1 ≤ ρ ^ 2 := by nlinarith
  have hσa : a < σ := by linarith
  have hσt' : σ < t := by linarith
  have hat : a < t := hσa.trans hσt'
  let X' := X.atRegularPole a t hat hreg
  have hK : IsEvolvingHeatKernel X.data.S.family.metric a t X'.kernel := X'.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo a t ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hcar : Icc a t ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hR (y : X.data.M) : -(Module.finrank ℝ E : ℝ) / (2 * (σ - a)) ≤
      metricScalarAt (X.data.S.family.metric σ) y :=
    scalar_curvature_ge_neg_dim_div_two_time_of_complete X.data.S X.data.isSolution hσa
      (fun s hs => hcar ⟨hs.1, hs.2.trans hσt'.le⟩)
      (fun s hs => hflow ⟨hs.1, hs.2.trans hσt'⟩)
      (fun s _ => RiemannianMetricComplete.of_compact _) y
  have hL := pointedNashEntropy_lipschitz X.data.S X.data.isSolution hK hg hflow hcar
    hσa.le hσt' le_rfl hn _ hR
  let _ : PseudoMetricSpace X.data.M := (X.data.S.family.metric t).toPseudoMetricSpace
  have hdist : dist q p < ρ := by
    have h : edist p q < ENNReal.ofReal ρ := hq
    rwa [edist_lt_ofReal, dist_comm] at h
  have hlip := hL.dist_le_mul q p
  have hloss := lipschitz_loss_le (Nat.cast_nonneg (Module.finrank ℝ E)) hρ0 haσ hσt
    dist_nonneg hdist
  have hclose : dist (pointedNashEntropy X.data.S.family.metric X'.kernel σ t q)
      (pointedNashEntropy X.data.S.family.metric X'.kernel σ t p) ≤
      Real.sqrt (Module.finrank ℝ E) := hlip.trans hloss
  rw [Real.dist_eq] at hclose
  have hNp : -Y ≤ pointedNashEntropy X.data.S.family.metric X'.kernel σ t p := by
    have h := pointedNashEntropy_eq_of_kernel_row_eq (X.data.S.base.metric) fun y =>
      X.atRegularPole_kernel_eq a t hat hreg hka htX hσa.le hσt' le_rfl p y
    exact h ▸ hN
  have hm := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution hK hg le_rfl
    hflow hcar hn q
  have hmono := hm (show ρ ^ 2 ∈ Ioc 0 (t - a) from ⟨by positivity, by linarith⟩)
    (show t - σ ∈ Ioc 0 (t - a) from ⟨by linarith, by linarith⟩) (by linarith)
  have hsub : t - (t - σ) = σ := by ring
  simp only [hsub] at hmono
  have hNq : -(Y + Real.sqrt (Module.finrank ℝ E)) ≤
      pointedNashEntropy X.data.S.family.metric X'.kernel (t - ρ ^ 2) t q := by
    linarith [abs_sub_comm (pointedNashEntropy X.data.S.family.metric X'.kernel σ t q)
      (pointedNashEntropy X.data.S.family.metric X'.kernel σ t p),
      le_abs_self (pointedNashEntropy X.data.S.family.metric X'.kernel σ t p -
        pointedNashEntropy X.data.S.family.metric X'.kernel σ t q)]
  have hcurv : ∀ y ∈ riemannianBallOf (X.data.S.family.metric t) q ρ,
      curvDerivNorm 0 (X.data.S.family.metric t) y ≤ ρ⁻¹ ^ 2 := by
    intro y hy
    apply hRm y
    have hpq : edist p q < ENNReal.ofReal ρ := hq
    have hqy : edist q y < ENNReal.ofReal ρ := hy
    change edist p y < ENNReal.ofReal (2 * ρ)
    calc edist p y ≤ edist p q + edist q y := edist_triangle p q y
      _ < ENNReal.ofReal ρ + ENNReal.ofReal ρ := ENNReal.add_lt_add hpq hqy
      _ = ENNReal.ofReal (2 * ρ) := by rw [← ENNReal.ofReal_add hρ0.le hρ0.le, two_mul]
  exact hinj X.data.M X.data.S X.data.isSolution hK hg hflow hcar t ρ q hρ0
    (by linarith) le_rfl hNq hcurv

end RicciFlow.Bamler.Structure
