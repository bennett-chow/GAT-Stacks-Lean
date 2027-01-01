/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelChartSliceIdentification
import RicciFlow.Bamler.Structure.CentredBaseKernelChartLimitIdentify

/-! # The approximation child of the slice identification, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125; Bamler II, arXiv:2008.09298v2, Definition 6.10 and Theorem 9.31(c).

`centredBaseKernelChartSliceApprox` proves `CentredBaseKernelChartSliceApproxStatement`
(`CentredBaseKernelChartSliceIdentification.lean`), with no open child.

*Route.* Let `q_m` be the limits of the net points `ds m`. Along any subsequence the pointwise
capture `centredBaseKernelChartSeqCapture` gives a further subsequence along which the chart
points of `x` converge within `C` to some chart point `q'`. By the kernel bound
`centredLimitPointsConverge_kernel_le`, the past kernels of `q'` are `W₁`-within `r` of those
of `q_m` whenever `ds m` is eventually `r`-close to `x` in the rows. So two such limits `q'`,
`q''` have the same past kernels, hence are equal
(`IsLimitRowSlabLimit.eq_toSpaceTime_of_kernel_eq`).
The limit `q` along `κ₁` is therefore the limit along a further subsequence of every
subsequence, and the subsequence principle `centredLimitPointsConverge_of_forall_subseq`
concludes.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*` consumer, all-`φ` or all-`Δ`
input, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Manifold
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The approximation child, proved** (`CentredBaseKernelChartSliceApproxStatement`; see the
module docstring). -/
theorem centredBaseKernelChartSliceApprox : CentredBaseKernelChartSliceApproxStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c s hs hs' Lc K hK κ₁ hκ₁ x hx
    ds _ hclose hconv
  choose cm hsm ym hcm using hconv
  -- the pointwise capture of `x` along any subsequence of `κ₁`
  have hcapx : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ κ₂ : ℕ → ℕ, StrictMono κ₂ ∧
      ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ (ψ ∘ κ₂))) (fun _ => s)
          (fun n => Lc.chart (κ (κ₁ (ψ (κ₂ n)))) x) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩)) :=
    fun ψ hψ => centredBaseKernelChartSeqCapture hdim A X e y w T₀ L z p B δ D h Y hent φ R C
      hlim κ hκ c s hs hs' Lc K hK (κ₁ ∘ ψ) (hκ₁.comp hψ) (fun _ => x) fun _ => hx
  -- the kernel bound against the net points
  have hnear : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ q : R.flow.SpaceTime,
      CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ σ)) (fun _ => s)
        (fun n => Lc.chart (κ (κ₁ (σ n))) x) q →
      ∀ (r : ℝ) (m : ℕ), (∀ᶠ i in atTop,
        riemannianEDistOf
          ((h.limitRow Y hent (φ i)).S.base.metric ((h.limitRow Y hent (φ i)).T + s))
          (Lc.chart i x) (Lc.chart i (ds m)) < ENNReal.ofReal r) →
      q.time = ((cm m).toSpaceTime (ym m, ⟨s, hsm m⟩)).time ∧
        ∀ (τ : R.times) (h₁ : τ < ((cm m).toSpaceTime (ym m, ⟨s, hsm m⟩)).time)
          (h₂ : τ < q.time),
          wassersteinOnePrimal
            (R.flow.kernelProbability τ ((cm m).toSpaceTime (ym m, ⟨s, hsm m⟩)).time h₁.le
              ((cm m).toSpaceTime (ym m, ⟨s, hsm m⟩)).point)
            (R.flow.kernelProbability τ q.time h₂.le q.point) ≤ ENNReal.ofReal r := by
    intro σ hσ q hq r m hev
    have hj : Tendsto (fun n => κ (κ₁ (σ n))) atTop atTop :=
      (hκ.comp (hκ₁.comp hσ)).tendsto_atTop
    exact centredLimitPointsConverge_kernel_le hlim (hcm m σ hσ) hq
      ((hj.eventually hev).mono fun n hn => (riemannianEDistOf_comm _ _ _).le.trans hn.le)
  -- two limits of `x` along subsequences of `κ₁` agree
  have huniq : ∀ (σ σ' : ℕ → ℕ), StrictMono σ → StrictMono σ' →
      ∀ (c' : R.flow.RegularChart) (a : c'.Carrier × c'.times) (q : R.flow.SpaceTime),
      CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ σ)) (fun _ => s)
        (fun n => Lc.chart (κ (κ₁ (σ n))) x) (c'.toSpaceTime a) →
      CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ σ')) (fun _ => s)
        (fun n => Lc.chart (κ (κ₁ (σ' n))) x) q →
      q = c'.toSpaceTime a := by
    intro σ σ' hσ hσ' c' a q h₁ h₂
    obtain ⟨m₀, hm₀⟩ := hclose 1 one_pos
    have ht₁ := (hnear σ hσ _ h₁ 1 m₀ hm₀).1
    have ht₂ := (hnear σ' hσ' _ h₂ 1 m₀ hm₀).1
    refine hlim.eq_toSpaceTime_of_kernel_eq c' a (ht₁.trans ht₂.symm) fun τ hτ hτ' => ?_
    have hτm : τ < ((cm m₀).toSpaceTime (ym m₀, ⟨s, hsm m₀⟩)).time := hτ.trans_eq ht₁
    apply (wassersteinOnePrimal_eq_zero_iff _ _).1
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
    obtain ⟨m, hm⟩ := hclose _ hε2
    have ht₁' := (hnear σ hσ _ h₁ _ m hm).1
    have hτm' : τ < ((cm m).toSpaceTime (ym m, ⟨s, hsm m⟩)).time := hτ.trans_eq ht₁'
    have e₁ := (hnear σ hσ _ h₁ _ m hm).2 τ hτm' hτ
    have e₂ := (hnear σ' hσ' _ h₂ _ m hm).2 τ hτm' hτ'
    rw [wassersteinOnePrimal_comm] at e₁
    calc _ ≤ _ := wassersteinOnePrimal_triangle _ _ _
      _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) := add_le_add e₁ e₂
      _ = 0 + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves, zero_add, ENNReal.ofReal_coe_nnreal]
  -- the limit along `κ₁`
  obtain ⟨κ₂, hκ₂, c₁, hs₁, y₁, hc₀⟩ := hcapx id strictMono_id
  refine ⟨c₁, hs₁, y₁, fun ψ hψ => ?_⟩
  -- row points of `x` at the time `s`, from the convergence of `ds 0`
  obtain ⟨ws, hws, -⟩ := hcm 0 ψ hψ
  have hneg : ∀ n, ((ws n).time : ℝ) < 0 := fun n => by
    rw [(hws n).1]
    linarith
  refine centredLimitPointsConverge_of_forall_subseq
    (fun n => (h.limitRow Y hent (φ (κ (κ₁ (ψ n))))).slabPointAt (ws n).time (hneg n)
      (Lc.chart (κ (κ₁ (ψ n))) x)) (fun n => ⟨(hws n).1, rfl⟩) fun σ hσ => ?_
  obtain ⟨κ₃, hκ₃, c₂, hs₂, y₂, hc⟩ := hcapx (ψ ∘ σ) (hψ.comp hσ)
  refine ⟨κ₃, hκ₃, ?_⟩
  have heq := huniq κ₂ ((ψ ∘ σ) ∘ κ₃) hκ₂ ((hψ.comp hσ).comp hκ₃) c₁ (y₁, ⟨s, hs₁⟩)
    (c₂.toSpaceTime (y₂, ⟨s, hs₂⟩)) hc₀ hc
  rw [← heq]
  exact hc

end RicciFlow.Bamler.Structure
