/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitDenseExtendChildren
import RicciFlow.Bamler.Structure.CentredRowMapLocalDistanceProof
import RicciFlow.Bamler.Structure.LimitRowWorldlineTransportChildren
import RicciFlow.Bamler.Structure.CentredBaseKernelChartLimitIdentify

/-! # Child (i-b) of the dense extension, the row distance comparison, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7129
(`Lem_conv_P_star`); Bamler II, arXiv:2008.09298v2, Theorem 9.31(c) (`Thm_smooth_convergence`).

`centredLimitSplitRowDistance` proves the frozen `CentredLimitSplitRowDistanceStatement`
(`CentredLimitSplitDenseExtendChildren.lean`) with no open child.

*Proof.* Take glued maps `ψᵢ = Dg.map i` of Theorem 9.31 along the whole sequence on the window
`(-1, 0)`, tied to `C` (as in `centredLimitSpaceTimeChartFamily_of_children`). The chart point
`x = c(q', -1/2)` is regular (interior chart time), hence in `ℛ*`
(`mem_limitRowStar_of_regularStar`, `limitRowRegularStar`). Let `U` be the intersection of the
open set `ℛ*` with the neighbourhood of the proved `limitRowMapLocalDistance` at `x` and
`ε / 4`. For `x₁ ∈ U` and `xs₁ → x₁` within `C` at time `-1/2`:

* `t(x₁) = -1/2`, from `centredLimitPointsConverge_kernel_le` against the centres `pᵢ`;
* `d_{zᵢ}(ψᵢ x₁, xs₁ n) → 0`, by the proved converse of Theorem 9.31(c),
  `limitRowConvergeImageClose`;
* eventually `d_{zᵢ}(ψᵢ x, ψᵢ x₁) ≤ ε / 4` (`limitRowMapLocalDistance` at `τ = t(x) = -1/2`).

The same for `x₂`, and the triangle inequality through `ψᵢ x₁`, `ψᵢ x`, `ψᵢ x₂` gives `ε`. The
row time is `Tᵢ - 1/2 = zᵢ`.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`LimitRowWindowNashTransfer`, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time
nullity, `prop161_frontier`, `cor162_canonical_frontier`, all-`φ` or all-`Δ` binder,
`CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (i-b), proved: row distances at nearby regular limit points.** See the module
docstring. -/
theorem centredLimitSplitRowDistance : CentredLimitSplitRowDistanceStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    σ hσ c hc hint hcd q' ε hε
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (-1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.limitRow Y hent) htol φ R C hlim (-1) N hlt hS
        hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  set Star := limitRowStar (h.limitRow Y hent) φ R C N (-1) hI hIn hcompat with hStar
  set x := c.toSpaceTime (q', ⟨-1 / 2, hc⟩) with hx
  have hxS : x ∈ Star :=
    mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
      (c.isRegularPoint (q', ⟨-1 / 2, hc⟩)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint)))
      (show (-1 / 2 : ℝ) ∈ Ioo (-1) 0 by norm_num)
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨U₀, hU₀, hev⟩ := limitRowMapLocalDistance htol hlim hlt hS
    Dg.toLimitRowSpacetimeMapsAlong' hxS hε4
  have hSo : IsOpen Star := isOpen_limitRowStar hR hS hI hIn hcompat
  have hκσ : StrictMono (κ ∘ σ) := hκ.comp hσ
  have hev' := hκσ.tendsto_atTop.eventually hev
  have hcen : CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2)
      (fun n => p (φ (κ (σ n)))) (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) := hconv.comp hσ
  refine ⟨U₀ ∩ Star, inter_mem hU₀ (hSo.mem_nhds hxS), ?_⟩
  -- one sequence: eventually `ε / 2`-close to `ψᵢ x`
  have one : ∀ x₁ ∈ U₀ ∩ Star, ∀ xs₁ : ∀ n, (X (φ (κ (σ n)))).data.M,
      CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs₁ x₁ →
      ∀ᶠ n in atTop, riemannianEDistOf ((X (φ (κ (σ n)))).data.S.base.metric
        (z (φ (κ (σ n)))).time) (Dg.map ((κ ∘ σ) n) x) (xs₁ n) ≤
          ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
    intro x₁ hx₁ xs₁ h₁
    obtain ⟨ht, -⟩ := centredLimitPointsConverge_kernel_le hlim hcen h₁ (d := ⊤)
      (Eventually.of_forall fun _ => le_top)
    have ht' : (x₁.time : ℝ) = -1 / 2 := by rw [ht]; rfl
    have h₁' : LimitRowAlongPointsConverge C (κ ∘ σ) (fun _ => (x₁.time : ℝ)) xs₁ x₁ := by
      rw [ht']
      exact h₁
    have hcl := limitRowConvergeImageClose htol hlim hlt Dg hx₁.2 hκσ h₁' (ε / 4) hε4
    filter_upwards [hcl, hev'] with n hn hm
    have e : (z (φ (κ (σ n)))).time + 1 / 2 + -1 / 2 = (z (φ (κ (σ n)))).time := by ring
    have hm' : riemannianEDistOf ((X (φ (κ (σ n)))).data.S.base.metric
        ((z (φ (κ (σ n)))).time + 1 / 2 + -1 / 2)) (Dg.map ((κ ∘ σ) n) x)
          (Dg.map ((κ ∘ σ) n) x₁) ≤ ENNReal.ofReal (ε / 4) :=
      hm x₁ hx₁.1 (x.time : ℝ) (Or.inl rfl)
    rw [ht'] at hn
    have hn' : riemannianEDistOf ((X (φ (κ (σ n)))).data.S.base.metric
        ((z (φ (κ (σ n)))).time + 1 / 2 + -1 / 2)) (Dg.map ((κ ∘ σ) n) x₁) (xs₁ n) <
          ENNReal.ofReal (ε / 4) := hn
    rw [e] at hm' hn'
    exact (riemannianEDistOf_triangle _ _ (Dg.map ((κ ∘ σ) n) x₁) _).trans
      (add_le_add hm' hn'.le)
  intro x₁ hx₁ x₂ hx₂ xs₁ xs₂ h₁ h₂
  filter_upwards [one x₁ hx₁ xs₁ h₁, one x₂ hx₂ xs₂ h₂] with n hn₁ hn₂
  rw [riemannianEDistOf_comm] at hn₁
  refine (riemannianEDistOf_triangle _ _ (Dg.map ((κ ∘ σ) n) x) _).trans
    ((add_le_add hn₁ hn₂).trans_eq ?_)
  rw [← ENNReal.ofReal_add hε4.le hε4.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end RicciFlow.Bamler.Structure
