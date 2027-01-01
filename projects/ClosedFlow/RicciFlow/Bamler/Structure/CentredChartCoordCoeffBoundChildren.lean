/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartCoordCoeffSmoothProof

/-! # Child (a2-iii-3), eventual `C^r` bounds of the chart coefficients, over three children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10` (line 7129).

`centredChartCoordCoeffBound_of_children` proves the frozen
`CentredChartCoordCoeffBoundStatement` (`CentredChartFamilyCoordPDEProof.lean`) over three
children. On a compact `K ⊆ ch.target × (a, b)` the chart image lies in `ℛ*`, so eventually in
`U_i` (`Dg.exhausts`), where the metric matrix `Gᵢ` and the time coefficients `τᵢ` are smooth
(`ccps_metric_contDiffAt`, `ccps_time_contDiffAt`). The children:

* `CentredChartCoordInputJetBoundStatement` (route: restrict `Dg.joint_metric` and
  `Dg.time_vector` to the affine slices `(x₁, s) ↦ (s, x₁, e_k, e_l)` and `(s, x₁, e_m)` with
  `mapCPConvergenceOn_affine_slice`, then add the bounded derivatives of the smooth limit;
  about 250 lines): the entries of `Gᵢ` and `τᵢ` are eventually bounded in every `C^r` on `K`.
* `CentredChartCoordMetricCompactStatement` (route: `Gᵢ → G^∞` uniformly on `K`, the compact
  set `G^∞(K)` consists of positive definite matrices, take a closed thickening inside the open
  set of invertible matrices; about 120 lines): eventually `Gᵢ(K)` lies in a fixed compact set of
  invertible matrices.
* `CentredChartCoordCoeffAlgebraStatement` (route: `A`, `b` are a fixed smooth function of the
  jet `(G, ∂G, τ)` on the open set `det G ≠ 0`; Faà di Bruno, `norm_iteratedFDerivWithin_comp_le`,
  on a thickening of a compact set of jets; about 250 lines): a purely analytic statement.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (a2-iii-3a): eventual `C^r` bounds of the metric entries and time coefficients**
(Bamler II Theorem 9.31: `ψᵢ^* g → g^∞`, `ψᵢ^* ∂_t → ∂_t` in `C^∞_loc(ℛ*)`). In the setting of
`CentredChartCoordCoeffBoundStatement`, on every compact `K ⊆ ch.target × (a, b)` the entries of
`Gᵢ` (`ccpMetric`) and of `τᵢ` (`ccpTime`) are eventually bounded in `C^r`, uniformly in `i`.

*Why true.* `Gᵢ_kl(x₁, s)` is the joint read `lrstRowMetricCoord` at `(s, x₁, e_k, e_l)`, an
affine slice of norm `≤ 1`; the slice of a compact `K` is a compact subset of the chart region
over `ℛ*` (`limitRowRegularStar`), so `Dg.joint_metric` restricts to `C^r` convergence of `Gᵢ` to
the slice of `lrstChartMetricCoord` on `K` (`mapCPConvergenceOn_affine_slice`, with joint
smoothness of the reads on the chart region over `U_N`, `K`'s chart image lying in `U_N`). The
limit is smooth on an open set containing the slice image, so its derivatives are bounded on
`K`. The same for `τᵢ` with `Dg.time_vector` and the limit `0`. -/
def CentredChartCoordInputJetBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ M : ℕ,
    Setting (limitRowWindow Z φ R M (-1)) (limitRowWindowCorrespondence Z φ R C M (-1))
      (∅ ∩ Ioo (-1) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (_hab : a ≤ b) (_hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 →
    ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K, IsCompact K → K ⊆ ch.target ×ˢ Ioo a b → ∀ r : ℕ, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ‖iteratedFDeriv ℝ r (fun x => ccpMetric Z φ Dg.map c ch i x k l) x‖ ≤ Cb) ∧
        ∀ m, ‖iteratedFDeriv ℝ r (fun x => ccpTime Z φ Dg.map c ch i x m) x‖ ≤ Cb

variable (E) in
/-- **Child (a2-iii-3b): eventually `Gᵢ(K)` lies in a fixed compact set of invertible
matrices** (Bamler II Theorem 9.31). In the setting of `CentredChartCoordCoeffBoundStatement`,
for every compact `K ⊆ ch.target × (a, b)`.

*Why true.* `Gᵢ → G^∞ = (c.metric s)(dch⁻¹ e_k, dch⁻¹ e_l)` uniformly on `K` (`C⁰` part of
`Dg.joint_metric` on the slice, as in `centredChartCoordElliptic`); `G^∞` is continuous on `K`
and positive definite (`dch⁻¹` injective, `c.metric s` Riemannian), so `G^∞(K)` is a compact
subset of the open set `{det ≠ 0}`; a closed `ε`-thickening of it still lies there and is
compact, and contains `Gᵢ(K)` once the entries are `ε`-close. -/
def CentredChartCoordMetricCompactStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ M : ℕ,
    Setting (limitRowWindow Z φ R M (-1)) (limitRowWindowCorrespondence Z φ R C M (-1))
      (∅ ∩ Ioo (-1) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (_hab : a ≤ b) (_hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 →
    ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K, IsCompact K → K ⊆ ch.target ×ˢ Ioo a b →
      ∃ L : Set (Matrix (Fin c.dim) (Fin c.dim) ℝ), IsCompact L ∧ (∀ G ∈ L, G.det ≠ 0) ∧
        ∀ᶠ i in atTop, ∀ x ∈ K, ccpMetric Z φ Dg.map c ch i x ∈ L

variable (E) in
/-- **Child (a2-iii-3c): `C^r` bounds of the coefficients from those of the jet** (pure
analysis; Faà di Bruno). For any moving chart `ψ` and any set `K`: if eventually the entries of
`Gᵢ` and `τᵢ` are smooth at the points of `K`, are bounded in every `C^r` on `K` uniformly in
`i`, and `Gᵢ(K)` lies in a fixed compact set of invertible matrices, then `A = Gᵢ⁻¹` (`ccpA`) and
`b` (`ccpB`) are bounded in every `C^r` on `K`, eventually and uniformly in `i`.

*Why true.* `A` and `b` are `g ∘ Jᵢ` for the jet `Jᵢ = (Gᵢ, ∂Gᵢ, τᵢ)` and a fixed `g`, smooth on
the open set `{det G ≠ 0}` (`A = G⁻¹ = det⁻¹ adj G`, `b` a polynomial in `A`, `∂G`, `τ`). The jets
`Jᵢ(K)` lie in a compact subset `L'` of that set (bounded `C⁰` norms, `G` in the given compact
set); `g` has bounded derivatives of order `≤ r` on a closed thickening of `L'`, and the
derivatives of `Jᵢ` of order `≤ r` are bounded (those of `∂G` by the next derivative of `G`).
Faà di Bruno bounds `‖Dʳ (g ∘ Jᵢ)‖ ≤ r! C Dʳ`. -/
def CentredChartCoordCoeffAlgebraStatement : Prop :=
  ∀ (Y : ℝ) (I : Set ℝ) (F : MetricFlow.{u} I) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (ψ : ∀ i, F.SpaceTime → (Z (φ i)).M) (c : F.RegularChart)
    (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ)),
    (∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ContDiffAt ℝ ∞ (fun x => ccpMetric Z φ ψ c ch i x k l) x) ∧
        ∀ m, ContDiffAt ℝ ∞ (fun x => ccpTime Z φ ψ c ch i x m) x) →
    (∀ r : ℕ, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ‖iteratedFDeriv ℝ r (fun x => ccpMetric Z φ ψ c ch i x k l) x‖ ≤ Cb) ∧
        ∀ m, ‖iteratedFDeriv ℝ r (fun x => ccpTime Z φ ψ c ch i x m) x‖ ≤ Cb) →
    (∃ L : Set (Matrix (Fin c.dim) (Fin c.dim) ℝ), IsCompact L ∧ (∀ G ∈ L, G.det ≠ 0) ∧
        ∀ᶠ i in atTop, ∀ x ∈ K, ccpMetric Z φ ψ c ch i x ∈ L) →
    ∀ r : ℕ, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ‖iteratedFDeriv ℝ r (ccpA Z φ ψ c ch i k l) x‖ ≤ Cb) ∧
        ∀ k, ‖iteratedFDeriv ℝ r (ccpB Z φ ψ c ch i k) x‖ ≤ Cb

/-- **Child (a2-iii-3) over its three children.** The chart image of `K` lies in `ℛ*`
(`limitRowRegularStar`), hence eventually in `U_i` (`Dg.exhausts`), where the entries of `Gᵢ`
and `τᵢ` are smooth (`ccps_metric_contDiffAt`, `ccps_time_contDiffAt`); the algebra child
combines this with the two convergence children. -/
theorem centredChartCoordCoeffBound_of_children
    (hjet : CentredChartCoordInputJetBoundStatement.{u} E)
    (hcpt : CentredChartCoordMetricCompactStatement.{u} E)
    (halg : CentredChartCoordCoeffAlgebraStatement.{u} E) :
    CentredChartCoordCoeffBoundStatement.{u} E := by
  intro _ Y Z htol φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub hwin ch hch K hK hKU r
  set P : EuclideanSpace ℝ (Fin c.dim) × ℝ → R.flow.SpaceTime :=
    fun x => stChartWindowPoint c hab hsub (ch.symm x.1, x.2) with hP
  have hPc : ContinuousOn P (ch.target ×ˢ Ioo a b) :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
        continuous_snd.continuousOn)
  have hSs : P '' K ⊆ limitRowStar Z φ R C M (-1) hI hIn hcompat := by
    rintro _ ⟨x, -, rfl⟩
    have ht := (projIcc a b hab x.2).2
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
      (c.isRegularPoint (ch.symm x.1, stChartWindowTime c hab hsub x.2)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub ht)))) (hwin ht)
  have hsm : ∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ContDiffAt ℝ ∞ (fun x => ccpMetric Z φ Dg.map c ch i x k l) x) ∧
        ∀ m, ContDiffAt ℝ ∞ (fun x => ccpTime Z φ Dg.map c ch i x m) x := by
    filter_upwards [Dg.exhausts _ (hK.image_of_continuousOn (hPc.mono hKU)) hSs] with i hi x hx
    have hD : P x ∈ Dg.domain i := hi (mem_image_of_mem P hx)
    exact ⟨fun k l => ccps_metric_contDiffAt Dg c hab hsub hwin hch i (hKU hx) hD k l,
      fun m => ccps_time_contDiffAt Dg c hab hsub hwin hch i (hKU hx) hD m⟩
  exact halg Y _ R.flow Z φ Dg.map c ch K hsm
    (hjet Y Z htol φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub hwin ch hch K hK hKU)
    (hcpt Y Z htol φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub hwin ch hch K hK hKU) r

end RicciFlow.Bamler.Structure
