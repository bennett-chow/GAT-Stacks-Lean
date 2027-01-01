/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevEvolvedTransferSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildrenProofE1

/-! # Child (B5-core) of the chart transfer, split: lift and varying-target transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. The frozen statement is `WeakBckwdsDevChartTransferCoreStatement`
(`WeakBckwdsDevEvolvedTransferSplit.lean`).

**Refute note.** True as frozen. Neither tested danger materialises: (a) every derivative in
the conclusion is taken at points `z ∈ K` of the chart target with `c⁻¹ z ∈ V`, where only the
germ of `Φⱼ ∘ c⁻¹` enters, so the cutoff away from compacta is invisible; (b) the target
metrics `hⱼ = ψⱼ^* g_{Tⱼ}` vary with `j`, so the flat Koszul bound (E2′,
`weakBckwdsDevEuclidPullbackHigherDerivBound`) does not apply directly, but the
variable-metric Christoffel bound does (`exists_eventual_finite_isometry_jet_bound_of_compact_image`
in `DifferentialGeometry.Geometry.Metric.Isometry`). `n = 0`: everything is `0`.

The split:
* (L) `WeakBckwdsDevChartLiftStatement`: maps `Φⱼ` into `ℝⁿ`, eventually smooth on `V`, which on
  every compact `K ⊆ V` are eventually lifts `ψⱼ ∘ Φⱼ = Fⱼ` with `|Φⱼ| < ρ_K` (inverse function
  theorem for `ψⱼ` and a cutoff along a compact exhaustion of `V`);
* (T) `WeakBckwdsDevVaryingTargetTransferStatement` (Euclidean): if `Aⱼ^* Hⱼ → h` in every
  `C^p` on `K × B × B`, `Aⱼ` is bounded near `K` and `Hⱼ → δ` in every `C^m` there, then
  `Aⱼ^* δ → h` in every `C^p`.

`weakBckwdsDevChartTransferCore_of_children` proves the frozen statement over (L) and (T): in an
atlas chart `c` and on a compact neighbourhood `K'` of `K`, `Fⱼ ∘ c⁻¹ = ψⱼ ∘ Aⱼ` with
`Aⱼ = Φⱼ ∘ c⁻¹`, so by the chain rule the row coefficients are `Hⱼ(Aⱼ)(DAⱼ, DAⱼ)` with
`Hⱼ = pullbackMetricCoefficients g_{Tⱼ} ψⱼ`; the limit coefficients are regular by (E1).
The pointwise bound is (L) on `{x}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (L): lifting through the almost Euclidean charts** (generic in the rows). Under the
hypotheses of (B5-core) other than the metric convergence, there are maps `Φⱼ : M → ℝⁿ`,
eventually smooth on `V`, such that on every compact `K ⊆ V` eventually `|Φⱼ| < ρ_K` and
`ψⱼ ∘ Φⱼ = Fⱼ`.

*Why true.* The `C⁰` part of `EuclideanChartsConverge` makes `ψⱼ^* g_{Tⱼ}` eventually
`2`-equivalent to `δ` on each `B̄(0, ρ)`, so `dψⱼ` is injective there, hence invertible
(`finrank E = n`); with injectivity on `Uⱼ` (`B̄(0, ρ) ⊆ Uⱼ` eventually), `ψⱼ` is a
diffeomorphism of `B(0, ρ)` onto the open set `ψⱼ(B(0, ρ))` (inverse function theorem). Exhaust
`V` by compacts `K_m ⊆ int K_{m+1}` with anchoring radii `ρ_m` (hypothesis) and thresholds
`N_m`; for `N_m ≤ j < N_{m+1}` put `Φⱼ = χ_m · (ψⱼ|_{B(0, ρ_{m+1})})⁻¹ ∘ Fⱼ`, with a smooth
cutoff `χ_m` equal to `1` on `K_m` and supported in `int K_{m+1}`, and `Φⱼ = 0` for `j < N_0`.
On `K ⊆ int K_m` (eventually in `m`) `χ = 1`, and the preimage is the anchoring point by
injectivity, so `|Φⱼ| < ρ_K`.

*Refute note.* Not vacuous: `M = ℝⁿ`, `V` open, `ψⱼ = F = id` on a flat row. The cutoff is
needed since `ψⱼ⁻¹ ∘ Fⱼ` need not be defined on all of `V` for any `j`. -/
def WeakBckwdsDevChartLiftStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n →
  ∀ (Z : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ j, (Z j).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ j, EuclideanSpace ℝ (Fin n) → (Z j).data.M),
  EuclideanChartsConverge Z n T p U ψ →
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] (V : Set M), IsOpen V →
  ∀ F : ∀ j, M → (Z j).data.M,
    (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (F j) V) →
    (∀ K ⊆ V, IsCompact K → ∃ ρ : ℝ, ∀ᶠ j in atTop, ∀ w ∈ K,
      ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ψ j v = F j w) →
    ∃ Φ : ℕ → M → EuclideanSpace ℝ (Fin n),
      (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Φ j) V) ∧
      ∀ K ⊆ V, IsCompact K → ∃ ρ : ℝ, ∀ᶠ j in atTop, ∀ w ∈ K,
        ‖Φ j w‖ < ρ ∧ ψ j (Φ j w) = F j w

/-- **Child (T): transfer of metric convergence to a varying almost flat target** (Euclidean).
Let `K ⊆ W` be compact in open, `Aⱼ : ℝⁿ → ℝⁿ` eventually smooth on `W` with
`Aⱼ(W) ⊆ B̄(0, ρ)`, and `Hⱼ` bilinear-form fields, eventually smooth on `B(0, ρ + 1)`, whose
coefficients converge to `δ` in every `C^m` on `B̄(0, ρ + 1)`. If the coefficients of
`Aⱼ^* Hⱼ` converge in every `C^p` on `K × B × B` to an `h` smooth there and uniformly positive
on `K`, then so do those of `Aⱼ^* δ`.

*Why true.* At `z ∈ K`, `Bⱼ = Aⱼ^* Hⱼ` and `Hⱼ` have eventually bounded jets of every order
(from the convergence), are uniformly positive, and `Aⱼ` is an isometry `Bⱼ → Hⱼ` with bounded
image; after a linear normalisation `h(z₀)^{-1/2}` near each `z₀ ∈ K` (compactness) the
Christoffel bound `exists_isometry_jet_bound_of_finite_metric_bounds` (its constant depends
only on the order and the jet bound, not on the domain) bounds the jets of `Aⱼ` at `K` of every
order. Then `Aⱼ^* δ - Aⱼ^* Hⱼ = (δ - Hⱼ)(Aⱼ)(DAⱼ, DAⱼ) → 0` in every `C^p` at `K` (Leibniz and
Faà di Bruno with bounded jets of `Aⱼ` and vanishing jets of `δ - Hⱼ` on `B̄(0, ρ)`).

*Refute note.* Without `Hⱼ → δ` false (`Hⱼ = 4δ`, `Aⱼ = id/2`); without bounded image the jets
of `δ - Hⱼ` at `Aⱼ(z)` are uncontrolled. Only jets at points of `K` enter the conclusion. -/
def WeakBckwdsDevVaryingTargetTransferStatement : Prop :=
  ∀ (n : ℕ) (A : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : ℕ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (h : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (K W : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ), IsCompact K → IsOpen W → K ⊆ W →
    (∀ᶠ j in atTop, ContDiffOn ℝ ∞ (A j) W) →
    (∀ᶠ j in atTop, MapsTo (A j) W (Metric.closedBall 0 ρ)) →
    (∀ᶠ j in atTop, ContDiffOn ℝ ∞ (H j) (Metric.ball 0 (ρ + 1))) →
    (∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ Metric.closedBall 0 (ρ + 1),
      ∀ a b : Fin n, ‖iteratedFDeriv ℝ m (fun z => H j z (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) - if a = b then 1 else 0) y‖ ≤ ε) →
    (∀ q ∈ K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1), ContDiffAt ℝ ∞ h q) →
    (∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K, ∀ v : EuclideanSpace ℝ (Fin n),
      lam * ‖v‖ ^ 2 ≤ h (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) p
      (fun j q => H j (A j q.1) (fderiv ℝ (A j) q.1 q.2.1) (fderiv ℝ (A j) q.1 q.2.2)) h) →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) p
      (fun j => weakBckwdsDevEuclidPullbackCoord (A j)) h

/-- **(B5-core) over (L) and (T).** See the module docstring. -/
theorem weakBckwdsDevChartTransferCore_of_children
    (hL : WeakBckwdsDevChartLiftStatement.{u} E)
    (hT : WeakBckwdsDevVaryingTargetTransferStatement) :
    WeakBckwdsDevChartTransferCoreStatement.{u} E := by
  intro n hdim Z T p U ψ hch M _ _ _ _ _ g V hV F hF hconv hanch
  obtain ⟨Φ, hsm, hlift⟩ := hL n hdim Z T p U ψ hch M V hV F hF hanch
  refine ⟨Φ, hsm, fun x hx => ?_, ?_⟩
  · obtain ⟨ρ, hρ⟩ := hlift {x} (singleton_subset_iff.2 hx) isCompact_singleton
    exact ⟨ρ, hρ.mono fun j hj => (hj x rfl).1.le⟩
  intro c hc K hKt hK hKV p'
  -- a compact neighbourhood `K'` of `K` in `c.target ∩ c⁻¹ V`
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' V) := c.isOpen_inter_preimage_symm hV
  have hKO : K ⊆ c.target ∩ c.symm ⁻¹' V := fun z hz => ⟨hKt hz, hKV ⟨z, hz, rfl⟩⟩
  obtain ⟨K', hK', hKK', hK'O⟩ := exists_compact_between hK hO hKO
  have hK'V : c.symm '' K' ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hK'O hz).2
  have hK'c : IsCompact (c.symm '' K') :=
    hK'.image_of_continuousOn (c.continuousOn_symm.mono fun z hz => (hK'O hz).1)
  obtain ⟨ρ, hρ⟩ := hlift (c.symm '' K') hK'V hK'c
  obtain ⟨hreg, lam, hlam, hpos⟩ := weakBckwdsDevLimitCoordRegular n M g c hc K hKt hK
  have hball : ∀ᶠ j in atTop,
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ρ + 1) ⊆ U j :=
    hch.2.1 _ (isCompact_closedBall _ _)
  have hWK' : ∀ z ∈ interior K', z ∈ c.target ∧ c.symm z ∈ V := fun z hz =>
    hK'O (interior_subset hz)
  refine hT n (fun j z => Φ j (c.symm z))
    (fun j => pullbackMetricCoefficients ((Z j).data.S.base.metric (T j)) (ψ j))
    (fun q => limitMetricCoord g c (0, q)) K (interior K') ρ hK isOpen_interior hKK' ?_ ?_ ?_
    (fun m ε hε => hch.2.2.2 _ (isCompact_closedBall _ _) m ε hε)
    (fun q hq => hreg q (hKt hq.1)) ⟨lam, hlam, fun z hz v => hpos z hz v⟩ ?_ p'
  · filter_upwards [hsm] with j hj z hz
    exact (weakBckwdsDev_contDiffAt_comp_symm hV hj hc (hWK' z hz).1
      (hWK' z hz).2).contDiffWithinAt
  · filter_upwards [hρ] with j hj z hz
    exact mem_closedBall_zero_iff.2 (hj _ ⟨z, interior_subset hz, rfl⟩).1.le
  · filter_upwards [hball] with j hj
    exact (contDiffOn_pullback_metric_coefficients _ (hch.1 j).1
      (hch.2.2.1 j).1).mono (Metric.ball_subset_closedBall.trans hj)
  · intro p''
    refine (hconv c hc K hKt hK hKV p'').congr_eventually
      (isOpen_interior.prod isOpen_univ) (fun q hq => ⟨hKK' hq.1, trivial⟩) ?_
      (fun _ _ => rfl)
    filter_upwards [hsm, hρ, hball] with j hsmj hρj hballj
    rintro ⟨z, u, u'⟩ ⟨hz, -⟩
    have hz' : z ∈ interior K' := hz
    have hAz := hρj _ ⟨z, interior_subset hz', rfl⟩
    have heq : (F j ∘ c.symm) =ᶠ[𝓝 z] (ψ j ∘ fun z => Φ j (c.symm z)) := by
      filter_upwards [isOpen_interior.mem_nhds hz'] with z' hz''
      exact (hρj _ ⟨z', interior_subset hz'', rfl⟩).2.symm
    have hU : Φ j (c.symm z) ∈ U j :=
      hballj (mem_closedBall_zero_iff.2 (by linarith [hAz.1]))
    have hψ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (ψ j)
        (Φ j (c.symm z)) :=
      ((hch.2.2.1 j).1.contMDiffAt ((hch.1 j).1.mem_nhds hU)).mdifferentiableAt (by simp)
    have hA : DifferentiableAt ℝ (fun z => Φ j (c.symm z)) z :=
      (weakBckwdsDev_contDiffAt_comp_symm hV hsmj hc (hWK' z hz').1
        (hWK' z hz').2).differentiableAt (by simp)
    simp only [rowMetricCoord, add_zero]
    rw [heq.mfderiv_eq, mfderiv_comp z hψ hA.mdifferentiableAt, mfderiv_eq_fderiv, ← hAz.2]
    rfl

end RicciFlow.Bamler.Structure
