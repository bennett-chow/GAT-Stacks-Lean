/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothLimits
import DifferentialGeometry.Analysis.Calculus.MapConvergence.DerivativeBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Transition.FiniteLimits

/-! # Convergence of the physical changes of coordinates on a regular slice

Bamler II, `Thm_smooth_convergence`, claim `Cl_psi_x1_psi_x2_smooth_conv`.
In normalized coordinates the two pulled-back metrics control all jets of
the local isometries. Pointwise identification then determines the limit on
the original sequence, including when the overlaps exist only on a late tail.
-/
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def euclideanForm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

omit [FiniteDimensional ℝ E] in
private theorem elliptic_on_compact_tail
    {K W : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    {B : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {b : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hconv : MapCInfConvergenceOnCompacts W B b)
    (hb : ∀ x ∈ K, ‖b x - euclideanForm E‖ ≤ 1 / 4) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B k x v v ∧ B k x v v ≤ 2 * ‖v‖ ^ 2 := by
  obtain ⟨N, hN⟩ := hconv K hK hKW 0 (1 / 4) (by norm_num)
  refine eventually_atTop.mpr ⟨N, fun k hk x hx v => ?_⟩
  have hclose := hN k hk 0 le_rfl x hx
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at hclose
  have hn : ‖B k x - euclideanForm E‖ ≤ 1 / 2 := by
    calc
      ‖B k x - euclideanForm E‖ ≤ ‖B k x - b x‖ + ‖b x - euclideanForm E‖ := by
        with_unfolding_all exact norm_sub_le_norm_sub_add_norm_sub (B k x) (b x) (euclideanForm E)
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hclose (hb x hx)
      _ = 1 / 2 := by norm_num
  have hq : |B k x v v - ‖v‖ ^ 2| ≤ (1 / 2) * ‖v‖ ^ 2 := by
    calc |B k x v v - ‖v‖ ^ 2| = ‖(B k x - euclideanForm E) v v‖ := by
          have vv : euclideanForm E v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
          simp only [sub_apply, vv, Real.norm_eq_abs]
      _ ≤ ‖B k x - euclideanForm E‖ * ‖v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ v v
      _ ≤ (1 / 2) * ‖v‖ * ‖v‖ := by gcongr
      _ = (1 / 2) * ‖v‖ ^ 2 := by ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp hq
  constructor <;> linarith [sq_nonneg ‖v‖]

/-- Suppose the actual transition maps eventually identify two metrics
whose coefficients converge smoothly in relatively compact normalized
coordinate patches. Pointwise convergence of the transitions already gives
convergence of every derivative on compact subsets of the source patch. -/
theorem closedRegularSlice_transition_jets_of_metric_convergence
    {U V W Z : Set E} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W) (hZ : IsOpen Z)
    (kcU : IsCompact (closure U)) (kcV : IsCompact (closure V))
    (hUW : closure U ⊆ W) (hVZ : closure V ⊆ Z)
    (B C : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ) (b c : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hBs : ∀ k, ContDiffOn ℝ ∞ (B k) W) (hCs : ∀ k, ContDiffOn ℝ ∞ (C k) Z)
    (hbs : ContDiffOn ℝ ∞ b W) (hcs : ContDiffOn ℝ ∞ c Z)
    (hB : MapCInfConvergenceOnCompacts W B b) (hC : MapCInfConvergenceOnCompacts Z C c)
    (hb : ∀ x ∈ closure U, ‖b x - euclideanForm E‖ ≤ 1 / 4)
    (hc : ∀ y ∈ closure V, ‖c y - euclideanForm E‖ ≤ 1 / 4)
    (Φ : ℕ → E → E) (φ : E → E)
    (hrow : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (Φ k) U ∧ MapsTo (Φ k) U V ∧
      (∀ x ∈ U, ∀ u v : E, B k x u v =
        C k (Φ k x) (fderiv ℝ (Φ k) x u) (fderiv ℝ (Φ k) x v)) ∧
      (∀ y ∈ V, ∀ u v : E, C k y u v = C k y v u))
    (hpoint : ∀ x ∈ U, Tendsto (fun k => Φ k x) atTop (𝓝 (φ x))) :
    MapCInfConvergenceOnCompacts U Φ φ := by
  obtain ⟨CB, hCB, bJets⟩ :=
    MapCInfConvergenceOnCompacts.exists_iteratedFDeriv_bound hW hBs hbs hB kcU hUW
  obtain ⟨CC, hCC, cJets⟩ :=
    MapCInfConvergenceOnCompacts.exists_iteratedFDeriv_bound hZ hCs hcs hC kcV hVZ
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hrow.and
    (elliptic_on_compact_tail kcU hUW hB hb)).and (elliptic_on_compact_tail kcV hVZ hC hc))
  let σ (k : ℕ) := k + N
  have row (k : ℕ) := hN (σ k) (Nat.le_add_left N k)
  have uW : U ⊆ W := subset_closure.trans hUW
  have vZ : V ⊆ Z := subset_closure.trans hVZ
  obtain ⟨R, hR⟩ := kcV.exists_bound_of_continuousOn (continuous_id.continuousOn :
    ContinuousOn (fun y : E => y) (closure V))
  have bounds := MetricIsometry.isom_bounds_on_of_eventually_bounded
    (fun k => B (σ k)) (fun k => C (σ k)) (fun k => Φ (σ k)) U V hU hV
    ⟨R, fun y hy => hR y (subset_closure hy)⟩
    (fun k => (hBs (σ k)).mono uW) (fun k => (hCs (σ k)).mono vZ)
    (fun k => (row k).1.1.1) (fun k => (row k).1.1.2.1)
    (fun k => (row k).1.1.2.2.1) (fun k => (row k).1.1.2.2.2)
    (fun k x hx => (row k).1.2 x (subset_closure hx))
    (fun k y hy => (row k).2 y (subset_closure hy)) CB CC hCB hCC
    (fun r => Eventually.of_forall fun k x hx => bJets r (σ k) x (subset_closure hx))
    (fun r => Eventually.of_forall fun k y hy => cJets r (σ k) y (subset_closure hy))
  have tail := mapCInfConvergenceOnCompacts_of_pointwise_of_local_jet_bounds hU
    (fun k => Φ (σ k)) φ (fun k => (row k).1.1.1) bounds
    (fun x hx => (hpoint x hx).comp (tendsto_add_atTop_nat N))
  intro K hK hKU p ε hε
  obtain ⟨m, hm⟩ := tail K hK hKU p ε hε
  refine ⟨m + N, fun k hk r hr x hx => ?_⟩
  have he : σ (k - N) = k := Nat.sub_add_cancel (by omega)
  simpa only [he] using hm (k - N) (by omega) r hr x hx

end RicciFlow.VolumeDichotomy
