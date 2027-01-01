/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMaximalMetricGerms
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketCharacteristics

/-! # Endpoint conservation on the given partial characteristic map

The suspended velocity is controlled only on the closed physical band.
Conservation on its open interior extends to both faces by continuity.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry Bundle
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

private theorem characteristic_maximal_endpoint_facts
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M]
    (Z : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p)
    (smooth : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent 1
      (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))))
    (s t : ℝ) (x : M) (survives : t - s ∈ maximalIntegralCurveInterval Z (s, x)) :
    (maximalIntegralCurve Z (s, x) (s - s)).2 = x ∧
      ∀ q ∈ Icc s t, q - s ∈ maximalIntegralCurveInterval Z (s, x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have zero := zero_mem_maximalIntegralCurveInterval (smooth (s, x))
  refine ⟨?_, fun q hq => ordConnected_maximalIntegralCurveInterval.out zero survives
    ⟨sub_nonneg.mpr hq.1, sub_le_sub_right hq.2 s⟩⟩
  simp only [sub_self, maximalIntegralCurve_zero zero]

end RicciFlow.VolumeDichotomy
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual calibrated potential is conserved by the given partial map,
including both physical endpoint times. No equation is required outside the
closed band where the suspended field equals the actual negative gradient. -/
theorem tangent_regular_chart_partial_characteristic_potential {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] (W : ℝ)
    {l s t u : ℝ} (ls : l < s) (st : s ≤ t) (tu : t < u)
    (band : Ioo l u ⊆ interior K.lim.times) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (r : ℝ) := (K.lim.metric r).restrictOpen V
    let F (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r)) - W
    let I := 𝓡 K.lim.dim
    ∀ (Z : (p : ℝ × V) → TangentSpace (𝓘(ℝ).prod I) p),
      ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
        (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × V))) →
      (∀ p, (Z p).1 = 1) →
      (∀ q ∈ Icc s t, ∀ x, (Z (q,x)).2 = -gradientFun (g q) (F q) x) →
      ∀ (U U' : Opens V) (D : U ≃ₘ⟮I, I⟯ U'),
        (∀ x : U, t - s ∈ maximalIntegralCurveInterval Z (s, x.val)) →
        (∀ x : U, (D x).val = (maximalIntegralCurve Z (s, x.val) (t - s)).2) →
        ∀ x : U, F s x.val = F t (D x).val := by
  intro A hI v g F I Z smooth clock velocity U U' D survives actual x
  let γ (r : ℝ) := (maximalIntegralCurve Z (s, x.val) (r - s)).2
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have facts := characteristic_maximal_endpoint_facts Z h1 s t x.val (survives x)
  have survive := facts.2
  have inside (q : ℝ) (hq : q ∈ Icc s t) : q ∈ interior K.lim.times :=
    band ⟨ls.trans_le hq.1, hq.2.trans_lt tu⟩
  have loc (q : ℝ) (hq : q ∈ Icc s t) : ContMDiffAt 𝓘(ℝ) I ∞ γ q :=
    (characteristic_maximal_map_contMDiffAt Z smooth s q x.val (survive q hq)).comp
      (f := fun r : ℝ => (r, x.val)) q
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have pos := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1
  have cont : ContinuousOn (fun q => F q (γ q)) (Icc s t) := by
    intro q hq
    have hi := inside q hq
    have move : ContinuousAt (fun r => (r, (γ r).val)) q :=
      continuousAt_id.prodMk (continuous_subtype_val.continuousAt.comp (loc q hq).continuousAt)
    have cv : ContinuousAt (fun r => v (r, (γ r).val)) q :=
      (pos.1.continuousOn.continuousAt
        ((isOpen_interior.preimage continuous_fst).mem_nhds hi)).comp move
    have neg := ((htimes none).le (K.lim.times_subset (interior_subset hi))).2.trans_le hb
    have ap : 0 < 4 * Real.pi * (0 - q) :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr neg)
    have ca : ContinuousAt (fun r : ℝ => 4 * Real.pi * (0 - r)) q :=
      continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
    exact (((cv.log (pos.2 (q, (γ q).val) hi).ne').neg.sub
      (continuousAt_const.mul (ca.log ap.ne'))).sub continuousAt_const).continuousWithinAt
  have initial : γ s = x.val := facts.1
  have endpoints : F s (γ s) = F t (γ t) := by
    rcases st.eq_or_lt with rfl | hst
    · rfl
    have ode (q : ℝ) (hq : q ∈ Ioo s t) :
        mfderiv 𝓘(ℝ) I γ q (1 : ℝ) = -gradientFun (g q) (F q) (γ q) := by
      obtain ⟨hf, _⟩ := P.tangent_regular_chart_gradient_soliton hε hgood hb htimes σ hσ K V
        (inside q (Ioo_subset_Icc_self hq))
      have hF : ContMDiff I 𝓘(ℝ) ∞ (F q) := hf.sub contMDiff_const
      let X := gradG (g q) ⟨F q, hF⟩
      have veld : ∀ y, (Z (q, y)).2 = -(X y) := fun y => by
        rw [velocity q (Ioo_subset_Icc_self hq) y]
        rfl
      have md := (characteristic_maximal_map_hasMFDerivAt_germ Z smooth clock s q x.val X
        veld (survive q (Ioo_subset_Icc_self hq))).self_of_nhds
      rw [md.mfderiv]
      change (1 : ℝ) • (-gradientFun (g q) (F q) (γ q)) = _
      exact one_smul ℝ _
    have fixed := P.tangent_regular_chart_calibrated_potential_on_characteristic hε hgood hb
      htimes σ hσ K V W γ (J := Ioo s t) isOpen_Ioo isPreconnected_Ioo
      (fun q hq => inside q (Ioo_subset_Icc_self hq))
      (fun q hq => (loc q (Ioo_subset_Icc_self hq)).mdifferentiableAt (by simp)) ode
    have mid : (s + t) / 2 ∈ Ioo s t := by constructor <;> linarith
    have core : EqOn (fun q => F q (γ q)) (fun _ => F ((s + t) / 2) (γ ((s + t) / 2)))
        (Ioo s t) := fun q hq => fixed q hq _ mid
    have full := core.of_subset_closure cont continuousOn_const Ioo_subset_Icc_self
      (show Icc s t ⊆ closure (Ioo s t) by rw [closure_Ioo hst.ne])
    exact (full (left_mem_Icc.mpr st)).trans (full (right_mem_Icc.mpr st)).symm
  exact (congrArg (F s) initial.symm).trans
    (endpoints.trans (congrArg (F t) (actual x).symm))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
