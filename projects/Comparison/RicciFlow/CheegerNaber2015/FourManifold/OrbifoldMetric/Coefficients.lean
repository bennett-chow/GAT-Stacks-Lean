import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.Cover
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.Coefficients

/-! The common punctured Cartesian metric field of the original quotient charts. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] {Q : RoundSphereQuotient V 3}
    {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)} {p : ∀ i, M i} {a : ℕ → ℝ} {b ε : ℝ}
    {P : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) (M i) ∞}

/-- Pointwise operator-norm convergence on the entire punctured parameter ball. -/
def IsInwardCoefficientLimit (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
    (P : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) (M i) ∞)
    (U : Ultrafilter ℕ) (b : ℝ) (G : V → MetricCoefficients 4) : Prop :=
  ∀ x : V, x ≠ 0 → ‖x‖ < b → Tendsto
    (fun i => pullbackMetricCoefficients (g i) (P i ∘ roundShellCover Q) x) U (𝓝 (G x))

variable (H : ∀ i, IsInwardQuotientChart (g i) (p i) Q (a i) b ε (P i))
    (ha : Tendsto a atTop (𝓝 0))
include H ha

theorem eventually_mem_inward_chart {x : V} (hx : x ≠ 0) (hb : ‖x‖ < b) :
    ∀ᶠ i in atTop, roundShellCover Q x ∈ (P i).source := by
  filter_upwards [ha.eventually_lt_const (norm_pos_iff.mpr hx)] with i hi
  apply (H i).source
  change a i < (roundShellCover Q x).1.val ∧ (roundShellCover Q x).1.val < b
  rw [roundShellCover_radius _ _ hx]
  exact ⟨hi,hb⟩

/-- The metric coefficients have a limit along the same ultrafilter as the original distance
parameters. At all positive radii it retains the original operator bound. -/
theorem exists_inward_coefficient_limit (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ G, IsInwardCoefficientLimit g P U b G ∧
      ∀ x : V, x ≠ 0 → ‖x‖ < b → ‖G x - cartesianFlatMetric‖ ≤ ε := by
  let A i := pullbackMetricCoefficients (g i) (P i ∘ roundShellCover Q)
  have hval (x : V) : ∃ c : MetricCoefficients 4,
      x ≠ 0 → ‖x‖ < b → Tendsto (fun i => A i x) U (𝓝 c) ∧ ‖c-cartesianFlatMetric‖ ≤ ε := by
    by_cases hx : x ≠ 0 ∧ ‖x‖ < b
    · have hbd : ∀ᶠ i in (U : Filter ℕ), A i x ∈ closedBall cartesianFlatMetric ε := by
        apply hU
        filter_upwards [eventually_mem_inward_chart H ha hx.1 hx.2] with i hi
        rw [mem_closedBall,dist_eq_norm]
        have hh := (H i).cartesian x hx.1 hi
        exact (le_add_of_nonneg_right (mul_nonneg (norm_nonneg x)
          (norm_nonneg (fderiv ℝ (A i) x)))).trans hh
      obtain ⟨c,hc,hh⟩ := (isCompact_closedBall cartesianFlatMetric ε).ultrafilter_le_nhds'
        (U.map (fun i => A i x)) hbd
      exact ⟨c,fun _ _ => ⟨hh,by simpa only [mem_closedBall,dist_eq_norm] using hc⟩⟩
    · exact ⟨cartesianFlatMetric,fun h₀ hb => (hx ⟨h₀,hb⟩).elim⟩
  choose G hG using hval
  exact ⟨G,fun x hx hb => (hG x hx hb).1,fun x hx hb => (hG x hx hb).2⟩

variable {G : V → MetricCoefficients 4} {U : Ultrafilter ℕ}

omit H ha in
theorem IsInwardCoefficientLimit.eval (L : IsInwardCoefficientLimit g P U b G)
    {x : V} (hx : x ≠ 0) (hb : ‖x‖ < b) (u v : V) :
    Tendsto (fun i => pullbackMetricCoefficients (g i) (P i ∘ roundShellCover Q) x u v)
      U (𝓝 (G x u v)) :=
  (((continuous_id (X := MetricCoefficients 4)).clm_apply (continuous_const (y := u))).clm_apply
    (continuous_const (y := v))).continuousAt.tendsto.comp (L x hx hb)

omit H ha in
theorem IsInwardCoefficientLimit.symm (L : IsInwardCoefficientLimit g P U b G)
    {x : V} (hx : x ≠ 0) (hb : ‖x‖ < b) (u v : V) : G x u v = G x v u := by
  apply tendsto_nhds_unique (L.eval hx hb u v)
  exact (L.eval hx hb v u).congr' (Eventually.of_forall fun i => (g i).symm _ _ _)

theorem IsInwardCoefficientLimit.deck_invariant (L : IsInwardCoefficientLimit g P U b G)
    (hU : (U : Filter ℕ) ≤ atTop) (γ : Q.Γ)
    {x : V} (hx : x ≠ 0) (hb : ‖x‖ < b) (u v : V) :
    G (Q.ρ γ x) (Q.ρ γ u) (Q.ρ γ v) = G x u v := by
  let A := Q.ρ γ
  have hAx : A x ≠ 0 := by simpa [A] using hx
  have hab : ‖A x‖ < b := by simpa using hb
  apply tendsto_nhds_unique (L.eval hAx hab (A u) (A v))
  apply (L.eval hx hb u v).congr'
  apply hU
  filter_upwards [eventually_mem_inward_chart H ha hAx hab] with i hi
  let f := P i ∘ roundShellCover Q
  have he : f ∘ A =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set V) from hx)] with z hz
    exact congrArg (P i) (roundShellCover_deck Q γ hz)
  have hs : MDifferentiableAt (𝓡 4) (𝓡 4) f (A x) :=
    ((P i).mdifferentiableAt (by simp) hi).comp _ ((isLocalDiffeomorphAt_roundShellCover Q
      hAx).mdifferentiableAt (by simp))
  have hh := pullbackMetricCoefficients_fderiv_of_eventuallyEq (g i)
    A.toContinuousLinearEquiv.differentiableAt hs he u v
  have hder : fderiv ℝ A.toContinuousLinearEquiv x =
      A.toContinuousLinearEquiv.toContinuousLinearMap :=
    A.toContinuousLinearEquiv.hasFDerivAt.fderiv
  rw [hder] at hh
  exact hh.symm

end DifferentialGeometry.FourManifold
