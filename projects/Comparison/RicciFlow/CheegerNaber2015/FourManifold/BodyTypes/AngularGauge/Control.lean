import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularGauge.SmallLift

/-! Recover small first jets of an actual Cartesian lift from the finite observed first jets. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Decode the derivative by the uniformly bounded inverse of the injective differential on
its image. The estimate does not require any prior derivative bound on the moving lift. -/
theorem norm_sub_id_le_of_observed_differential {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {P R : E →L[ℝ] F}
    {A : E →L[ℝ] E} {c e : ℝ} (hc : 0 < c) (he : 0 ≤ e)
    (hI : ∀ v, c * ‖v‖ ≤ ‖P v‖) (h₁ : ‖P.comp A - R‖ ≤ e) (h₂ : ‖R - P‖ ≤ e) :
    ‖A - ContinuousLinearMap.id ℝ E‖ ≤ 2*e / c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h := hI (A v-v)
  have h₁' := (P.comp A-R).le_opNorm v
  have h₂' := (R-P).le_opNorm v
  have ht : P (A v-v) = (P.comp A-R) v+(R-P) v := by
    change P (A v-v) = P (A v)-R v+(R v-P v)
    rw [map_sub]; abel
  have hb : c * ‖A v-v‖ ≤ 2*e*‖v‖ := calc
    _ ≤ ‖P (A v-v)‖ := h
    _ ≤ ‖(P.comp A-R) v‖+‖(R-P) v‖ := ht ▸ norm_add_le _ _
    _ ≤ e*‖v‖+e*‖v‖ := add_le_add
      (h₁'.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
      (h₂'.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))
    _ = _ := by ring
  change ‖A v-v‖ ≤ 2*e/c * ‖v‖
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr (by linarith)

theorem exists_angular_jet_tolerances {n : ℕ} {Q : RoundSphereQuotient V 3}
    {W : Q.Q → Euc n} (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W)
    (hdW : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 n) W q)) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ η > 0, ∃ δ > 0, ∀ {x : V} {F : V → V}, x ∈ coordinateCollar 4 a b →
      F x ∈ coordinateCollar 4 a b → dist (F x) x < η → DifferentiableAt ℝ F x →
      ‖fderiv ℝ (angularCartesianEncoding W ∘ F) x - fderiv ℝ (angularCartesianEncoding W) x‖ ≤ δ →
        ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ V‖ ≤ ε := by
  let K := coordinateCollar 4 a b
  let D := angularCartesianEncoding W
  have hpun : K ⊆ puncturedFourSpace := fun _ hz => norm_pos_iff.mp (ha.trans_le hz.1)
  obtain ⟨c,hc,hI⟩ := exists_angularCartesianEncoding_lower_derivative hW hdW (b := b) ha
  let δ := ε*c/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hD := (angularCartesianEncoding_smooth hW).continuousOn_fderiv_of_isOpen
    puncturedFourSpace.isOpen (by simp)
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_coordinateCollar
    (n := 4) a b).uniformContinuousOn_of_continuous (hD.mono hpun)) δ hδ
  refine ⟨η,hη,δ,hδ,fun {x F} hx hy hxy hf he => ?_⟩
  have hdf := ((angularCartesianEncoding_smooth hW).contDiffAt
    (puncturedFourSpace.isOpen.mem_nhds (hpun hy))).differentiableAt (by simp)
  rw [fderiv_comp x hdf hf] at he
  have hm := hu x hx (F x) hy ((dist_comm x (F x)) ▸ hxy)
  rw [dist_eq_norm] at hm
  apply (norm_sub_id_le_of_observed_differential hc hδ.le (hI _ hy) he hm.le).trans
  dsimp [δ]
  field_simp
  linarith

end DifferentialGeometry.FourManifold
