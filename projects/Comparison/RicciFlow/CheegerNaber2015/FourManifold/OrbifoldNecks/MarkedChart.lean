import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.OriginalCore

/-! Pointwise metric and radial estimates on the full original quotient chart. -/
noncomputable section
open Set Manifold Metric Function
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry VolumeScales Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]

/-- A quotient chart of a punctured ball, truncated on an inner boundary.
The chart has a true distance marking at every source point and a uniform
pointwise Cartesian metric jet on its full domain. -/
structure IsInwardQuotientChart (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
    (Q : RoundSphereQuotient V 3) (a b ε : ℝ)
    (P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) : Prop where
  source : (fun z : positiveRadius × Q.Q => z.1.val) ⁻¹' Ioo a b ⊆ P.source
  capture : (fun y : M => (riemannianEDistOf g y p).toReal) ⁻¹' Ioo a b ⊆ P.target
  radial : ∀ z ∈ P.source, |(riemannianEDistOf g (P z) p).toReal - z.1.val| ≤ ε*z.1.val
  cartesian : ∀ y : V, y ≠ 0 → roundShellCover Q y ∈ P.source →
    let G := pullbackMetricCoefficients g (P ∘ roundShellCover Q)
    ‖G y - cartesianFlatMetric‖ + ‖y‖ * ‖fderiv ℝ G y‖ ≤ ε

private theorem radial_error_on_dyadic_core {α N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 512)
    (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (Q : Fin (N + 1) → RoundSphereQuotient V 3)
    (e : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × (Q i).Q) M ∞)
    (he : ∀ i, IsMarkedC1RoundShellApproximation (Q i)
      (scaleMetric ((dyadicRadius (α + i))⁻¹ ^ 2)
          (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g)
      p (1 / 4) 3 δ (e i)) (H : ∀ j : Fin N,
        DyadicShellGauge (Q j.castSucc) (Q j.succ) (e j.castSucc) (e j.succ) δ)
    (i : Fin (N + 1)) (z : positiveRadius × (Q 0).Q)
    (hz : z ∈ dyadicNeckCore (fun w : positiveRadius × (Q 0).Q => w.1.val) α N (3*δ) i) :
    let D := roundShellDilation (Q 0) (dyadicRadius α)⁻¹ (inv_pos.mpr (dyadicRadius_pos _))
    let F := correctedDyadicShellMap (X := fun i => positiveRadius × (Q i).Q)
      (fun j => (H j).step) D (fun j => (H j).correction) e i
    |(riemannianEDistOf g (F z) p).toReal - z.1.val| ≤ 12*δ*z.1.val := by
  intro D F
  let r := dyadicRadius (α+i)
  have hr : 0 < r := dyadicRadius_pos _
  let A := correctedDyadicShellParameter (X := fun i => positiveRadius × (Q i).Q)
    (fun j => (H j).step) D (fun j => (H j).correction) i
  let ρ (i : Fin (N + 1)) (w : positiveRadius × (Q i).Q) := w.1.val
  have hD (w : positiveRadius × (Q 0).Q) : ρ 0 (D w) = ρ 0 w / dyadicRadius α := by
    change (dyadicRadius α)⁻¹*w.1.val = _
    rw [div_eq_inv_mul]
  have hA := correctedDyadicShellParameter_radius (fun j => (H j).step) D
    (fun j => (H j).correction) ρ hδ hD (fun j => (H j).step_radius)
    (fun j => (H j).radial_displacement) i z
  change |(A z).1.val-z.1.val/r| ≤ 2*δ at hA
  have hcore := normalized_radius_in_dyadicNeckCore (show 0 ≤ 3*δ by linarith) i hz
  change 1/2-3*δ < z.1.val/r ∧ z.1.val/r < 2+3*δ at hcore
  have hmark := (he i).forward (A z) (show (A z).1.val ∈ Icc (1/4) 3 from
    ⟨by linarith [(abs_le.mp hA).1],by linarith [(abs_le.mp hA).2]⟩)
  rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hr.le)] at hmark
  let d := (riemannianEDistOf g (F z) p).toReal
  change |r⁻¹*d-(A z).1.val| < δ at hmark
  have hdist : |d/r-z.1.val/r| ≤ 3*δ := by
    rw [div_eq_inv_mul d]
    linarith [abs_sub_le (r⁻¹*d) (A z).1.val (z.1.val/r)]
  rw [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr] at hdist
  have hrad : r ≤ 4*z.1.val := by
    have h := (lt_div_iff₀ hr).mp (show 1/4 < z.1.val/r by linarith [hcore.1])
    linarith
  exact hdist.trans (by nlinarith [mul_le_mul_of_nonneg_left hrad hδ])

/-- A single smooth original chart captures the full normalized annulus. Its pointwise
Cartesian and relative radial bounds are independent of the number of dyadic patches. -/
theorem exists_buffered_inward_quotient_chart_of_marked_shells
    (models : Finset (RoundSphereQuotient.{0, 0} V 3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > (0:ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
      (α N : ℕ) (Q : Fin (N + 1) → RoundSphereQuotient.{0, 0} V 3)
      (e : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × (Q i).Q) M ∞),
      (∀ i, Q i ∈ models) → (∀ i, IsMarkedC1RoundShellApproximation (Q i)
        (scaleMetric ((dyadicRadius (α + i))⁻¹ ^ 2)
          (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g)
        p (1 / 4) 3 γ (e i)) →
      ∃ P, IsInwardQuotientChart g p (Q 0) (1/2 * dyadicRadius (α+N))
        (2 * dyadicRadius α) ε P := by
  obtain ⟨C,hC,hM⟩ := exists_metric_bound_on_corrected_dyadic_cores
  let δ := min (ε/(16*C)) (1/1024)
  have hδ : 0 < δ := lt_min (div_pos hε (by linarith)) (by norm_num)
  have hδ' : δ ≤ 1/512 := (min_le_right ..).trans (by norm_num)
  have hsmall := (le_div_iff₀ (show 0 < 16*C by linarith)).mp
    (show δ ≤ ε/(16*C) from min_le_left ..)
  have hbig := mul_le_mul_of_nonneg_right hC hδ.le
  obtain ⟨γ,hγ,hγδ,H⟩ := exists_neck_of_original_dyadic_shells models hδ hδ'
  refine ⟨γ,hγ,?_⟩
  intro M _ _ _ g p α N Q e hQ he
  obtain ⟨A,P,hS,hT,_,hP⟩ := H M g p α N Q e hQ he
  have hmetrics := hM M g p α N Q e δ hδ.le hδ' (fun i => (he i).mono hγδ) A
  refine ⟨P,?_,?_,?_,?_⟩
  · intro z hz
    rw [hS]
    change (1/2-3*δ)*dyadicRadius (α+N) < z.1.val ∧ z.1.val < (2+3*δ)*dyadicRadius (α+0)
    simp only [Nat.add_zero]
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 1/2-3*δ ≤ 1/2)
      (dyadicRadius_pos _).le).trans_lt hz.1, hz.2.trans_le
      (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 2+3*δ) (dyadicRadius_pos _).le)⟩
  · simpa only [Nat.add_zero] using hT
  · intro z hz
    rw [hS] at hz
    simp only [Nat.add_zero] at hz
    rw [← iUnion_dyadic_neck_cores _ α N (show 0 ≤ 3*δ by linarith) (by linarith)] at hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [hP i z hi]
    refine (radial_error_on_dyadic_core hδ.le hδ' _ _ _ _
      (fun j => (he j).mono hγδ) A i z hi).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith) z.1.property.le
  · intro y hy hmem G
    rw [hS] at hmem
    change (1/2-3*δ)*dyadicRadius (α+N) < (roundShellCover (Q 0) y).1.val ∧
      (roundShellCover (Q 0) y).1.val < (2+3*δ)*dyadicRadius (α+0) at hmem
    simp only [roundShellCover_radius _ y hy, Nat.add_zero] at hmem
    obtain ⟨h₁,h₂⟩ := cartesian_metric_bound_on_glued_neck (Q 0) g α N
      (show 0 ≤ 3*δ by linarith) (by linarith) _ P hP hmetrics y hmem.1 hmem.2
    have hn : 2+3*δ ≤ 3 := by linarith
    nlinarith [h₂.trans (mul_le_mul_of_nonneg_right hn (mul_nonneg (by linarith) hδ.le))]

/-- Restrict the required annulus while retaining the same map and pointwise estimates. -/
theorem IsInwardQuotientChart.mono_band {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
    {Q : RoundSphereQuotient V 3} {a b c d ε : ℝ}
    {P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
    (h : IsInwardQuotientChart g p Q a b ε P) (ha : a ≤ c) (hb : d ≤ b) :
    IsInwardQuotientChart g p Q c d ε P :=
  ⟨fun _ hx => h.source ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩,
    fun _ hx => h.capture ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩,h.radial,h.cartesian⟩

/-- A single smooth original chart captures the full normalized annulus. Its pointwise
Cartesian and relative radial bounds are independent of the number of dyadic patches. -/
theorem exists_inward_quotient_chart_of_marked_shells
    (models : Finset (RoundSphereQuotient.{0, 0} V 3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > (0:ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
      (α N : ℕ) (Q : Fin (N + 1) → RoundSphereQuotient.{0, 0} V 3)
      (e : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × (Q i).Q) M ∞),
      (∀ i, Q i ∈ models) → (∀ i, IsMarkedC1RoundShellApproximation (Q i)
        (scaleMetric ((dyadicRadius (α + i))⁻¹ ^ 2)
          (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g)
        p (1 / 4) 3 γ (e i)) →
      ∃ P, IsInwardQuotientChart g p (Q 0) (dyadicRadius (α+N)) (dyadicRadius α) ε P := by
  obtain ⟨γ,hγ,H⟩ := exists_buffered_inward_quotient_chart_of_marked_shells models hε
  refine ⟨γ,hγ,?_⟩
  intro M _ _ _ g p α N Q e hQ he
  obtain ⟨P,hP⟩ := H M g p α N Q e hQ he
  exact ⟨P,hP.mono_band (by linarith [dyadicRadius_pos (α+N)]) (by linarith [dyadicRadius_pos α])⟩

end DifferentialGeometry.FourManifold
