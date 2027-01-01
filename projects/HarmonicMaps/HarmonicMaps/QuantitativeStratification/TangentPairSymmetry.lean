/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.ConeSplitting
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.Analysis.Calculus.QuadraticBallCutoff
import HarmonicMaps.Analysis.Sobolev.TangentEnergyHomogeneity
import HarmonicMaps.Analysis.Sobolev.HomogeneousEnergyDefect

/-!
# Tangent-pair invariance and the original derivative symmetry score

The original-map endpoint includes the elementary low-dimensional branch. The
argument was developed with the separate oversight task and integrated through
the existing measure, energy and cone-splitting APIs.

Source: Chow--Jiang--Naber, Chapter5.tex, `t:main_classical_strat` and
`e:quant_strat:stratification_identity`, working revision2026-10-26-v99.
The stratum endpoints remain separate obligations.
The argument retains the total limiting energy, including defect energy. It
does not assume stationarity of a weak limit or strong gradient convergence.

The first layer works on a single common bounded source domain. The final theorem
constructs that window for actual blow-ups, retains the map/defect decomposition,
and transports the score back to the original map. The reverse strata implication
and the common-plane conclusion remain separate obligations.
-/
open MeasureTheory Set Filter
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem cutoff_rescale (a x : E) {r : ℝ} (hr : 0 < r) :
    quadraticBallCutoff a r x =
      quadraticBallCutoff (0 : E) 1 (r⁻¹ • (x - a)) := by
  unfold quadraticBallCutoff
  congr 1
  rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  field_simp

private theorem regularized_eq_cutoff_integral
    {u : E → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (a : E) (r : ℝ) :
    regularizedDirichletEnergy hu a r =
      r ^ (2 - (d : ℝ)) * ∫ x in Ω,
        weakEnergyDensity hu x * quadraticBallCutoff a r x := by
  unfold regularizedDirichletEnergy weightedDirichletEnergy quadraticBallCutoff
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  field_simp

/-- Vague convergence of the actual energy densities to a measure homogeneous
about `a` gives one common limit for all retained regularized radii. The closed
ball containment supplies the compact-support margin needed by vague testing. -/
private theorem tendsto_regularizedEnergy_of_homogeneous_center
    {us : ℕ → E → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) Ω)
    {μ : Measure E}
    (hlim : ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Ω →
      Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * φ x) atTop
        (𝓝 (∫ x, φ x ∂μ)))
    (a : E)
    (hhom : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ t : ℝ, 0 < t → (∫ x, φ (t • (x - a)) ∂μ) =
        t ^ (2 - (d : ℝ)) * ∫ x, φ (x - a) ∂μ)
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall a r ⊆ Ω) :
    Tendsto (fun i => regularizedDirichletEnergy (hus i) a r) atTop
      (𝓝 (∫ x, quadraticBallCutoff (0 : E) 1 (x - a) ∂μ)) := by
  have hc := (lipschitzWith_quadraticBallCutoff a hr).continuous
  have hs := tsupport_quadraticBallCutoff_subset_closedBall a hr
  have hk : HasCompactSupport (quadraticBallCutoff a r) :=
    (isCompact_closedBall a r).of_isClosed_subset (isClosed_tsupport _) hs
  let φ : C_c(E, ℝ) := ⟨⟨quadraticBallCutoff a r, hc⟩, hk⟩
  have ht := (hlim φ (hs.trans hball)).const_mul (r ^ (2 - (d : ℝ)))
  have hunitc := (lipschitzWith_quadraticBallCutoff (0 : E)
    (by norm_num : (0 : ℝ) < 1)).continuous
  have hunitk : HasCompactSupport (quadraticBallCutoff (0 : E) 1) :=
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_quadraticBallCutoff_subset_closedBall 0 (by norm_num))
  have hh := hhom (quadraticBallCutoff (0 : E) 1) hunitc hunitk r⁻¹ (inv_pos.mpr hr)
  have he : r ^ (2 - (d : ℝ)) * (∫ x, quadraticBallCutoff a r x ∂μ) =
      ∫ x, quadraticBallCutoff (0 : E) 1 (x - a) ∂μ := by
    simp_rw [cutoff_rescale a _ hr]
    rw [hh, Real.inv_rpow hr.le, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_mul]
  change Tendsto (fun i => r ^ (2 - (d : ℝ)) * ∫ x in Ω,
    weakEnergyDensity (hus i) x * quadraticBallCutoff a r x) atTop
      (𝓝 (r ^ (2 - (d : ℝ)) * ∫ x, quadraticBallCutoff a r x ∂μ)) at ht
  rw [he] at ht
  simpa only [regularized_eq_cutoff_integral] using ht

/-- Homogeneity of the total energy limit forces the genuine radial derivative
score of the approximating stationary maps to vanish. -/
private theorem tendsto_radial_average_of_homogeneous_energy_limit
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {us : ℕ → E → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    {μ : Measure E}
    (hlim : ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Ω →
      Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * φ x) atTop
        (𝓝 (∫ x, φ x ∂μ)))
    (a : E)
    (hhom : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ t : ℝ, 0 < t → (∫ x, φ (t • (x - a)) ∂μ) =
        t ^ (2 - (d : ℝ)) * ∫ x, φ (x - a) ∂μ)
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall a (2 * r) ⊆ Ω) :
    Tendsto (fun i => ⨍ x in Metric.ball a r,
      ‖weakDifferential (hus i) x (x - a)‖ ^ 2) atTop (𝓝 0) := by
  have ho := tendsto_regularizedEnergy_of_homogeneous_center hus hlim a hhom
    (by positivity : 0 < 2 * r) hball
  have hi := tendsto_regularizedEnergy_of_homogeneous_center hus hlim a hhom hr
    ((Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r)).trans hball)
  have hz := (ho.sub hi).const_mul (radialSymmetryConstant d)
  simp only [sub_self, mul_zero] at hz
  apply squeeze_zero (fun i => average_nonneg (fun x => sq_nonneg _)) _ hz
  intro i
  exact (hs i).radial_average_le_energyDrop hd hΩ hΩb a hr
    (Metric.ball_subset_closedBall.trans hball)

/-- Homogeneity of the total-energy limit at separated centers forces the book's
actual derivative symmetry score on their span to tend to zero. This reuses the
proved finite-center cone-splitting estimate rather than an L²-map surrogate. -/
private theorem tendsto_weakSymmetryEnergy_span_of_homogeneous_centers
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {us : ℕ → E → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    {μ : Measure E}
    (hlim : ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Ω →
      Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * φ x) atTop
        (𝓝 (∫ x, φ x ∂μ)))
    {k : ℕ} (a : E) (b : Fin k → E)
    {τ M R : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M) (hR : 1 + M ≤ R)
    (hb : ∀ j, ‖b j - a‖ ≤ M)
    (hsep : ∀ j, τ ≤ Metric.infDist (b j - a)
      (Submodule.span ℝ ((fun l => b l - a) '' Set.Iio j) : Set E))
    (hbaseball : Metric.closedBall a (2 * R) ⊆ Ω)
    (hcenterballs : ∀ j, Metric.closedBall (b j) (2 * R) ⊆ Ω)
    (hbase : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ t : ℝ, 0 < t → (∫ x, φ (t • (x - a)) ∂μ) =
        t ^ (2 - (d : ℝ)) * ∫ x, φ (x - a) ∂μ)
    (hcenters : ∀ j, ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ t : ℝ, 0 < t → (∫ x, φ (t • (x - b j)) ∂μ) =
        t ^ (2 - (d : ℝ)) * ∫ x, φ (x - b j) ∂μ) :
    Tendsto (fun i => weakSymmetryEnergy (hus i)
      (Submodule.span ℝ (Set.range (fun j => b j - a))) a 1) atTop (𝓝 0) := by
  have hRp : 0 < R := by linarith
  have hrad := tendsto_radial_average_of_homogeneous_energy_limit hd hΩ hΩb
    hus hs hlim a hbase hRp hbaseball
  have hrads (j : Fin k) := tendsto_radial_average_of_homogeneous_energy_limit hd hΩ hΩb
    hus hs hlim (b j) (hcenters j) hRp (hcenterballs j)
  have hC := coneSplittingConstant_pos d τ M hRp
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Eventually.of_forall fun i => hc.trans_le (weakSymmetryEnergy_nonneg _ _ _ _)
  · intro ε hε
    let δ := ε / coneSplittingConstant d τ M R
    have hδ : 0 < δ := div_pos hε hC
    have he := (tendsto_order.mp hrad).2 δ hδ
    have hes := Filter.eventually_all.mpr (fun j => (tendsto_order.mp (hrads j)).2 δ hδ)
    filter_upwards [he, hes] with i hi hbi
    have ha : IsQuantitativelySymmetric (hus i) 0 δ a R := by
      rw [isQuantitativelySymmetric_zero_iff]
      exact ⟨hRp, ((Metric.ball_subset_ball (by linarith : R ≤ 2 * R)).trans
        Metric.ball_subset_closedBall).trans hbaseball, hi⟩
    have hbs (j : Fin k) : IsQuantitativelySymmetric (hus i) 0 δ (b j) R := by
      rw [isQuantitativelySymmetric_zero_iff]
      exact ⟨hRp, ((Metric.ball_subset_ball (by linarith : R ≤ 2 * R)).trans
        Metric.ball_subset_closedBall).trans (hcenterballs j), hbi j⟩
    have hh := weakSymmetryEnergy_span_lt_of_radial_centers hΩb a b hτ hM hR hb hsep ha hbs
    simpa only [δ, mul_div_cancel₀ _ hC.ne'] using hh

private theorem orthonormal_separation {k : ℕ} {b : Fin k → E}
    (hb : Orthonormal ℝ b) (i : Fin k) :
    1 ≤ Metric.infDist (b i) (Submodule.span ℝ (b '' Set.Iio i) : Set E) := by
  apply (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr
  intro y hy
  have hspan : Submodule.span ℝ (b '' Set.Iio i) ≤ (ℝ ∙ b i)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (hb.inner_eq_zero (ne_of_gt hj))
  have hinner := Submodule.inner_right_of_mem_orthogonal
    (Submodule.mem_span_singleton_self (b i)) (hspan hy)
  have hh := real_inner_le_norm (b i) (b i - y)
  simpa only [inner_sub_right, real_inner_self_eq_norm_sq, hinner, hb.norm_eq_one,
    one_pow, sub_zero, one_mul, dist_eq_norm] using hh

/-- A homogeneous total-energy limit invariant along `L` forces vanishing of
the exact derivative symmetry score on that same plane. One common B8 source
window suffices for every rank, including zero and full rank. -/
theorem tendsto_weakSymmetryEnergy_of_invariant_energy_limit
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {us : ℕ → E → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    {μ : Measure E}
    (hlim : ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Ω →
      Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * φ x) atTop
        (𝓝 (∫ x, φ x ∂μ)))
    (L : Submodule ℝ E) (hball : Metric.ball (0 : E) 8 ⊆ Ω)
    (hzero : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ t : ℝ, 0 < t → (∫ x, φ (t • x) ∂μ) =
        t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂μ)
    (htrans : ∀ a ∈ L, ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      (∫ x, φ (x - a) ∂μ) = ∫ x, φ x ∂μ) :
    Tendsto (fun i => weakSymmetryEnergy (hus i) L 0 1) atTop (𝓝 0) := by
  let b := stdOrthonormalBasis ℝ L
  let e := fun i => (b i : E)
  have he : Orthonormal ℝ e := by
    simpa only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Function.comp_def] using
      b.orthonormal.comp_linearIsometry L.subtypeₗᵢ
  have hspan : Submodule.span ℝ (Set.range e) = L := by
    apply (Submodule.span_range_subtype_eq_top_iff L (fun i => (b i).property)).mp
    exact b.toBasis.span_eq
  have hbaseball : Metric.closedBall (0 : E) (2 * 3) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by norm_num : (2 * 3 : ℝ) < 8)).trans hball
  have hcenterballs (i) : Metric.closedBall (e i) (2 * 3) ⊆ Ω := by
    intro x hx
    apply hball
    rw [Metric.mem_ball]
    have hh : dist x (e i) ≤ 2 * 3 := hx
    have hn : dist (e i) 0 = 1 := by rw [dist_zero_right, he.norm_eq_one]
    have ht := dist_triangle x (e i) 0
    linarith
  have hh := tendsto_weakSymmetryEnergy_span_of_homogeneous_centers hd hΩ hΩb hus hs hlim
    (0 : E) e (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 + 1 : ℝ) ≤ 3)
    (fun i => by simpa only [sub_zero, he.norm_eq_one] using (le_refl (1 : ℝ)))
    (fun i => by simpa only [sub_zero] using orthonormal_separation he i)
    hbaseball hcenterballs
    (by simpa only [sub_zero] using hzero)
    (fun i => integral_comp_smul_sub_eq_of_translation (e i) hzero (htrans (e i) (b i).property))
  simpa only [sub_zero, hspan] using hh

/-- An original stationary map has derivative symmetry score tending to zero along
a blow-up sequence whose limiting map and defect are invariant along `L`. Total-energy homogeneity
is derived from the original stationary map. The defect hypothesis uses precisely
the manuscript's smooth compact tests. No symmetry conclusion is supplied as an
assumption on the approximating maps. -/
theorem tendsto_original_symmetryEnergy_of_pair_invariance
    {u : E → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (p : E)
    {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball p ρ ⊆ Ω)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hrlim : Tendsto r atTop (𝓝 0))
    {μ ν : Measure E} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hlocal : ∀ j : ℕ, ∃ (N : ℕ)
      (hus : ∀ i a, MemW1pWitness 2 (fun x => u (p + r (i + N) • x) a)
        (Metric.ball 0 ((j : ℝ) + 1))),
      ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
        Tendsto (fun i => ∫ x in Metric.ball 0 ((j : ℝ) + 1), weakEnergyDensity (hus i) x * φ x)
          atTop (𝓝 (∫ x, φ x ∂μ)))
    {v : E → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j : ℕ, ∀ a, MemW1pWitness 2 (fun x => v x a)
      (Metric.ball 0 ((j : ℝ) + 1)))
    (hdecomp : ∀ j : ℕ, ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
      (∫ x, φ x ∂μ) = (∫ x in Metric.ball 0 ((j : ℝ) + 1), weakEnergyDensity (hv j) x * φ x) +
        ∫ x, φ x ∂ν)
    (L : Submodule ℝ E)
    (hvinv : ∀ a ∈ L, (fun x => v (x + a)) =ᵐ[volume] v)
    (hνinv : ∀ a ∈ L, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, φ (x + a) ∂ν) = ∫ x, φ x ∂ν) :
    Tendsto (fun i => weakSymmetryEnergy hu L p (r i)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        IsQuantitativelySymmetric hu (Module.finrank ℝ L) ε p (r i) ∧ r i < 1 := by
  have hfull : Tendsto (fun i => weakSymmetryEnergy hu L p (r i)) atTop (𝓝 0) := by
    by_cases hd : 2 ≤ d
    · have hzero (φ : E → ℝ) (hc : Continuous φ) (hk : HasCompactSupport φ)
          (t : ℝ) (ht : 0 < t) :
          (∫ x, φ (t • x) ∂μ) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂μ :=
        h.integral_comp_smul_tangent_energy hd hΩ p hρ hball hr hrlim hlocal hc hk ht
      have htrans (a : E) (ha : a ∈ L) (φ : E → ℝ)
          (hc : Continuous φ) (hk : HasCompactSupport φ) :
          (∫ x, φ (x - a) ∂μ) = ∫ x, φ x ∂μ := by
        apply integral_totalEnergy_translate_of_pair_invariant hv a
          (by simpa only [add_comm] using hvinv a ha) ?_ hdecomp hc hk
        intro ψ hψ hψc
        apply integral_translate_eq_of_smooth_tests a ?_ hψ hψc
        intro η hη hηc
        simpa only [sub_eq_add_neg] using hνinv (-a) (L.neg_mem ha) η hη hηc
      have hloc8 := hlocal 7
      rw [show ((7 : ℕ) : ℝ) + 1 = 8 by norm_num] at hloc8
      obtain ⟨N₀, hus, htests⟩ := hloc8
      have htR : Tendsto (fun i => r (i + N₀) * 8) atTop (𝓝 0) := by
        simpa only [zero_mul, Function.comp_def] using
          (hrlim.comp (tendsto_add_atTop_nat N₀)).mul_const 8
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp htR).2 ρ hρ)
      let N := M + N₀
      have hsmall (i : ℕ) : r (i + N) * 8 ≤ ρ := by
        simpa only [N, Nat.add_assoc] using (hM (i + M) (Nat.le_add_left _ _)).le
      have hpre (i : ℕ) : Metric.ball (0 : E) 8 ⊆ (fun x => p + r (i + N) • x) ⁻¹' Ω :=
        ball_subset_blowup_domain p hball (hr _) (hsmall i)
      let hc (i : ℕ) (a : Fin n) :=
        ((hu a).compAddSmul p (hr (i + N)).ne').restrict Metric.isOpen_ball (hpre i)
      have hstat (i : ℕ) : IsDomainStationary (hc i) :=
        (h.compAddSmul p (hr (i + N)).ne').restrict
          (hΩ.preimage (by fun_prop)) Metric.isOpen_ball (hpre i)
      have htests' (φ : C_c(E, ℝ)) (hφ : tsupport φ ⊆ Metric.ball (0 : E) 8) :
          Tendsto (fun i => ∫ x in Metric.ball 0 8, weakEnergyDensity (hc i) x * φ x) atTop
            (𝓝 (∫ x, φ x ∂μ)) := by
        have ht := (htests φ hφ).comp (tendsto_add_atTop_nat M)
        apply ht.congr
        intro i
        apply integral_congr_ae
        have he := weakEnergyDensity_ae_eq Metric.isOpen_ball (hus (i + M)) (hc i)
          (Eventually.of_forall fun x => by simp only [N, Nat.add_assoc])
        filter_upwards [he] with x hx
        rw [hx]
      have hscore := tendsto_weakSymmetryEnergy_of_invariant_energy_limit
        (by omega : 0 < d) measurableSet_ball Metric.isBounded_ball hc hstat htests' L
        (Subset.refl _) hzero htrans
      have heq (i : ℕ) : weakSymmetryEnergy (hc i) L 0 1 =
          weakSymmetryEnergy hu L p (r (i + N)) := by
        simp only [hc, weakSymmetryEnergy_restrict]
        simpa only [smul_zero, add_zero, mul_one] using
          weakSymmetryEnergy_compAddSmul hu L p 0 (hr (i + N)) 1
      exact (tendsto_add_atTop_iff_nat N).mp (hscore.congr heq)
    · exact tendsto_weakSymmetryEnergy_of_dimension_le_one (by omega)
        hu L p hρ hball hr hrlim
  refine ⟨hfull, ?_⟩
  intro ε hε
  filter_upwards [(tendsto_order.mp hfull).2 ε hε,
    (tendsto_order.mp hrlim).2 (min ρ 1) (lt_min hρ zero_lt_one)] with i hi hri
  have hb : Metric.ball p (r i) ⊆ Ω :=
    (Metric.ball_subset_ball (lt_of_lt_of_le hri (min_le_left _ _)).le).trans hball
  exact ⟨⟨hr i, hb, L, rfl, hi⟩, hri.trans_le (min_le_right _ _)⟩

end DeGiorgi
