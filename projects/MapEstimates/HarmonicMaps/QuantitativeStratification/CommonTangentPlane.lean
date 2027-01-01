/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.MovingFrameEnergy
import HarmonicMaps.QuantitativeStratification.SpecifiedTangentSymmetry
import HarmonicMaps.QuantitativeStratification.StratumRectifiability
import HarmonicMaps.MeasureTheory.LipschitzImageSampling
import HarmonicMaps.Analysis.Sobolev.UniformEnergyDrops

/-!
# One plane for every prescribed sequence and every specified tangent pair
-/

section

open Set Filter Metric MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- A finite-Hausdorff-mass set with a genuine countable Lipschitz cover has,
at almost every point, one plane chosen before every prescribed blow-up
sequence. The actual tangential energy vanishes along this plane on every
fixed ball, and every specified literal tangent pair is symmetric on it.
No tangent pair is replaced or extracted by this theorem. -/
theorem IsDomainStationary.ae_exists_common_tangent_plane_of_lipschitz_cover
    {d n k : ℕ} {Ω U S : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hU : MeasurableSet U) {ρ : ℝ} (hρ : 0 < ρ)
    (hsource : ∀ x ∈ U, ball x ρ ⊆ Ω) (hSU : S ⊆ U)
    (hSfin : (Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))) S ≠ ∞)
    (f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ i, ∃ C : ℝ≥0, LipschitzWith C (f i))
    (hcover : (Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))) (S \ ⋃ i, range (f i)) = 0) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))), x ∈ S →
      ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
        (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), Tendsto r atTop (𝓝 0) →
          ∀ R : ℝ, 0 < R → Tendsto
            (fun i => ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
              weakTangentialEnergyDensity
                (fun a => (hu a).compAddSmul x (hr i).ne') P z) atTop (𝓝 0)) ∧
        ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
          (ν : Measure (EuclideanSpace ℝ (Fin d))),
          IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν := by
  classical
  let m : Measure (EuclideanSpace ℝ (Fin d)) := Measure.hausdorffMeasure (k : ℝ)
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := m.restrict S
  have hμU : μ U = m S := by
    change m.restrict S U = m S
    rw [Measure.restrict_apply hU, inter_eq_right.mpr hSU]
  have hμUfin : μ U ≠ ∞ := by
    rw [hμU]
    exact hSfin
  obtain ⟨G, _hG, hmiss, hunif⟩ :=
    hstat.exists_countable_cover_uniform_regularized_doubling_drop
      hΩ.measurableSet hΩb hρ hsource μ hU hμUfin
  have hgoodμ : ∀ᵐ x ∂μ, x ∈ U → x ∈ ⋃ j, G j := by
    apply ae_iff.mpr
    have heq : {x | ¬(x ∈ U → x ∈ ⋃ j, G j)} = U \ ⋃ j, G j := by
      ext x
      change (¬(x ∈ U → x ∈ ⋃ j, G j)) ↔ (x ∈ U ∧ x ∉ ⋃ j, G j)
      tauto
    rw [heq]
    exact hmiss
  have hgood : ∀ᵐ x ∂m, x ∈ S → x ∈ U → x ∈ ⋃ j, G j :=
    ae_imp_of_ae_restrict hgoodμ
  have hcovered : ∀ᵐ x ∂m, x ∈ S → x ∈ ⋃ i, range (f i) := by
    apply ae_iff.mpr
    have heq : {x | ¬(x ∈ S → x ∈ ⋃ i, range (f i))} =
        S \ ⋃ i, range (f i) := by
      ext x
      change (¬(x ∈ S → x ∈ ⋃ i, range (f i))) ↔
        (x ∈ S ∧ x ∉ ⋃ i, range (f i))
      tauto
    rw [heq]
    exact hcover
  choose C hC using hf
  have hcharts := ae_all_iff.mpr fun i =>
    (hC i).ae_all_preimages_with_prescribed_scale_samples (fun j => S ∩ G j)
  simp only [finrank_euclideanSpace_fin] at hcharts
  filter_upwards [hgood, hcovered, hcharts] with x hxgood hxcover hxcharts
  intro hxS
  obtain ⟨j, hxG⟩ := mem_iUnion.mp (hxgood hxS (hSU hxS))
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hxcover hxS)
  obtain ⟨a, hax⟩ := hxi
  obtain ⟨_hdiff, hinj, hsamples⟩ := hxcharts i a hax
  let P : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.range (fderiv ℝ (f i) a).toLinearMap
  have hPk : Module.finrank ℝ P = k := by
    change Module.finrank ℝ (LinearMap.range (fderiv ℝ (f i) a).toLinearMap) = k
    simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_range_of_inj hinj
  have hPdim : Module.finrank ℝ P = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) :=
    LinearMap.finrank_range_of_inj hinj
  let e : OrthonormalBasis
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))) ℝ P :=
    (stdOrthonormalBasis ℝ P).reindex (finCongr hPdim)
  have htan (r : ℕ → ℝ) (hr : ∀ l, 0 < r l) (hrlim : Tendsto r atTop (𝓝 0))
      (R : ℝ) (hR : 0 < R) : Tendsto
      (fun l => ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        weakTangentialEnergyDensity
          (fun b => (hu b).compAddSmul x (hr l).ne') P z) atTop (𝓝 0) := by
    obtain ⟨y, hy, hframe⟩ := hsamples j ⟨hxS, hxG⟩
      (fun l => (e l : EuclideanSpace ℝ (Fin d)))
      (fun l => (e l).property) r hr hrlim
    have hdrop (l : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))) : Tendsto (fun q =>
        regularizedDirichletEnergy hu (y q l) (2 * (R + 2) * r q) -
          regularizedDirichletEnergy hu (y q l) ((R + 2) * r q)) atTop (𝓝 0) := by
      have hsmall : Tendsto (fun q => (R + 2) * r q) atTop (𝓝 0) := by
        simpa only [mul_zero] using hrlim.const_mul (R + 2)
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨δ, hδ, _hδρ, hδdrop⟩ := hunif j ε hε
      filter_upwards [hsmall.eventually (gt_mem_nhds hδ)] with q hq
      have hspos : 0 < (R + 2) * r q :=
        mul_pos (by linarith only [hR]) (hr q)
      obtain ⟨hnonneg, hlt⟩ := hδdrop (y q l) (hy q l).2
        ((R + 2) * r q) hspos hq.le
      have hmetric : dist
          (regularizedDirichletEnergy hu (y q l) (2 * ((R + 2) * r q)) -
            regularizedDirichletEnergy hu (y q l) ((R + 2) * r q)) 0 < ε := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hlt
      simpa only [mul_assoc] using hmetric
    exact hstat.tendsto_tangential_blowup_zero_of_moving_frame_drops
      hd hΩ.measurableSet x hρ (hsource x (hSU hxS)) hr hrlim P e y hframe hR hdrop
  refine ⟨P, hPk, htan, ?_⟩
  intro v ν hpair
  exact hstat.isSymmetricPairOn_of_all_tangential_blowup_energy
    hd hΩ x hρ (hsource x (hSU hxS)) P htan hpair

end DeGiorgi
end

end

section
/-!
# Common planes from a countable Lipschitz cover without a mass assumption
-/

open Set Filter Metric MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- Countable rectifiability alone supplies the finite-mass pieces needed by
the common-plane theorem. The resulting plane precedes every prescribed
shrinking sequence and every specified actual tangent pair. -/
theorem IsDomainStationary.ae_exists_common_tangent_plane_of_countable_lipschitz_cover
    {d n k : ℕ} {Ω U S : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hU : MeasurableSet U) {ρ : ℝ} (hρ : 0 < ρ)
    (hsource : ∀ x ∈ U, ball x ρ ⊆ Ω) (hSU : S ⊆ U)
    (f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ i, ∃ C : ℝ≥0, LipschitzWith C (f i))
    (hcover : (Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))) (S \ ⋃ i, range (f i)) = 0) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))), x ∈ S →
      ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
        (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), Tendsto r atTop (𝓝 0) →
          ∀ R : ℝ, 0 < R → Tendsto
            (fun i => ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
              weakTangentialEnergyDensity
                (fun a => (hu a).compAddSmul x (hr i).ne') P z) atTop (𝓝 0)) ∧
        ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
          (ν : Measure (EuclideanSpace ℝ (Fin d))),
          IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν := by
  classical
  let m : Measure (EuclideanSpace ℝ (Fin d)) := Measure.hausdorffMeasure (k : ℝ)
  let T (i N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    S ∩ f i '' closedBall (0 : EuclideanSpace ℝ (Fin k)) ((N : ℝ) + 1)
  choose C hC using hf
  have hfinite (i N : ℕ) : m (T i N) ≠ ∞ := by
    have hparameter : (Measure.hausdorffMeasure (k : ℝ) :
        Measure (EuclideanSpace ℝ (Fin k)))
        (closedBall (0 : EuclideanSpace ℝ (Fin k)) ((N : ℝ) + 1)) < ∞ := by
      simpa only [finrank_euclideanSpace_fin] using
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) ((N : ℝ) + 1)).measure_lt_top
          (μ := (Measure.hausdorffMeasure
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ) :
              Measure (EuclideanSpace ℝ (Fin k))))
    have hcoeff : (C i : ℝ≥0∞) ^ (k : ℝ) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg k) ENNReal.coe_ne_top
    apply ne_of_lt
    calc
      m (T i N) ≤ m (f i ''
          closedBall (0 : EuclideanSpace ℝ (Fin k)) ((N : ℝ) + 1)) :=
        measure_mono inter_subset_right
      _ ≤ (C i : ℝ≥0∞) ^ (k : ℝ) *
          (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin k)))
            (closedBall (0 : EuclideanSpace ℝ (Fin k)) ((N : ℝ) + 1)) :=
        (hC i).hausdorffMeasure_image_le (Nat.cast_nonneg k) _
      _ < ∞ := ENNReal.mul_lt_top hcoeff hparameter
  have hpiececover (i N : ℕ) : m (T i N \ ⋃ j, range (f j)) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left inter_subset_left) hcover
  have hpieces (i N : ℕ) :=
    hstat.ae_exists_common_tangent_plane_of_lipschitz_cover hd hΩ hΩb hU hρ
      hsource (inter_subset_left.trans hSU) (hfinite i N) f (fun j => ⟨C j, hC j⟩) (hpiececover i N)
  have hall := ae_all_iff.mpr fun i => ae_all_iff.mpr fun N => hpieces i N
  have hcovered : ∀ᵐ x ∂m, x ∈ S → x ∈ ⋃ i, range (f i) := by
    apply ae_iff.mpr
    have heq : {x | ¬(x ∈ S → x ∈ ⋃ i, range (f i))} =
        S \ ⋃ i, range (f i) := by
      ext x
      change (¬(x ∈ S → x ∈ ⋃ i, range (f i))) ↔
        (x ∈ S ∧ x ∉ ⋃ i, range (f i))
      tauto
    rw [heq]
    exact hcover
  filter_upwards [hall, hcovered] with x hxall hxcovered
  intro hxS
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hxcovered hxS)
  obtain ⟨a, hax⟩ := hxi
  obtain ⟨N, hN⟩ := exists_nat_gt ‖a‖
  have ha : a ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) ((N : ℝ) + 1) := by
    rw [mem_closedBall, dist_zero_right]
    linarith only [hN]
  exact hxall i N ⟨hxS, a, ha, hax⟩

end DeGiorgi
end

end

section
/-!
# A common plane on any countably Lipschitz covered interior set
-/

open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- On a bounded open source, every actual countably Lipschitz covered set
has almost everywhere one rank-k plane chosen before every prescribed
shrinking sequence and every specified tangent pair. No total mass bound
or uniform source margin for the whole set is needed. -/
theorem IsDomainStationary.ae_exists_common_tangent_plane_on_open_of_lipschitz_cover
    {d n k : ℕ} {Ω S : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hSΩ : S ⊆ Ω)
    (f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (hf : ∀ i, ∃ C : ℝ≥0, LipschitzWith C (f i))
    (hcover : (Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))) (S \ ⋃ i, range (f i)) = 0) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))), x ∈ S →
      ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
        (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), Tendsto r atTop (𝓝 0) →
          ∀ R : ℝ, 0 < R → Tendsto
            (fun i => ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) R,
              weakTangentialEnergyDensity
                (fun a => (hu a).compAddSmul x (hr i).ne') P z) atTop (𝓝 0)) ∧
        ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
          (ν : Measure (EuclideanSpace ℝ (Fin d))),
          IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν := by
  classical
  have hrad (p : Ω) : ∃ R : ℝ, 0 < R ∧
      ball (p : EuclideanSpace ℝ (Fin d)) (2 * R) ⊆ Ω := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ p p.2
    refine ⟨ρ / 2, by positivity, ?_⟩
    have heq : 2 * (ρ / 2) = ρ := by ring
    simpa only [heq] using hball
  choose R hR hsource using hrad
  let U (p : Ω) : Set (EuclideanSpace ℝ (Fin d)) := ball p (R p)
  have hcoverΩ : Ω ⊆ ⋃ p : Ω, U p := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hR _)⟩
  obtain ⟨J, hJ, hJcover⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
    U (fun _ => isOpen_ball) hcoverΩ
  let : Countable J := hJ.to_subtype
  have hmargin (p : J) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ U p.1) :
      ball x (R p.1) ⊆ Ω := by
    apply Subset.trans ?_ (hsource p.1)
    intro y hy
    change dist y (p.1 : EuclideanSpace ℝ (Fin d)) < 2 * R p.1
    have hxp : dist x (p.1 : EuclideanSpace ℝ (Fin d)) < R p.1 := hx
    have hyx : dist y x < R p.1 := hy
    exact (dist_triangle y x p.1).trans_lt (by linarith only [hxp, hyx])
  have hpieces (p : J) :=
    hstat.ae_exists_common_tangent_plane_of_countable_lipschitz_cover
      hd hΩ hΩb measurableSet_ball (hR p.1) (hmargin p)
      (inter_subset_right : S ∩ U p.1 ⊆ U p.1) f hf
      (measure_mono_null (sdiff_subset_sdiff_left inter_subset_left) hcover)
  have hall := ae_all_iff.mpr hpieces
  filter_upwards [hall] with x hx
  intro hxS
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hJcover (hSΩ hxS))
  exact hx ⟨p, hp⟩ ⟨hxS, hxp⟩

end DeGiorgi
end

end
