/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.Helpers.TimeDerivative
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CompactTimeRemainder

/-! The physical compact-parameter remainder, with the original cotangent topology. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [T2Space M] in
/-- Cauchy--Schwarz for the actual cometric, not a coordinate replacement norm. -/
theorem covPair_abs_le (h : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    |covPair h x α β| ≤ covNorm h x α * covNorm h x β := by
  let : NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
    (physicalCovectorMetricData h x).toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    (physicalCovectorMetricData h x).toInnerProductSpaceOfTopology
  have hc := abs_real_inner_le_norm α β
  change |(physicalCovectorMetricData h x).inner α β| ≤
    Real.sqrt ((physicalCovectorMetricData h x).inner α α) *
      Real.sqrt ((physicalCovectorMetricData h x).inner β β) at hc
  simpa only [physicalCovectorMetricData_inner, covNorm] using hc

/-- Jointly smooth coefficients vary uniformly in physical operator norm on a compact set. -/
theorem compact_physical_coefficient_difference (h : SmoothRiemannianMetric I M)
    (B : ℝ → (x : M) → (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x →L[ℝ] ℝ))
    {J : Set ℝ} {K : Set M} (hK : IsCompact K) {t : ℝ} (ht : t ∈ J) (hJ : IsOpen J)
    (hB : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.2 (B p.1 p.2)) (J ×ˢ (univ : Set M)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 t, ∀ x ∈ K, ∀ α,
      covNorm h x ((B q x - B t x) α) ≤ ε * covNorm h x α := by
  let : (x : M) → NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
    fun x => (physicalCovectorMetricData h x).toNormedAddCommGroupOfTopology
  let : (x : M) → InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    fun x => (physicalCovectorMetricData h x).toInnerProductSpaceOfTopology
  let : IsContinuousRiemannianBundle (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
    ⟨⟨fun x => (physicalCovectorMetricData h x).innerCLM,
      (physicalCovectorMetricData_smooth h).continuous, fun _ _ _ => rfl⟩⟩
  have hBt := hB.comp
    ((contMDiff_const (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ)) (c := t)).prodMk
      contMDiff_snd).contMDiffOn
    (show MapsTo (fun p : ℝ × M => (t, p.2)) (J ×ˢ (univ : Set M))
      (J ×ˢ (univ : Set M)) from fun _ _ => ⟨ht, mem_univ _⟩)
  have hneg := (contMDiffOn_const (I := 𝓘(ℝ, ℝ).prod I)
    (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul_bundle hBt
  have hsub := hB.add_bundle hneg
  have hc : ContinuousOn (fun p : ℝ × M => ‖B p.1 p.2 - B t p.2‖) (J ×ˢ K) := by
    have hn := hsub.continuousOn.hom_bundle_opNorm
    simpa only [neg_one_smul, sub_eq_add_neg] using
      hn.mono (prod_mono Subset.rfl (subset_univ K))
  obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod
    (f := fun q x => ‖B q x - B t x‖) hc ht (Metric.dist_mem_uniformity hε)
  have hvn : v ∈ 𝓝 t := by
    rwa [nhdsWithin_eq_nhds.mpr (hJ.mem_nhds ht)] at hv
  filter_upwards [hvn] with q hq
  intro x hx α
  have hb : ‖B q x - B t x‖ ≤ ε := by
    have he := hvu q hq x hx
    apply le_of_lt
    simpa only [Set.mem_ofPred_eq, sub_self, norm_zero, dist_zero_right, norm_norm] using he
  have hn (β : TangentSpace I x →L[ℝ] ℝ) : ‖β‖ = covNorm h x β := by
    change Real.sqrt ((physicalCovectorMetricData h x).inner β β) = _
    rw [physicalCovectorMetricData_inner]
    rfl
  simpa only [hn] using (B q x - B t x).le_of_opNorm_le hb α

private local instance dualNorm (x : M) : NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
private local instance dualSpace (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))
private local instance homNorm (x : M) :
    NormedAddCommGroup ((TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) :=
  inferInstanceAs (NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)))
private local instance homSpace (x : M) :
    NormedSpace ℝ ((TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) :=
  inferInstanceAs (NormedSpace ℝ ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)))

/-- Smooth bundle coefficients have a compact uniform remainder in the actual physical norm. -/
theorem cotangent_hom_first_remainder (h : SmoothRiemannianMetric I M)
    (B : ℝ → (x : M) → (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x →L[ℝ] ℝ))
    {J : Set ℝ} {K : Set M} (hK : IsCompact K) {t : ℝ} (ht : t ∈ J) (hJ : IsOpen J)
    (hB : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.2 (B p.1 p.2)) (J ×ˢ (univ : Set M)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ, |q - t| < δ → ∀ x ∈ K, ∀ α,
      covNorm h x (B q x α - B t x α - (q - t) • deriv (fun r => B r x) t α) ≤
        ε * |q - t| * covNorm h x α := by
  let dB := fun r (x : M) => deriv (fun s => B s x) r
  have hd : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.2 (dB p.1 p.2)) (J ×ˢ (univ : Set M)) := by
    intro p hp
    exact (cotangent_hom_time_deriv_smoothAt B
      (hB.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp))).contMDiffWithinAt
  have hv := compact_physical_coefficient_difference h dB hK ht hJ hd hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hv (hJ.mem_nhds ht))
  refine ⟨δ, hδ, ?_⟩
  intro q hq x hx α
  have hrball : ∀ r ∈ uIcc t q, r ∈ Metric.ball t δ := by
    intro r hr
    have hh := Real.dist_left_le_of_mem_uIcc hr
    rw [dist_comm t r, Real.dist_eq, dist_comm t q, Real.dist_eq] at hh
    exact lt_of_le_of_lt hh hq
  let err := fun r => B r x α - B t x α - (r - t) • dB t x α
  let ℓ : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((physicalCovectorBilin h x).flip (err q))
  have hl (β : TangentSpace I x →L[ℝ] ℝ) : ℓ β = covPair h x β (err q) :=
    physicalCovectorBilin_apply h x β (err q)
  have hder : ∀ r ∈ uIcc t q,
      HasDerivWithinAt (fun s => ℓ (err s)) (ℓ ((dB r x - dB t x) α)) (uIcc t q) r := by
    intro r hr
    have hc : ContDiffAt ℝ ∞ (fun s => B s x) r :=
      cotangent_hom_time_contDiffAt B (hB.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds
        (show (r, x) ∈ J ×ˢ (univ : Set M) from
          ⟨(hball (hrball r hr)).2, mem_univ x⟩)))
    have ha : HasDerivAt (fun s => B s x α) (dB r x α) r := by
      simpa only [map_zero, add_zero] using
        ((hc.differentiableAt (by norm_num)).hasDerivAt.clm_apply (hasDerivAt_const r α))
    have he : HasDerivAt err ((dB r x - dB t x) α) r := by
      simpa only [id_eq, one_smul, _root_.sub_apply] using
        ((ha.sub_const (B t x α)).fun_sub
          (((hasDerivAt_id r).sub_const t).smul_const (dB t x α)))
    exact (ℓ.hasFDerivAt.comp_hasDerivAt r he).hasDerivWithinAt
  have hb : ∀ r ∈ uIcc t q,
      ‖ℓ ((dB r x - dB t x) α)‖ ≤ ε * covNorm h x α * covNorm h x (err q) := by
    intro r hr
    rw [Real.norm_eq_abs, hl]
    exact (covPair_abs_le h x _ _).trans
      (mul_le_mul_of_nonneg_right ((hball (hrball r hr)).1 x hx α) (Real.sqrt_nonneg _))
  have he := (convex_uIcc t q).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hb left_mem_uIcc right_mem_uIcc
  have he' : covPair h x (err q) (err q) ≤
      (ε * covNorm h x α * covNorm h x (err q)) * |q - t| := by
    have he0 : err t = 0 := by simp only [err, sub_self, zero_smul]
    rw [he0, map_zero, sub_zero, Real.norm_eq_abs, hl,
      abs_of_nonneg (covPair_nonneg h x (err q))] at he
    exact he
  have hz : 0 ≤ covNorm h x (err q) := Real.sqrt_nonneg _
  change covNorm h x (err q) ≤ ε * |q - t| * covNorm h x α
  by_cases hzero : covNorm h x (err q) = 0
  · rw [hzero]
    exact mul_nonneg (mul_nonneg hε.le (abs_nonneg _)) (Real.sqrt_nonneg _)
  · have hpos : 0 < covNorm h x (err q) := lt_of_le_of_ne hz (Ne.symm hzero)
    apply le_of_mul_le_mul_right (a0 := hpos)
    calc
      covNorm h x (err q) * covNorm h x (err q) = covPair h x (err q) (err q) := by
        simpa only [covNorm, pow_two] using Real.sq_sqrt (covPair_nonneg h x (err q))
      _ ≤ (ε * covNorm h x α * covNorm h x (err q)) * |q - t| := he'
      _ = (ε * |q - t| * covNorm h x α) * covNorm h x (err q) := by ring

/-- The approved uniform physical remainder is produced from the original smooth Ricci family. -/
theorem uniformRemainderContract [SigmaCompactSpace M] {D : RealTimeInterval} :
    UniformRemainderContract (I := I) (M := M) (D := D) := by
  intro S hS h K hK t ht ε hε
  obtain ⟨δ, hδ, hb⟩ := cotangent_hom_first_remainder h
    (fun r => covCoefficientCLM h (S.base.metric r)) hK ht D.regular_isOpen
    (covCoefficient_family_smooth S hS h) hε
  refine ⟨δ, hδ, ?_⟩
  intro q hq x hx α
  simpa only [covCoefficientCLM_apply, covCoefficientDotCLM_apply S hS h ht] using hb q hq x hx α

end Pro.MovingMass
