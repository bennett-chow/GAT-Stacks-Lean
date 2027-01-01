/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RadialDilation
import HarmonicMaps.Analysis.Sobolev.IntrinsicComposition
import HarmonicMaps.MeasureTheory.BallIntegral
import HarmonicMaps.MeasureTheory.ContinuousCompactTarget
import DifferentialGeometry.Analysis.Calculus.Manifold.LipschitzApproximation
import DifferentialGeometry.Geometry.Metric.Distance.Lipschitz
import DifferentialGeometry.Analysis.Integration.Integral.MeanSquareDeviation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Intrinsic radial dilation and inner-to-outer distance transfer

Smooth intrinsic approximations and actual scalar Sobolev compositions give
the fixed-target-point radial estimate on the exact open ball B2. Exhaustion
and dominated convergence retain the original embedded weak differential.
The same-point B1-to-B2 average estimate uses an exact dilation identity.
Constants do not use an ambient Lipschitz bound for intrinsic distance.

The source is Euclidean and the target compact and connected. These estimates
do not assert intrinsic epsilon regularity or a curved-source radial theorem.
-/

section
noncomputable section
open Filter MeasureTheory Set Metric
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Manifold Topology NNReal

namespace DeGiorgi

variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N] {n : ℕ}
local notation "F" => EuclideanSpace ℝ (Fin n)

/-- The actual intrinsic differential bound for a smooth scalar target
function gives radial dilation on the exact open B2, with the original
coordinate weak differential and no ambient extension constant. -/
theorem isometric_scalar_radial_dilation
    {g : SmoothRiemannianMetric I N} {e : N → F}
    (he : IsRiemannianIsometricImmersion g (euclideanMetric (E := F)) e)
    (hemb : _root_.Topology.IsEmbedding e) {f : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {L : ℝ≥0}
    (hdf : ∀ p (w : TangentSpace I p),
      |(show ℝ from mfderiv I 𝓘(ℝ) f p w)| ≤ (L : ℝ) * Real.sqrt (g.inner p w w))
    (v : X → N) (hu : ∀ a, MemW1pWitness 2 (fun x => e (v x) a) (ball (0 : X) 2)) :
    IntegrableOn (fun x => (f (v x) - f (v ((1 / 2 : ℝ) • x))) ^ 2) (ball (0 : X) 2) ∧
    (∫ x in ball (0 : X) 2, (f (v x) - f (v ((1 / 2 : ℝ) • x))) ^ 2) ≤
      (2 : ℝ) ^ d * (L : ℝ) ^ 2 *
        ∫ x in ball (0 : X) 2, ‖weakDifferential hu x x‖ ^ 2 := by
  let : Nonempty N := ⟨v 0⟩
  let μ : Measure X := volume.restrict (ball (0 : X) 2)
  let : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using
      measure_ball_lt_top (μ := (volume : Measure X)) (x := 0) (r := 2)⟩
  obtain ⟨_r, _U, T, _C, _hU, _heU, _hr, _hleft, hT, hTc, _hTeq,
      _hC0, _hC, hTf, _hdir⟩ := he.exists_compact_scalar_extension hemb hf hdf
  obtain ⟨B, hB⟩ := hT.continuous.bounded_above_of_compact_support hTc
  have hum : MemLp (fun x => e (v x)) 2 μ := MemLp.of_eval_piLp fun a => (hu a).memLp
  have hfm : MemLp (fun x => f (v x)) 2 μ := by
    have hm : MemLp (fun x => T (e (v x))) 2 μ :=
      MemLp.of_bound (hT.continuous.comp_aestronglyMeasurable hum.aestronglyMeasurable) B
        (Eventually.of_forall fun x => hB (e (v x)))
    simpa only [hTf] using hm
  have hFi := (hfm.sub (hfm.comp_smul_ball
    (a := (1 / 2 : ℝ)) (by norm_num))).integrable_sq
  have hGi : IntegrableOn (fun x => ‖weakDifferential hu x x‖ ^ 2)
      (ball (0 : X) 2) := by
    simpa only [IntegrableOn, sub_zero] using!
      (memLp_weakDifferential_apply_sub hu isBounded_ball (0 : X)).norm.integrable_sq
  refine ⟨hFi, integral_ball_le_mul_integral_ball_of_closedBall
    (C := (2 : ℝ) ^ d * (L : ℝ) ^ 2) hFi hGi ?_⟩
  intro R hR
  let a : ℝ := (R + 2) / 2
  have hRa : closedBall (0 : X) R ⊆ ball (0 : X) a :=
    closedBall_subset_ball (by dsimp only [a]; linarith)
  have ha2 : closedBall (0 : X) a ⊆ ball (0 : X) 2 :=
    closedBall_subset_ball (by dsimp only [a]; linarith)
  obtain ⟨_T, _C, _hT, _hTc, _hC0, _hC, _hTf, hv, _hchain, hbound⟩ :=
    exists_compact_isometric_scalar_composition he hemb hf hdf isOpen_ball v hu ha2
  have hgrad : ∀ᵐ x ∂volume.restrict (closedBall (0 : X) R),
      (inner ℝ (hv.weakGrad x) x) ^ 2 ≤ (L : ℝ) ^ 2 * ‖weakDifferential hu x x‖ ^ 2 := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hRa) hbound] with x hx
    have hh := pow_le_pow_left₀ (abs_nonneg (inner ℝ (hv.weakGrad x) x)) (hx x) 2
    simpa only [sq_abs, mul_pow] using hh
  have hGclosed : IntegrableOn
      (fun x => (L : ℝ) ^ 2 * ‖weakDifferential hu x x‖ ^ 2) (closedBall (0 : X) R) :=
    (hGi.const_mul ((L : ℝ) ^ 2)).mono_measure
      (Measure.restrict_mono_set volume (closedBall_subset_ball hR))
  have hgradm : AEStronglyMeasurable (fun x => (inner ℝ (hv.weakGrad x) x) ^ 2)
      (volume.restrict (closedBall (0 : X) R)) :=
    ((hv.weakGrad_memLp.aestronglyMeasurable.inner
      continuous_id.aestronglyMeasurable).pow 2).mono_measure
        (Measure.restrict_mono_set volume hRa)
  have hgradi : IntegrableOn (fun x => (inner ℝ (hv.weakGrad x) x) ^ 2)
      (closedBall (0 : X) R) :=
    hGclosed.mono' hgradm (hgrad.mono fun x hx => by
      simpa only [Real.norm_eq_abs, abs_sq] using hx)
  calc
    _ ≤ (2 : ℝ) ^ d * ∫ x in closedBall (0 : X) R,
        (inner ℝ (hv.weakGrad x) x) ^ 2 :=
      hv.integral_sq_sub_half_smul_closedBall_le isOpen_ball hRa
    _ ≤ (2 : ℝ) ^ d * ∫ x in closedBall (0 : X) R,
        (L : ℝ) ^ 2 * ‖weakDifferential hu x x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hgradi hGclosed hgrad) (by positivity)
    _ = _ := by rw [integral_const_mul]; ring

end DeGiorgi
end

end

section
noncomputable section
open Filter MeasureTheory Set Metric
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Manifold Topology NNReal ENNReal

namespace DeGiorgi

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N] [PreconnectedSpace N]
  {d n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)

/-- The real value of the actual intrinsic distance to the same target
point obeys radial dilation on open B2. Its finiteness follows from the
connected target. The right side uses the original coordinate weak
differential, and the constant is independent of the embedding. -/
theorem intrinsic_distance_radial_dilation
    {g : SmoothRiemannianMetric I N} {e : N → F}
    (he : IsRiemannianIsometricImmersion g (euclideanMetric (E := F)) e)
    (hemb : _root_.Topology.IsEmbedding e) (p : N)
    (v : X → N) (hu : ∀ a, MemW1pWitness 2 (fun x => e (v x) a) (ball (0 : X) 2)) :
    IntegrableOn (fun x => ((riemannianEDistOf g p (v x)).toReal -
      (riemannianEDistOf g p (v ((1 / 2 : ℝ) • x))).toReal) ^ 2) (ball (0 : X) 2) ∧
    (∫ x in ball (0 : X) 2, ((riemannianEDistOf g p (v x)).toReal -
      (riemannianEDistOf g p (v ((1 / 2 : ℝ) • x))).toReal) ^ 2) ≤
      (2 : ℝ) ^ d * ∫ x in ball (0 : X) 2, ‖weakDifferential hu x x‖ ^ 2 := by
  classical
  let : _root_.T2Space N := hemb.t2Space
  let : Nonempty N := ⟨p⟩
  let ρ (q : N) : ℝ := (riemannianEDistOf g p q).toReal
  have hρLip : ∀ q r, edist (ρ q) (ρ r) ≤ (1 : ℝ≥0∞) * riemannianEDistOf g q r := by
    intro q r
    simpa only [one_mul] using
      DifferentialGeometry.Geometry.Metric.riemannianDistance_toReal_lipschitz g p q r
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hεpos (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  have hεle (j : ℕ) : ε j ≤ 1 := by
    dsimp only [ε]
    apply (div_le_one (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr
    exact le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hεlim : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have happ : ∀ j : ℕ, ∃ f : N → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ univ ∧
      (∀ q, |f q - ρ q| < ε j) ∧
      ∀ q (w : TangentSpace I q),
        |(show ℝ from mfderiv I 𝓘(ℝ) f q w)| ≤
          (1 + ε j) * Real.sqrt (g.inner q w w) := by
    intro j
    exact exists_contMDiff_approximation_of_lipschitz_hasCompactSupport
      (L := (1 : ℝ≥0)) g hρLip (HasCompactSupport.of_compactSpace ρ)
      isOpen_univ (subset_univ _) (hεpos j)
  choose f hf hfc _hfsub herr hdf using happ
  let L (j : ℕ) : ℝ≥0 := ⟨1 + ε j, add_nonneg (by norm_num) (hεpos j).le⟩
  have hrad (j : ℕ) := isometric_scalar_radial_dilation he hemb (hf j)
    (L := L j) (hdf j) v hu
  let μ : Measure X := volume.restrict (ball (0 : X) 2)
  let : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using
      measure_ball_lt_top (μ := (volume : Measure X)) (x := 0) (r := 2)⟩
  let densitySeq (j : ℕ) (x : X) : ℝ := (f j (v x) - f j (v ((1 / 2 : ℝ) • x))) ^ 2
  let densityLimit (x : X) : ℝ := (ρ (v x) - ρ (v ((1 / 2 : ℝ) • x))) ^ 2
  have hmeas (j : ℕ) : AEStronglyMeasurable (densitySeq j) μ := (hrad j).1.aestronglyMeasurable
  have hflim (q : N) : Tendsto (fun j => f j q) atTop (𝓝 (ρ q)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun j => norm_nonneg (f j q - ρ q))
      (fun j => by simpa only [Real.norm_eq_abs] using (herr j q).le) hεlim
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => densitySeq j x) atTop (𝓝 (densityLimit x)) :=
    Eventually.of_forall fun x => ((hflim (v x)).sub (hflim (v ((1 / 2 : ℝ) • x)))).pow 2
  obtain ⟨C, hC⟩ := (hf 0).continuous.bounded_above_of_compact_support (hfc 0)
  let B : ℝ := max C 0 + 2
  have hρbound (q : N) : |ρ q| ≤ max C 0 + 1 := by
    have ht := abs_add_le (ρ q - f 0 q) (f 0 q)
    rw [sub_add_cancel] at ht
    have hd : |ρ q - f 0 q| ≤ 1 := by
      rw [abs_sub_comm]
      exact (herr 0 q).le.trans (hεle 0)
    have hc : |f 0 q| ≤ C := by simpa only [Real.norm_eq_abs] using hC q
    linarith [le_max_left C 0]
  have hfbound (j : ℕ) (q : N) : |f j q| ≤ B := by
    have ht := abs_add_le (f j q - ρ q) (ρ q)
    rw [sub_add_cancel] at ht
    have hd := (herr j q).le.trans (hεle j)
    dsimp only [B]
    linarith [hρbound q]
  have hsquare : ∀ a b : ℝ, |a| ≤ B → |b| ≤ B → ‖(a - b) ^ 2‖ ≤ (2 * B) ^ 2 := by
    intro a b ha hb
    have hab : |a - b| ≤ 2 * B := (abs_sub a b).trans (by linarith)
    have hs := pow_le_pow_left₀ (abs_nonneg (a - b)) hab 2
    simpa only [norm_pow, Real.norm_eq_abs] using hs
  have hbound (j : ℕ) : ∀ᵐ x ∂μ, ‖densitySeq j x‖ ≤ (2 * B) ^ 2 :=
    Eventually.of_forall fun x => hsquare _ _ (hfbound j _) (hfbound j _)
  have hboundLimit : ∀ᵐ x ∂μ, ‖densityLimit x‖ ≤ (2 * B) ^ 2 := by
    apply Eventually.of_forall
    intro x
    apply hsquare
    · exact (hρbound _).trans (by dsimp only [B]; linarith)
    · exact (hρbound _).trans (by dsimp only [B]; linarith)
  have hFi : Integrable densityLimit μ :=
    (integrable_const ((2 * B) ^ 2)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim) hboundLimit
  have hInt := tendsto_integral_of_dominated_convergence (fun _ : X => (2 * B) ^ 2)
    hmeas (integrable_const _) hbound hlim
  have hright : Tendsto
      (fun j => (2 : ℝ) ^ d * (L j : ℝ) ^ 2 *
        ∫ x in ball (0 : X) 2, ‖weakDifferential hu x x‖ ^ 2)
      atTop (𝓝 ((2 : ℝ) ^ d *
        ∫ x in ball (0 : X) 2, ‖weakDifferential hu x x‖ ^ 2)) := by
    have hh := (((tendsto_const_nhds (x := (1 : ℝ))).add hεlim).pow 2).const_mul
      ((2 : ℝ) ^ d)
    change Tendsto (fun j => (2 : ℝ) ^ d * (1 + ε j) ^ 2 *
      ∫ x in ball (0 : X) 2, ‖weakDifferential hu x x‖ ^ 2) _ _
    simpa only [add_zero, one_pow, mul_one] using
      hh.mul_const (∫ x in ball (0 : X) 2, ‖weakDifferential hu x x‖ ^ 2)
  exact ⟨hFi, le_of_tendsto_of_tendsto hInt hright
    (Eventually.of_forall fun j => (hrad j).2)⟩

/-- The averaged intrinsic radial estimate retains the same target point
and the same actual coordinate Sobolev witness on B2. -/
theorem average_intrinsic_distance_radial_dilation
    {g : SmoothRiemannianMetric I N} {e : N → F}
    (he : IsRiemannianIsometricImmersion g (euclideanMetric (E := F)) e)
    (hemb : _root_.Topology.IsEmbedding e) (p : N)
    (v : X → N) (hu : ∀ a, MemW1pWitness 2 (fun x => e (v x) a) (ball (0 : X) 2)) :
    (⨍ x in ball (0 : X) 2, ((riemannianEDistOf g p (v x)).toReal -
      (riemannianEDistOf g p (v ((1 / 2 : ℝ) • x))).toReal) ^ 2) ≤
      (2 : ℝ) ^ d * ⨍ x in ball (0 : X) 2, ‖weakDifferential hu x x‖ ^ 2 := by
  have h := (intrinsic_distance_radial_dilation he hemb p v hu).2
  let μ : Measure X := volume.restrict (ball (0 : X) 2)
  have hm := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (μ.real univ)⁻¹ from inv_nonneg.mpr measureReal_nonneg)
  simp only [average_eq, smul_eq_mul]
  convert hm using 1
  ring

end DeGiorgi
end

end

noncomputable section
open Bundle Filter Function Manifold MeasureTheory Set Metric
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Manifold Topology NNReal ENNReal BoundedContinuousFunction

namespace DeGiorgi

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N] [PreconnectedSpace N] {d n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Same-point intrinsic square-distance transfer from B1 to B2. The
distance composition is proved genuinely L2, and the radial term is the
original embedded map's weak differential. The given embedding supplies
Hausdorffness; the fixed target point supplies nonemptiness. -/
theorem intrinsic_distance_sq_ball_two_le_inner_add_radial
    {g : SmoothRiemannianMetric I N} {e : N → F}
    (he : IsRiemannianIsometricImmersion g (euclideanMetric (E := F)) e)
    (hemb : _root_.Topology.IsEmbedding e) (p : N)
    (v : X → N) (hu : ∀ a, MemW1pWitness 2 (fun x => e (v x) a) (ball (0 : X) 2)) :
    MemLp (fun x => (riemannianEDistOf g p (v x)).toReal) 2
      (volume.restrict (ball (0 : X) 2)) ∧
    (⨍ x in ball (0 : X) 2, (riemannianEDistOf g p (v x)).toReal ^ 2) ≤
      2 * (⨍ x in ball (0 : X) 1, (riemannianEDistOf g p (v x)).toReal ^ 2) +
        2 * (2 : ℝ) ^ d * ⨍ x in ball (0 : X) 2, ‖weakDifferential hu x x‖ ^ 2 := by
  let : _root_.T2Space N := hemb.t2Space
  let : Nonempty N := ⟨p⟩
  let ρ (q : N) : ℝ := (riemannianEDistOf g p q).toReal
  have hρc : Continuous ρ := by
    let : Bundle.RiemannianBundle (TangentSpace I : N → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace I : N → Type _) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    let : PseudoEMetricSpace N := .ofRiemannianMetric I N
    have hLip : LipschitzWith 1 ρ := by
      intro q r
      change edist ((riemannianEDistOf g p q).toReal)
        ((riemannianEDistOf g p r).toReal) ≤ (1 : ℝ≥0∞) * riemannianEDistOf g q r
      simpa only [one_mul] using
        DifferentialGeometry.Geometry.Metric.riemannianDistance_toReal_lipschitz g p q r
    exact hLip.continuous
  let μ : Measure X := volume.restrict (ball (0 : X) 2)
  let : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using
      measure_ball_lt_top (μ := (volume : Measure X)) (x := 0) (r := 2)⟩
  have hum : MemLp (fun x => e (v x)) 2 μ := MemLp.of_eval_piLp fun a => (hu a).memLp
  have hdist : MemLp (fun x => ρ (v x)) 2 μ :=
    memLp_comp_continuous_of_compact_isClosedEmbedding
      (he.continuous.isClosedEmbedding hemb.injective) hum.aestronglyMeasurable hρc 2
  have hinner : MemLp (fun x => ρ (v x)) 2
      (volume.restrict (ball (0 : X) 1)) :=
    hdist.mono_measure (Measure.restrict_mono_set volume (ball_subset_ball (by norm_num)))
  have hpre : (fun x : X => (0 : X) + (1 / 2 : ℝ) • x) ⁻¹' ball (0 : X) 1 =
      ball (0 : X) 2 := by
    convert preimage_add_smul_ball (0 : X) (0 : X)
      (by norm_num : (0 : ℝ) < 1 / 2) 2 using 1
    norm_num
  have hhalf : MemLp (fun x => ρ (v ((1 / 2 : ℝ) • x))) 2 μ := by
    have hh := hinner.comp_add_smul (0 : X) (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [hpre] at hh
    simpa only [zero_add] using hh
  have htri := DifferentialGeometry.Analysis.integral_norm_sub_const_sq_le_two_difference_add
    hdist hhalf (0 : ℝ)
  simp only [sub_zero, Real.norm_eq_abs, sq_abs] at htri
  have hrad := (intrinsic_distance_radial_dilation he hemb p v hu).2
  change (∫ x, (ρ (v x) - ρ (v ((1 / 2 : ℝ) • x))) ^ 2 ∂μ) ≤
    (2 : ℝ) ^ d * ∫ x, ‖weakDifferential hu x x‖ ^ 2 ∂μ at hrad
  have hbound : (∫ x, ρ (v x) ^ 2 ∂μ) ≤
      2 * (∫ x, ρ (v ((1 / 2 : ℝ) • x)) ^ 2 ∂μ) +
        2 * (2 : ℝ) ^ d * ∫ x, ‖weakDifferential hu x x‖ ^ 2 ∂μ := by
    linarith only [htri, hrad]
  have havg : (⨍ x, ρ (v x) ^ 2 ∂μ) ≤
      2 * (⨍ x, ρ (v ((1 / 2 : ℝ) • x)) ^ 2 ∂μ) +
        2 * (2 : ℝ) ^ d * ⨍ x, ‖weakDifferential hu x x‖ ^ 2 ∂μ := by
    have hm := mul_le_mul_of_nonneg_left hbound
      (show 0 ≤ (μ.real univ)⁻¹ from inv_nonneg.mpr measureReal_nonneg)
    simp only [average_eq, smul_eq_mul] at hm ⊢
    convert hm using 1
    ring
  have hscale : (⨍ x in ball (0 : X) 2, ρ (v ((1 / 2 : ℝ) • x)) ^ 2) =
      ⨍ x in ball (0 : X) 1, ρ (v x) ^ 2 := by
    have hh := setAverage_comp_add_smul volume (fun x => ρ (v x) ^ 2)
      (0 : X) (by norm_num : (1 / 2 : ℝ) ≠ 0) (ball (0 : X) 1)
    rw [hpre] at hh
    simpa only [zero_add] using hh
  refine ⟨hdist, ?_⟩
  change (⨍ x in ball (0 : X) 2, ρ (v x) ^ 2) ≤
    2 * (⨍ x in ball (0 : X) 1, ρ (v x) ^ 2) +
      2 * (2 : ℝ) ^ d * ⨍ x in ball (0 : X) 2, ‖weakDifferential hu x x‖ ^ 2
  change (⨍ x in ball (0 : X) 2, ρ (v x) ^ 2) ≤
    2 * (⨍ x in ball (0 : X) 2, ρ (v ((1 / 2 : ℝ) • x)) ^ 2) +
      2 * (2 : ℝ) ^ d * ⨍ x in ball (0 : X) 2, ‖weakDifferential hu x x‖ ^ 2 at havg
  rwa [hscale] at havg

end DeGiorgi

end
