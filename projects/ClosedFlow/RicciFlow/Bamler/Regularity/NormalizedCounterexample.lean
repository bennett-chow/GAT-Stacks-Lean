/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.SelectedOrdinaryCylinder
import RicciFlow.Bamler.Regularity.SelectedRescaling
import RicciFlow.Bamler.Regularity.OriginalRadiusCompactness
import RicciFlow.Bamler.Entropy.SelectedNashConvergence
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling

/-!
# The normalized original-source counterexample sequence is impossible

The original finite flows supply the same full interval kernels. Actual
point selection chooses each pole once, and parabolic scaling preserves
the entire original two-sided time domain and curvature radius.
Every geometric and entropy input of the compactness contradiction is
produced from the source counterexample assumptions.

This is the sequence step in the proof of Bamler I Theorem 10.2,
arXiv:2008.07093v3. The universal epsilon statement and its ambient/model
reconciliation are separate source-facing obligations.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH

namespace RicciFlow.Bamler.Regularity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Original entropy almost zero at scale one is incompatible with the
prescribed vanishing original curvature radii along a counterexample
sequence. All selected poles, scale limits, normalized source domains,
same rescaled kernels, source curvature bounds and original entropy
convergence are produced internally. No limit object is assumed. -/
theorem not_original_entropy_counterexample_sequence
    (D : ℕ → RealTimeInterval) (F : ∀ i, PointedFlowData.{u, uE, uH} I (D i))
    [∀ i, CompactSpace (F i).M] [∀ i, ConnectedSpace (F i).M]
    (hinterval : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (F i).S.base.metric (D i).carrier)
    (hcarrier : ∀ i, Icc (0 : ℝ) 1 ⊆ (D i).carrier)
    (K : ∀ i, KernelFunction (F i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (F i).S.base.metric (D i).carrier (K i))
    (hN : ∀ i : ℕ, -(1 / (8 * ((i : ℝ) + 1) ^ 2)) ≤
      pointedNashEntropy (F i).S.base.metric (K i) 0 1 (F i).basepoint)
    (hradius : ∀ i, curvatureRadius (F i).S (F i).basepoint 1 <
      ENNReal.ofReal (1 / (8 * ((i : ℝ) + 1) ^ 2))) : False := by
  classical
  let A : ℕ → ℝ := fun i => (i : ℝ) + 1
  let ε : ℕ → ℝ := fun i => 1 / (8 * (A i) ^ 2)
  let rstar : ℕ → ℝ := fun i =>
    (curvatureRadius (F i).S (F i).basepoint 1).toReal
  let δ : ℕ → ℝ := fun i => 2 * A i * rstar i
  have hA (i : ℕ) : 0 < A i := by dsimp [A]; positivity
  have hAone (i : ℕ) : 1 ≤ A i := by
    dsimp only [A]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hAlim : Tendsto A atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun i => (A i)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hAlim
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div, mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0),
      mul_zero] using (hinv.pow 2).const_mul ((8 : ℝ)⁻¹)
  have hfinite (i : ℕ) : curvatureRadius (F i).S (F i).basepoint 1 ≠ ⊤ :=
    ne_top_of_lt (hradius i)
  have hrstar (i : ℕ) : 0 < rstar i :=
    ENNReal.toReal_pos
      (curvatureRadius_pos (F i).S (F i).isSolution
        (hcarrier i ⟨by norm_num, le_rfl⟩) (F i).basepoint).ne' (hfinite i)
  have hrstarε (i : ℕ) : rstar i ≤ ε i :=
    (ENNReal.toReal_lt_of_lt_ofReal (hradius i)).le
  have hrstarLim : Tendsto rstar atTop (𝓝 0) :=
    squeeze_zero (fun i => (hrstar i).le) hrstarε hεlim
  have hδnonneg (i : ℕ) : 0 ≤ δ i :=
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (hA i)) (hrstar i)).le
  have hδbound (i : ℕ) : δ i ≤ (A i)⁻¹ / 4 := by
    calc
      δ i ≤ 2 * A i * ε i :=
        mul_le_mul_of_nonneg_left (hrstarε i) (by positivity)
      _ = (A i)⁻¹ / 4 := by
        dsimp only [ε]
        field_simp [(hA i).ne']
        ring
  have hδsmall (i : ℕ) : δ i ≤ 1 / 2 := by
    have hi : (A i)⁻¹ ≤ 1 := (inv_le_one₀ (hA i)).mpr (hAone i)
    linarith [hδbound i]
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero hδnonneg hδbound (by simpa only [zero_div] using hinv.div_const 4)
  have hreg (i : ℕ) : Ioo (0 : ℝ) 1 ⊆ (D i).regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr
      (Ioo_subset_Icc_self.trans (hcarrier i))).trans (hregular i)
  have hKS (i : ℕ) : IsEvolvingHeatKernel (F i).S.family.metric 0 1 (K i) :=
    hK i 0 1 (by norm_num) (hcarrier i)
  have hgs (i : ℕ) : MetricFamilyLocallySmoothOn (F i).S.family.metric 0 1 :=
    (hflow i).metric_local_extension.mono (hcarrier i)
  have hselect (i : ℕ) :
      ∃ q ∈ transportBackwardBall (F i).S.family.metric (K i) (hKS i)
          ((F i).basepoint, ⟨1, by norm_num, le_rfl⟩) (δ i),
        0 < curvatureRadius (F i).S q.1 q.2.1 ∧
        curvatureRadius (F i).S q.1 q.2.1 ≤
          curvatureRadius (F i).S (F i).basepoint 1 ∧
        ∀ z ∈ transportBackwardBall (F i).S.family.metric (K i) (hKS i) q
            (A i * (curvatureRadius (F i).S q.1 q.2.1).toReal),
          ENNReal.ofReal ((curvatureRadius (F i).S q.1 q.2.1).toReal / 10) ≤
            curvatureRadius (F i).S z.1 z.2.1 :=
    exists_curvature_radius_point_selection (F i).S (F i).isSolution
      (hKS i) (hgs i) (hcarrier i) (hreg i) (F i).basepoint
      (hA i) (hfinite i) (hδsmall i)
  choose q hq hqpos hqle hselected using hselect
  let r : ℕ → ℝ := fun i => (curvatureRadius (F i).S (q i).1 (q i).2.1).toReal
  have hqfinite (i : ℕ) : curvatureRadius (F i).S (q i).1 (q i).2.1 ≠ ⊤ :=
    ne_top_of_le_ne_top (hfinite i) (hqle i)
  have hr (i : ℕ) : 0 < r i := ENNReal.toReal_pos (hqpos i).ne' (hqfinite i)
  have hrrstar (i : ℕ) : r i ≤ rstar i := ENNReal.toReal_mono (hfinite i) (hqle i)
  have hrLim : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun i => (hr i).le) hrrstar hrstarLim
  have hqtime (i : ℕ) : 3 / 4 ≤ (q i).2.1 := by
    rcases hq i with ⟨_, _, ht, _, _⟩
    change 1 - (δ i) ^ 2 ≤ (q i).2.1 at ht
    have hδsq : (δ i) ^ 2 ≤ 1 / 4 := by
      nlinarith [hδnonneg i, hδsmall i]
    linarith
  let c : ℕ → ℝ := fun i => (r i ^ 2)⁻¹
  have hc (i : ℕ) : 0 < c i := inv_pos.mpr (sq_pos_of_pos (hr i))
  have hτ (i : ℕ) : (q i).2.1 ∈ (D i).carrier := hcarrier i (q i).2.2
  let Dhat : ℕ → RealTimeInterval := fun i =>
    parabolicInterval (D i) (q i).2.1 (c i) (hτ i)
  let Fhat : ∀ i, PointedFlowData.{u, uE, uH} I (Dhat i) := fun i =>
    (F i).parabolicAt (q i).1 (q i).2.1 (c i) (hc i) (hτ i)
  let : ∀ i, CompactSpace (Fhat i).M := fun i =>
    inferInstanceAs (CompactSpace (F i).M)
  let : ∀ i, ConnectedSpace (Fhat i).M := fun i =>
    inferInstanceAs (ConnectedSpace (F i).M)
  have hzeroHat (i : ℕ) : 0 ∈ (Dhat i).carrier := by
    change parabolicTime (q i).2.1 (c i) 0 ∈ (D i).carrier
    simpa only [parabolicTime_zero] using hτ i
  have hintervalHat (i : ℕ) : OrdConnected (Dhat i).carrier :=
    parabolicInterval_ordConnected (hinterval i) (q i).2.1 (c i) (hc i) (hτ i)
  have hregularHat (i : ℕ) : interior (Dhat i).carrier ⊆ (Dhat i).regular :=
    parabolicInterval_interior_subset_regular
      (hregular i) (q i).2.1 (c i) (hc i) (hτ i)
  have hflowHat (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (Fhat i).S.base.metric (Dhat i).carrier :=
    (F i).parabolicAt_isRicciFlowOn (q i).1 (hflow i)
      (q i).2.1 (c i) (hc i) (hτ i)
  let Khat : ∀ i, KernelFunction (Fhat i).M := fun i =>
    rescaledKernel (Module.finrank ℝ E) (K i) (c i) (q i).2.1
  have hKhat (i : ℕ) :
      IsEvolvingHeatKernelOn (Fhat i).S.base.metric (Dhat i).carrier (Khat i) :=
    (hK i).parabolic_rescale (hflow i).metric_local_extension (c i) (hc i) (q i).2.1
  have hnormalized (i : ℕ) :
      curvatureRadius (Fhat i).S (Fhat i).basepoint 0 = 1 :=
    curvatureRadius_parabolicSolution_normalized
      (F i).S (hτ i) (q i).1 (hqpos i) (hqfinite i)
  have hwindow : ∀ T : ℝ, 0 < T → ∀ᶠ i in atTop,
      Icc (-T) 0 ⊆ (Dhat i).carrier := by
    intro T hT
    have hsmall : ∀ᶠ i in atTop, T * r i ^ 2 ≤ 1 / 4 := by
      have htend : Tendsto (fun i => T * r i ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
          (hrLim.pow 2).const_mul T
      exact (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono
        fun _ hi => hi.le
    filter_upwards [hsmall] with i hi
    have hphys (t : ℝ) (ht : t ∈ Icc (-T) 0) :
        (q i).2.1 + t * r i ^ 2 ∈ Icc (0 : ℝ) 1 := by
      have hlo := mul_le_mul_of_nonneg_right ht.1 (sq_nonneg (r i))
      have hhi := mul_nonpos_of_nonpos_of_nonneg ht.2 (sq_nonneg (r i))
      constructor <;> nlinarith [hqtime i, (q i).2.2.2]
    intro t ht
    change (q i).2.1 + t / c i ∈ (D i).carrier
    simpa only [c, div_inv_eq_mul] using hcarrier i (hphys t ht)
  have hscaledCylinder (B : ℝ) (hB : 0 < B) :
      ∀ᶠ i in atTop, ∀ t ∈ Icc (-(B ^ 2)) 0,
        ∀ y ∈ riemannianBallOf ((Fhat i).S.base.metric 0) (Fhat i).basepoint B,
          ENNReal.ofReal (1 / 10 : ℝ) ≤ curvatureRadius (Fhat i).S y t := by
    filter_upwards [hAlim.eventually_ge_atTop
      (ordinaryComparisonForwardThreshold (Module.finrank ℝ E) B B
        (400 * (Module.finrank ℝ E : ℝ) ^ 2) (B ^ 2) 0)] with i hi
    have ho := curvatureRadius_lower_on_ordinary_of_point_selection
      (F i).S (F i).isSolution (hKS i) (hgs i) (hcarrier i) (hreg i)
      (F i).basepoint (hA i) hB (hfinite i) (hδsmall i) (q i)
      (hq i) (hqpos i) (hqle i) (hselected i) hi
    have hphysical : ∀ t ∈ Icc ((q i).2.1 - (B * r i) ^ 2) (q i).2.1,
        ∀ y ∈ riemannianBallOf ((F i).S.base.metric (q i).2.1) (q i).1 (B * r i),
          ENNReal.ofReal (r i * (1 / 10)) ≤ curvatureRadius (F i).S y t := by
      simpa only [r, one_div, div_eq_mul_inv, one_mul, SolutionOn.family] using! ho.2.2
    exact curvatureRadius_lower_on_parabolic_cylinder
      (F i).S (hτ i) (q i).1 (hr i) B (1 / 10) hphysical
  have hcurv : ∀ R T : ℝ, 0 < R → 0 < T → ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf ((Fhat i).S.base.metric 0) (Fhat i).basepoint R,
        curvDerivNorm 0 ((Fhat i).S.base.metric t) x ≤ 400 := by
    intro R T hR hT
    let B := max (R + 1) (T + 1)
    have hRB : R < B := by
      have hh : R + 1 ≤ B := le_max_left _ _
      linarith
    have hB : 0 < B := hR.trans hRB
    have hTB : T ≤ B ^ 2 := by
      have hh : T + 1 ≤ B := le_max_right _ _
      nlinarith [sq_nonneg (B - 1 / 2)]
    filter_upwards [hscaledCylinder B hB, hwindow T hT] with i hi hwin
    intro t ht x hx
    have htB : t ∈ Icc (-(B ^ 2)) 0 := ⟨by linarith [ht.1], ht.2⟩
    have hxB : x ∈ riemannianBallOf ((Fhat i).S.base.metric 0) (Fhat i).basepoint B :=
      hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hB).mpr hRB)
    have hlt : ENNReal.ofReal (1 / 20 : ℝ) < curvatureRadius (Fhat i).S x t :=
      (by norm_num : ENNReal.ofReal (1 / 20 : ℝ) <
        ENNReal.ofReal (1 / 10 : ℝ)).trans_le (hi t htB x hxB)
    have hb := curvDerivNorm_zero_le_of_lt_curvatureRadius
      (Fhat i).S (hwin ht) (by norm_num : (0 : ℝ) < 1 / 20) hlt
    simpa only [show (1 / 20 : ℝ)⁻¹ ^ 2 = 400 by norm_num] using hb
  let X : PointedRiemannianSeq.{u, uE, uH} I := { obj := fun i => (F i).atTime 1 }
  let : ∀ i, CompactSpace (X.obj i).M := fun i =>
    inferInstanceAs (CompactSpace (F i).M)
  let : ∀ i, ConnectedSpace (X.obj i).M := fun i =>
    inferInstanceAs (ConnectedSpace (F i).M)
  have hmetric (i : ℕ) : (Fhat i).S.base.metric =
      rescaledMetricFamily (F i).S.family.metric (c i) (hc i) (q i).2.1 := rfl
  have hbasepoint (i : ℕ) : (Fhat i).basepoint = (q i).1 := rfl
  have hNhat : Tendsto (fun i => pointedNashEntropy
      (Fhat i).S.base.metric (Khat i) (-16) 0 (Fhat i).basepoint) atTop (𝓝 0) := by
    have hs := tendsto_pointedNashEntropy_rescaled_selected
      (X := X) (g := fun i => (F i).S.family.metric)
      (fun i => (hflow i).mono (hcarrier i)) K hKS
      (fun i => (F i).basepoint) q (Eventually.of_forall hδnonneg) hδlim hεlim
      (Eventually.of_forall hq) (Eventually.of_forall hN) hr hrLim
      (U := 16) (by norm_num)
    simpa only [hmetric, hbasepoint, Khat, c] using! hs
  exact not_unit_curvatureRadius_of_original_nash_and_curvature
    Dhat Fhat hzeroHat hintervalHat hregularHat hflowHat Khat hKhat hwindow
    (by norm_num : (0 : ℝ) < 400) hcurv hNhat hnormalized

end RicciFlow.Bamler.Regularity
