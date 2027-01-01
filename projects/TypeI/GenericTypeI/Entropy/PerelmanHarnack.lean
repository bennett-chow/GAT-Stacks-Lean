module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Basic
public import DifferentialGeometry.Geometry.Curvature.Components.Basic
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorThirdOrder
public import DifferentialGeometry.Geometry.Curvature.Naturality.OpenRestriction
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.PerelmanV
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.DensityInverse
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.Gradient
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
public import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
public import DifferentialGeometry.Geometry.Operator.Pullback
public import DifferentialGeometry.Geometry.Operator.Restriction
public import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientGlobalSection
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.InteriorBoundary
public import DifferentialGeometry.Topology.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Evolution
public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Basic
public import GenericTypeI.Defs.PendingPerelman

/-!
# Perelman's §9 Differential Harnack Estimate and Corollaries

This file develops the formalization of Perelman's §9 differential Harnack results
(`GenericTypeI/Defs/PendingPerelman.lean`):

1. `perelman_prop9_1`: Unconditional zero-axiom proof of `PerelmanProp9_1Statement`
   (Perelman Proposition 9.1 / Kleiner–Lott localized proposition: for a solution `u = perelmanU`
   of `□* u = 0`, `v = perelmanV` satisfies `□* v = -2(T - t) |Ric + ∇²f - (1/(2(T-t)))g|² u`).
   Because `PerelmanProp9_1Statement` does not assume `[BoundarylessManifold I M]`, we first
   deduce the `[I.Boundaryless]` case from
   `DifferentialGeometry.RicciFlow.Entropy.perelman_v_evolution`, transfer it to interior points
   via interior charts into the model space `E`, and extend to boundary points by density of
   `I.interior M` and continuity in space.
2. `perelman_cor9_3_of_heat_pairing`: Conditional reduction of Perelman's Corollary 9.3 from
   `perelman_prop9_1` and a positive forward heat pairing family converging to the terminal test
   measure.
3. `perelman_cor9_4_of_cor9_3`: Unconditional zero-axiom implication
   `PerelmanCor9_3Statement → PerelmanCor9_4Statement` (Perelman's Corollary 9.4, inequality (9.2)).
4. `perelman_harnack_eq9_2_of_cor9_4`: Unconditional zero-axiom implication
   `PerelmanCor9_4Statement → PerelmanHarnackEq9_2Statement` (the path-integrated form of (9.2)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Manifold
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Tensor0SBundle
open GenericTypeI.PendingPreview
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

section Prop91Boundaryless

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [T3Space M]

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [T3Space M] in
private lemma perelmanU_jointSmooth
    {D : RealTimeInterval} (n : ℕ) (T : ℝ) {f : ℝ → M → ℝ}
    (hfjoint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M =>
        GenericTypeI.PendingPreview.perelmanU (M := M) n T f q.1 q.2)
      ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ) := by
  have hpref : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M => Real.rpow (4 * Real.pi * (T - q.1)) (-(n : ℝ) / 2))
      ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ) := by
    intro q hq
    have hpos : 0 < 4 * Real.pi * (T - q.1) :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hq.1.2)
    have hlin : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : ℝ × M => 4 * Real.pi * (T - p.1)) q :=
      contMDiffAt_const.mul (contMDiffAt_const.sub contMDiffAt_fst)
    have hrpow : ContDiffAt ℝ ∞ (fun s : ℝ => Real.rpow s (-(n : ℝ) / 2))
        (4 * Real.pi * (T - q.1)) :=
      (contDiffAt_id (x := 4 * Real.pi * (T - q.1))).rpow contDiffAt_const hpos.ne'
    exact (hrpow.contMDiffAt.comp q hlin).contMDiffWithinAt
  have hexp : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M => Real.exp (-(f q.1 q.2)))
      ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ) :=
    (Real.contDiff_exp.contMDiff).comp_contMDiffOn (hfjoint.neg)
  exact hpref.mul hexp

omit [SigmaCompactSpace M] [T2Space M] [T3Space M] in
private lemma perelmanU_reverse_hasDerivAt
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (n : ℕ) (T : ℝ) {f : ℝ → M → ℝ}
    (hfjoint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ))
    (hu : ∀ t ∈ D.regular, t < T → ∀ y : M,
      conjHeatOp (I := I) S
        (GenericTypeI.PendingPreview.perelmanU (M := M) n T f) t y = 0)
    {r : ℝ} (hTr : T - r ∈ D.regular) (hrpos : 0 < r) (y : M) :
    let u_rev := reverseHeat T (GenericTypeI.PendingPreview.perelmanU (M := M) n T f)
    HasDerivAt (fun s : ℝ => u_rev s y)
      (laplacianAt (I := I) (reverseFamily (flowG (I := I) S) T) r (u_rev r) y +
        (-S.scalar (T - r) y) * u_rev r y) r := by
  intro u_rev
  have hTrT : T - r < T := sub_lt_self T hrpos
  have hnhds : (D.carrier ∩ Set.Iio T) ×ˢ (Set.univ : Set M) ∈ 𝓝 (T - r, y) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Filter.inter_mem (D.regular_mem_nhds hTr) (isOpen_Iio.mem_nhds hTrT))
      Filter.univ_mem
  have hu_at : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M =>
        GenericTypeI.PendingPreview.perelmanU (M := M) n T f q.1 q.2)
      (T - r, y) :=
    (perelmanU_jointSmooth n T hfjoint).contMDiffAt hnhds
  have hcurve : ContMDiffAt 𝓘(Real, Real) (𝓘(Real, Real).prod I) ∞
      (fun s : ℝ => (s, y)) (T - r) :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have hdiff_s : DifferentiableAt ℝ
      (fun s : ℝ =>
        GenericTypeI.PendingPreview.perelmanU (M := M) n T f s y)
      (T - r) := by
    change DifferentiableAt ℝ
      ((fun q : ℝ × M => GenericTypeI.PendingPreview.perelmanU (M := M) n T f q.1 q.2) ∘
        (fun s : ℝ => (s, y))) (T - r)
    exact ((hu_at.comp (T - r) hcurve).mdifferentiableAt (by simp)).differentiableAt
  have hconj0 := hu (T - r) hTr hTrT y
  have hconj : deriv (fun s : ℝ =>
        GenericTypeI.PendingPreview.perelmanU (M := M) n T f s y) (T - r) =
      -laplacianAt (I := I) (flowG (I := I) S) (T - r)
          (GenericTypeI.PendingPreview.perelmanU (M := M) n T f (T - r)) y +
        S.scalar (T - r) y *
          GenericTypeI.PendingPreview.perelmanU (M := M) n T f (T - r) y := by
    unfold conjHeatOp at hconj0
    linarith
  have hsub : HasDerivAt (fun s : ℝ => T - s) (-1) r := by
    have hraw := (hasDerivAt_const (x := r) (c := T)).sub (hasDerivAt_id (x := r))
    convert hraw using 1 <;> first | rfl | norm_num
  have hcomp := (hdiff_s.hasDerivAt).comp r hsub
  refine hcomp.congr_deriv ?_
  have hrev_slice :
      u_rev r =
        GenericTypeI.PendingPreview.perelmanU (M := M) n T f (T - r) := rfl
  have hlap_rev :
      laplacianAt (I := I) (reverseFamily (flowG (I := I) S) T) r
          (GenericTypeI.PendingPreview.perelmanU (M := M) n T f (T - r)) y =
        laplacianAt (I := I) (flowG (I := I) S) (T - r)
          (GenericTypeI.PendingPreview.perelmanU (M := M) n T f (T - r)) y := rfl
  rw [hconj, hrev_slice, hlap_rev]
  ring

omit [SigmaCompactSpace M] [T3Space M] in
theorem perelman_prop9_1_boundaryless
    [I.Boundaryless]
    (D : RealTimeInterval) (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (_hT_le : ∀ t ∈ D.carrier, t ≤ T) (_hT_nonneg : ∀ t ∈ D.carrier, 0 ≤ t)
    (f : ℝ → M → ℝ)
    (hfjoint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ))
    (hu : ∀ t ∈ D.regular, t < T → ∀ y : M,
      conjHeatOp (I := I) S
        (GenericTypeI.PendingPreview.perelmanU (M := M) (Module.finrank ℝ E) T f) t y = 0)
    (t : ℝ) (ht : t ∈ D.regular) (htT : t < T) (y : M) :
    conjHeatOp (I := I) S
        (GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f) t y =
      -2 * (T - t) *
        GenericTypeI.PendingPreview.perelmanHarnackNormSq (I := I) S T f t
          (GenericTypeI.PendingPreview.contMDiffOn_slice_of_mem_nhds (I := I) (M := M)
            hfjoint (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds htT))) y *
        GenericTypeI.PendingPreview.perelmanU (M := M) (Module.finrank ℝ E) T f t y := by
  have hopen : IsOpen (D.regular ∩ Set.Iio T) := by
    rw [hD.regular_eq]
    exact isOpen_interior.inter isOpen_Iio
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hopen t ⟨ht, htT⟩
  let δ := ε / 2
  have hδ : δ = ε / 2 := rfl
  have hsubIcc : Set.Icc (t - δ) (t + δ) ⊆ D.regular ∩ Set.Iio T := by
    intro s hs
    apply hεsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, hεpos, hδ]
  let r₀ := T - (t + δ)
  let r₁ := T - (t - δ)
  have hrle : r₀ ≤ r₁ := by dsimp [r₀, r₁]; linarith
  let Dr : RealTimeInterval := RealTimeInterval.closed r₀ r₁ hrle
  have hDr_car : ∀ r ∈ Dr.carrier, T - r ∈ D.regular ∧ 0 < r := by
    intro r hr
    have hrs : T - r ∈ Set.Icc (t - δ) (t + δ) := by
      change r ∈ Set.Icc r₀ r₁ at hr
      constructor <;> dsimp [r₀, r₁] at hr <;> linarith [hr.1, hr.2]
    have hmem := hsubIcc hrs
    have hTrT : T - r < T := hmem.2
    exact ⟨hmem.1, by linarith⟩
  let u_fwd := GenericTypeI.PendingPreview.perelmanU (M := M) (Module.finrank ℝ E) T f
  let u_rev := reverseHeat T u_fwd
  have hu_joint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M => u_rev q.1 q.2) (Dr.carrier ×ˢ Set.univ) := by
    have hflip : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
        (fun q : ℝ × M => (T - q.1, q.2)) :=
      (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
    have hmaps : Set.MapsTo (fun q : ℝ × M => (T - q.1, q.2))
        (Dr.carrier ×ˢ Set.univ) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ) := by
      intro q hq
      have hmem := hDr_car q.1 hq.1
      exact ⟨⟨D.regular_subset hmem.1, sub_lt_self T hmem.2⟩, trivial⟩
    exact (perelmanU_jointSmooth (Module.finrank ℝ E) T hfjoint).comp hflip.contMDiffOn hmaps
  have hu_pot : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG (I := I) S) T) (fun r x => -S.scalar (T - r) x) u_rev :=
    { jointSmooth := hu_joint.mono (Set.prod_mono Dr.regular_subset Subset.rfl)
      jointCont := hu_joint.continuousOn
      sliceSmooth := fun r hr =>
        GenericTypeI.PendingPreview.contMDiffOn_slice_of_mem_nhds (I := I) (M := M)
          ((perelmanU_jointSmooth (Module.finrank ℝ E) T hfjoint))
          (Filter.inter_mem (D.regular_mem_nhds (hDr_car r hr).1)
            (isOpen_Iio.mem_nhds (sub_lt_self T (hDr_car r hr).2)))
      equation := fun r hr z =>
        perelmanU_reverse_hasDerivAt (Module.finrank ℝ E) T hfjoint hu
          (hDr_car r (Dr.regular_subset hr)).1 (hDr_car r (Dr.regular_subset hr)).2 z }
  have hu_pos : ∀ r ∈ Dr.regular ∩ Set.Ioi (0 : ℝ), ∀ z : M, 0 < u_rev r z := by
    intro r hr z
    have hmem := hDr_car r (Dr.regular_subset hr.1)
    change 0 < Real.rpow (4 * Real.pi * (T - (T - r))) (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-(f (T - r) z))
    rw [show T - (T - r) = r by ring]
    exact mul_pos
      (Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hr.2) _)
      (Real.exp_pos _)
  have hTt_reg : T - t ∈ Dr.regular := by
    change T - t ∈ Set.Ioo r₀ r₁
    have hδpos : 0 < δ := by rw [hδ]; exact half_pos hεpos
    constructor <;> dsimp [r₀, r₁] <;> linarith
  have hTt_pos : 0 < T - t := sub_pos.mpr htT
  have hTTt : T - (T - t) ∈ D.regular := by simpa only [sub_sub_cancel] using ht
  have hev := Entropy.perelman_v_evolution (I := I) (M := M) S hS T u_rev hu_pot hu_pos
    hTt_reg hTt_pos hTTt y
  dsimp only at hev
  have hu_rev_eq (r : ℝ) (hr : 0 < r) :
      u_rev r = Entropy.perelmanDensity (Module.finrank ℝ E) r (f (T - r)) := by
    funext z
    simp only [u_rev, reverseHeat, u_fwd, GenericTypeI.PendingPreview.perelmanU,
      Entropy.perelmanDensity, Entropy.perelmanDensityPrefactor]
    rw [show T - (T - r) = r by ring]
  have hpot_eq (r : ℝ) (hr : 0 < r) :
      Entropy.perelmanPotential (Module.finrank ℝ E) r (u_rev r) = f (T - r) := by
    rw [hu_rev_eq r hr, Entropy.potential_density _ hr]
  have hlap_rev (s : ℝ) (φ : M → ℝ) (z : M) :
      laplacianAt (I := I) (reverseFamily (flowG (I := I) S) T) (T - s) φ z =
        laplacianAt (I := I) (flowG (I := I) S) s φ z := by
    unfold laplacianAt reverseFamily
    dsimp only
    rw [sub_sub_cancel]
  have hv_eq :
      (fun r =>
        Entropy.perelmanV (I := I) (reverseFamily (flowG (I := I) S) T)
          (fun s => S.scalar (T - s)) u_rev r y) =ᶠ[𝓝 (T - t)]
      (fun r =>
        GenericTypeI.PendingPreview.perelmanV (I := I) S
          (Module.finrank ℝ E) T f (T - r) y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hTt_pos] with r hr
    unfold Entropy.perelmanV GenericTypeI.PendingPreview.perelmanV
    dsimp only
    rw [hpot_eq r hr]
    change (r * (2 * laplacianAt (I := I) (flowG (I := I) S) (T - r) (f (T - r)) y -
        (S.base.metric (T - r)).inner y
          (gradientFun (I := I) (S.base.metric (T - r)) (f (T - r)) y)
          (gradientFun (I := I) (S.base.metric (T - r)) (f (T - r)) y) +
        S.scalar (T - r) y) + f (T - r) y - (Module.finrank ℝ E : ℝ)) *
        u_fwd (T - r) y =
      ((T - (T - r)) * (2 * laplacianAt (I := I) (flowG (I := I) S) (T - r) (f (T - r)) y -
        (S.base.metric (T - r)).inner y
          (gradientFun (I := I) (S.base.metric (T - r)) (f (T - r)) y)
          (gradientFun (I := I) (S.base.metric (T - r)) (f (T - r)) y) +
        S.scalar (T - r) y) + f (T - r) y - (Module.finrank ℝ E : ℝ)) *
        u_fwd (T - r) y
    rw [sub_sub_cancel]
  have hev' := hev.congr_of_eventuallyEq hv_eq.symm
  have hsub_t : HasDerivAt (fun s : ℝ => T - s) (-1) t := by
    have hraw := (hasDerivAt_const (x := t) (c := T)).sub (hasDerivAt_id (x := t))
    convert hraw using 1 <;> first | rfl | norm_num
  have hev_fwd' :
      HasDerivAt
        (fun s : ℝ =>
          GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f s y)
        (-(laplacianAt (I := I) (reverseFamily (flowG (I := I) S) T) (T - t)
              (Entropy.perelmanV (I := I) (reverseFamily (flowG (I := I) S) T)
                (fun r => S.scalar (T - r)) u_rev (T - t)) y -
            S.scalar (T - (T - t)) y *
              Entropy.perelmanV (I := I) (reverseFamily (flowG (I := I) S) T)
                (fun r => S.scalar (T - r)) u_rev (T - t) y -
            2 * (T - t) *
              normSq0S (I := I) ((reverseFamily (flowG (I := I) S) T).metric (T - t)) y 2
                (metricRicciAt (I := I) ((reverseFamily (flowG (I := I) S) T).metric (T - t)) y +
                  hessianSec
                    (metricCov ((reverseFamily (flowG (I := I) S) T).metric (T - t)))
                    (metricCov_smooth ((reverseFamily (flowG (I := I) S) T).metric (T - t)))
                    (Entropy.perelmanPotential (Module.finrank ℝ E) (T - t) (u_rev (T - t)))
                    (Entropy.potential_slice Dr (reverseFamily (flowG (I := I) S) T)
                      (fun r z => -S.scalar (T - r) z) u_rev (Module.finrank ℝ E) hu_pot hTt_reg
                      hTt_pos (hu_pos (T - t) ⟨hTt_reg, hTt_pos⟩)) y -
                  (1 / (2 * (T - t))) •
                    metricTensor0S (I := I)
                      ((reverseFamily (flowG (I := I) S) T).metric (T - t)) y) *
              u_rev (T - t) y)) t := by
    refine ((hev'.comp t hsub_t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (by ring)
    dsimp only [Function.comp_def]
    rw [sub_sub_cancel]
  have hv_slice :
      Entropy.perelmanV (I := I) (reverseFamily (flowG (I := I) S) T)
        (fun r => S.scalar (T - r)) u_rev (T - t) =
      GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t := by
    funext z
    unfold Entropy.perelmanV GenericTypeI.PendingPreview.perelmanV
    dsimp only
    rw [hpot_eq (T - t) hTt_pos]
    change ((T - t) * (2 * laplacianAt (I := I) (flowG (I := I) S) (T - (T - t))
          (f (T - (T - t))) z -
        (S.base.metric (T - (T - t))).inner z
          (gradientFun (I := I) (S.base.metric (T - (T - t))) (f (T - (T - t))) z)
          (gradientFun (I := I) (S.base.metric (T - (T - t))) (f (T - (T - t))) z) +
        S.scalar (T - (T - t)) z) + f (T - (T - t)) z - (Module.finrank ℝ E : ℝ)) *
        u_fwd (T - (T - t)) z =
      ((T - t) * (2 * laplacianAt (I := I) (flowG (I := I) S) t (f t) z -
        (S.base.metric t).inner z
          (gradientFun (I := I) (S.base.metric t) (f t) z)
          (gradientFun (I := I) (S.base.metric t) (f t) z) +
        S.scalar t z) + f t z - (Module.finrank ℝ E : ℝ)) *
        u_fwd t z
    rw [sub_sub_cancel]
  unfold conjHeatOp
  rw [hev_fwd'.deriv, hv_slice]
  have ht_eq : (reverseFamily (flowG (I := I) S) T).metric (T - t) = S.base.metric t := by
    change (flowG (I := I) S).metric (T - (T - t)) = S.base.metric t
    rw [sub_sub_cancel]
    rfl
  have hf_slice :
      Entropy.perelmanPotential (Module.finrank ℝ E) (T - t) (u_rev (T - t)) = f t := by
    rw [hpot_eq (T - t) hTt_pos, sub_sub_cancel]
  have hhess_congr :
      ∀ {g1 g2 : SmoothRiemannianMetric I M} {f1 f2 : M → ℝ}
        (_hg : g1 = g2) (_hf : f1 = f2)
        (hf1 : ContMDiff I 𝓘(Real, Real) ∞ f1)
        (hf2 : ContMDiff I 𝓘(Real, Real) ∞ f2),
        hessianSec (I := I) (metricCov g1) (metricCov_smooth g1) f1 hf1 y =
          hessianSec (I := I) (metricCov g2) (metricCov_smooth g2) f2 hf2 y := by
    rintro g1 _ f1 _ rfl rfl hf1 hf2
    rfl
  have hhess_eq := hhess_congr ht_eq hf_slice
    (Entropy.potential_slice Dr (reverseFamily (flowG (I := I) S) T)
      (fun r z => -S.scalar (T - r) z) u_rev (Module.finrank ℝ E) hu_pot hTt_reg
      hTt_pos (hu_pos (T - t) ⟨hTt_reg, hTt_pos⟩))
    (GenericTypeI.PendingPreview.contMDiffOn_slice_of_mem_nhds (I := I) (M := M)
      hfjoint (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds htT)))
  rw [hlap_rev, hhess_eq, ht_eq, sub_sub_cancel]
  have hnorm_def :
      normSq0S (I := I) (S.base.metric t) y 2
        (metricRicciAt (I := I) (S.base.metric t) y +
          hessianSec (I := I) (metricCov (S.base.metric t)) (metricCov_smooth (S.base.metric t))
            (f t)
            (GenericTypeI.PendingPreview.contMDiffOn_slice_of_mem_nhds (I := I) (M := M)
              hfjoint (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds htT))) y -
          (1 / (2 * (T - t))) • metricTensor0S (I := I) (S.base.metric t) y) =
      GenericTypeI.PendingPreview.perelmanHarnackNormSq (I := I) S T f t
        (GenericTypeI.PendingPreview.contMDiffOn_slice_of_mem_nhds (I := I) (M := M)
          hfjoint (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds htT))) y := rfl
  have hur : u_rev (T - t) y = u_fwd t y := by
    simp only [u_rev, reverseHeat, sub_sub_cancel]
  rw [hnorm_def, hur]
  dsimp only [u_fwd]
  ring

end Prop91Boundaryless

section Prop91General

open _root_.Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor.RSTensor
open scoped BigOperators _root_.Matrix

private lemma hessianSec_pullbackCross
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [CompleteSpace F]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] [IsManifold J 1 N] [T2Space N]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (slots : Fin 2 → TangentSpace I x) :
    hessianSec (I := I)
        (metricCov (I := I) (Diffeomorph.pullbackMetricCross (I := I) (J := J) g Φ))
        (metricCov_smooth (I := I) _)
        (f ∘ (Φ : M → N)) (hf.comp Φ.contMDiff) x slots =
      hessianSec (I := J) (metricCov (I := J) g) (metricCov_smooth (I := J) g)
        f hf (Φ x) (fun q : Fin 2 => mfderiv I J (Φ : M → N) x (slots q)) := by
  let gΦ := Diffeomorph.pullbackMetricCross (I := I) (J := J) g Φ
  have hslots : slots = vec2 (I := I) (slots 0) (slots 1) := by
    funext q; fin_cases q <;> rfl
  have hslotsΦ :
      (fun q : Fin 2 => mfderiv I J (Φ : M → N) x (slots q)) =
        vec2 (I := J) (mfderiv I J (Φ : M → N) x (slots 0))
          (mfderiv I J (Φ : M → N) x (slots 1)) := by
    funext q; fin_cases q <;> rfl
  conv_lhs => rw [hslots]
  conv_rhs => rw [hslotsΦ]
  rw [hessSec_inner_cov (I := I) (metricCov (I := I) gΦ) (metricCov_smooth (I := I) gΦ) gΦ
    (by simpa [metricCov] using leviCivitaConnection_isMetricCompatible (I := I) gΦ)
    (f ∘ (Φ : M → N)) (hf.comp Φ.contMDiff) x (slots 0) (slots 1)]
  rw [hessSec_inner_cov (I := J) (metricCov (I := J) g) (metricCov_smooth (I := J) g) g
    (by simpa [metricCov] using leviCivitaConnection_isMetricCompatible (I := J) g)
    f hf (Φ x) (mfderiv I J (Φ : M → N) x (slots 0))
    (mfderiv I J (Φ : M → N) x (slots 1))]
  let Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨fun y => gradientFun (I := I) gΦ (f ∘ (Φ : M → N)) y,
      DifferentialGeometry.Geometry.Operator.WithBoundary.gradFun_contMDiff_total
        (I := I) gΦ (hf.comp Φ.contMDiff)⟩
  let Z : ContMDiffSection J F ∞ (TangentSpace J : N → Type _) :=
    ⟨fun q => gradientFun (I := J) g f q,
      DifferentialGeometry.Geometry.Operator.WithBoundary.gradFun_contMDiff_total
        (I := J) g hf⟩
  have hpush :
      (fun q : N => pushFwdSectionCross (I := I) (J := J) Φ Y q) = fun q : N => Z q := by
    funext q
    rw [show q = Φ (Φ.symm q) from (Φ.apply_symm_apply q).symm,
      pushFwdSectionCross_apply_at_image]
    have hgrad := gradientFun_pullbackCross (I := I) (J := J) g Φ f (Φ.symm q)
      (hf.mdifferentiableAt (by simp))
    have hY : Y (Φ.symm q) =
        (Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm q)).symm
          (Z (Φ (Φ.symm q))) := hgrad
    rw [hY, ← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm q)).apply_symm_apply _
  change gΦ.inner x ((metricCov (I := I) gΦ (fun y => Y y) x) (slots 0)) (slots 1) =
    g.inner (Φ x) ((metricCov (I := J) g (fun q => Z q) (Φ x))
      (mfderiv I J (Φ : M → N) x (slots 0))) (mfderiv I J (Φ : M → N) x (slots 1))
  rw [Diffeomorph.pullbackMetricCross_inner, metricCov_pullbackCross (I := I) (J := J) g Φ Y x,
    hpush]

private lemma hessianSec_restrictOpen
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    [T2Space U] [IsManifold I 1 U]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (x : U) (slots : Fin 2 → TangentSpace I x) :
    hessianSec (I := I) (metricCov (I := I) (g.restrictOpen (I := I) U))
        (metricCov_smooth (I := I) _)
        (fun y : U => f (y : M)) (hf.comp (contMDiff_subtype_val (I := I) (U := U))) x slots =
      hessianSec (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g)
        f hf (x : M) (fun q : Fin 2 => mfderiv I I (Subtype.val : U → M) x (slots q)) := by
  have hslots : slots = vec2 (I := I) (slots 0) (slots 1) := by
    funext q; fin_cases q <;> rfl
  have hslotsU :
      (fun q : Fin 2 => mfderiv I I (Subtype.val : U → M) x (slots q)) =
        vec2 (I := I) (mfderiv I I (Subtype.val : U → M) x (slots 0))
          (mfderiv I I (Subtype.val : U → M) x (slots 1)) := by
    funext q; fin_cases q <;> rfl
  conv_lhs => rw [hslots]
  conv_rhs => rw [hslotsU]
  have hmcU : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (metricCov (I := I) (g.restrictOpen U)) (g.restrictOpen U) := by
    simpa [metricCov] using leviCivitaConnection_isMetricCompatible (I := I) (g.restrictOpen U)
  have hmcM : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (metricCov (I := I) g) g := by
    simpa [metricCov] using leviCivitaConnection_isMetricCompatible (I := I) g
  rw [hessSec_inner_cov (I := I) (metricCov (I := I) (g.restrictOpen U))
    (metricCov_smooth (I := I) _) (g.restrictOpen U) hmcU
    (fun y : U => f (y : M)) (hf.comp (contMDiff_subtype_val (I := I) (U := U))) x
    (slots 0) (slots 1)]
  rw [hessSec_inner_cov (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g) g hmcM
    f hf (x : M) (mfderiv I I (Subtype.val : U → M) x (slots 0))
    (mfderiv I I (Subtype.val : U → M) x (slots 1))]
  let Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨fun y => gradientFun (I := I) g f y,
      DifferentialGeometry.Geometry.Operator.WithBoundary.gradFun_contMDiff_total (I := I) g hf⟩
  have hgrad :
      (fun y : U => gradientFun (I := I) (g.restrictOpen U) (fun z : U => f (z : M)) y) =
        restrictOpenTangentField (I := I) U (fun y : M => Y y) := by
    funext y
    rw [restrictOpenTangentField_apply]
    have h := gradFun_restrictOpen (I := I) g U f y (hf.mdifferentiable (by simp) (y : M))
    rw [mfderiv_subtype_val_apply] at h
    exact h
  rw [hgrad, mfderiv_subtype_val_apply, mfderiv_subtype_val_apply,
    SmoothRiemannianMetric.restrictOpen_inner]
  exact congrArg (fun a : TangentSpace I (x : M) => g.inner (x : M) a (slots 1))
    (metricCov_restrictOpen_globalSection (I := I) g U Y x (slots 0))

private lemma metricRicci_restrictOpen_general
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    [T2Space U] [IsManifold I 1 U] (x : U) (slots : Fin 2 → TangentSpace I x) :
    metricRicci (I := I) (M := U) (g.restrictOpen (I := I) U) x slots =
      metricRicci (I := I) (M := M) g (x : M) slots := by
  have hslots : slots = vec2 (I := I) (slots 0) (slots 1) := by
    funext q; fin_cases q <;> rfl
  have hslotsM : (slots : Fin 2 → TangentSpace I (x : M)) =
      vec2 (I := I) (x := (x : M)) (slots 0) (slots 1) := hslots
  rw [metricRicci_apply, metricRicci_apply, metricRicciAt_eq_trace, metricRicciAt_eq_trace]
  conv_lhs => rw [hslots]
  conv_rhs => rw [hslotsM]
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    Module.finBasis ℝ E
  let bM : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (x : M)) := b
  rw [ricciFromRm13At_apply_basis_trace (I := I) (M := U) b
      (metricRm13At (I := I) (g.restrictOpen U) x) (slots 0) (slots 1),
    ricciFromRm13At_apply_basis_trace (I := I) (M := M) bM
      (metricRm13At (I := I) g (x : M)) (slots 0) (slots 1)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hXs := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) (x : M) (bM a)
  have hYs := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) (x : M) (slots 0)
  have hZs := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) (x : M) (slots 1)
  let Xs := hXs.choose
  let Ys := hYs.choose
  let Zs := hZs.choose
  have hXs_eq : Xs (x : M) = bM a := hXs.choose_spec
  have hYs_eq : Ys (x : M) = slots 0 := hYs.choose_spec
  have hZs_eq : Zs (x : M) = slots 1 := hZs.choose_spec
  let XsU : ContMDiffSection I E ∞ (TangentSpace I : U → Type _) :=
    ⟨restrictOpenTangentField (I := I) U (fun p : M => Xs p),
      contMDiff_restrictOpen_section (I := I) U Xs⟩
  let YsU : ContMDiffSection I E ∞ (TangentSpace I : U → Type _) :=
    ⟨restrictOpenTangentField (I := I) U (fun p : M => Ys p),
      contMDiff_restrictOpen_section (I := I) U Ys⟩
  let ZsU : ContMDiffSection I E ∞ (TangentSpace I : U → Type _) :=
    ⟨restrictOpenTangentField (I := I) U (fun p : M => Zs p),
      contMDiff_restrictOpen_section (I := I) U Zs⟩
  have hXsU_eq : XsU x = b a := by
    change restrictOpenTangentField (I := I) U (fun p : M => Xs p) x = _
    rw [restrictOpenTangentField_apply, hXs_eq]; rfl
  have hYsU_eq : YsU x = slots 0 := by
    change restrictOpenTangentField (I := I) U (fun p : M => Ys p) x = _
    rw [restrictOpenTangentField_apply, hYs_eq]
  have hZsU_eq : ZsU x = slots 1 := by
    change restrictOpenTangentField (I := I) U (fun p : M => Zs p) x = _
    rw [restrictOpenTangentField_apply, hZs_eq]
  have hvecU : vec3 (I := I) (b a) (slots 0) (slots 1) =
      vec3 (I := I) (XsU x) (YsU x) (ZsU x) := by
    rw [hXsU_eq, hYsU_eq, hZsU_eq]
  have hvecM : vec3 (I := I) (x := (x : M)) (bM a) (slots 0) (slots 1) =
      vec3 (I := I) (Xs (x : M)) (Ys (x : M)) (Zs (x : M)) := by
    rw [hXs_eq, hYs_eq, hZs_eq]
  rw [hvecU, hvecM]
  change CovariantDerivative.riemannCurvatureAt (metricCov (I := I) (g.restrictOpen U))
        (metricCov_smooth (I := I) _) x (dualToCotangent (I := I) (b.coord a))
        (vec3 (XsU x) (YsU x) (ZsU x)) =
      CovariantDerivative.riemannCurvatureAt (metricCov (I := I) g) (metricCov_smooth (I := I) g)
        (x : M) (dualToCotangent (I := I) (bM.coord a))
        (vec3 (Xs (x : M)) (Ys (x : M)) (Zs (x : M)))
  rw [CovariantDerivative.riemannCurvatureAt_apply_smooth,
    CovariantDerivative.riemannCurvatureAt_apply_smooth]
  change (cotangentToDual (I := I) (dualToCotangent (I := I) (b.coord a)))
      (connectionRiemannCurvatureField (I := I) (metricCov (I := I) (g.restrictOpen U))
        (restrictOpenTangentField (I := I) U (fun p : M => Xs p))
        (restrictOpenTangentField (I := I) U (fun p : M => Ys p))
        (restrictOpenTangentField (I := I) U (fun p : M => Zs p)) x) =
    (cotangentToDual (I := I) (dualToCotangent (I := I) (bM.coord a)))
      (connectionRiemannCurvatureField (I := I) (metricCov (I := I) g)
        (fun p : M => Xs p) (fun p : M => Ys p) (fun p : M => Zs p) (x : M))
  rw [connectionRiemannCurvatureField_restrictOpen (I := I) g U Xs Ys Zs x]
  rfl

private lemma scalar_restrictOpen_general
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    [T2Space U] [IsManifold I 1 U] (x : U) :
    metricScalarAt (I := I) (M := U) (g.restrictOpen (I := I) U) x =
      metricScalarAt (I := I) (M := M) g (x : M) := by
  classical
  obtain ⟨bU, hbU⟩ := exists_orthonormal_basis (I := I) (M := U) (g.restrictOpen U) x
  let bM : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I (x : M)) :=
    bU
  have hbM : ∀ i j, g.inner (x : M) (bM i) (bM j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    have h := hbU i j
    rw [SmoothRiemannianMetric.restrictOpen_inner] at h
    exact h
  have hinvU : MetricInverseInBasis (I := I) (M := U) (g.restrictOpen U) x bU
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) :=
    metricInverseInBasis_of_orthonormal (I := I) (M := U) (g.restrictOpen U) bU hbU
  have hinvM : MetricInverseInBasis (I := I) (M := M) g (x : M) bM
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) :=
    metricInverseInBasis_of_orthonormal (I := I) (M := M) g bM hbM
  rw [metricScalarAt_def, metricScalarAt_def,
    metricTracePair0SAt_eq_sum_basis (I := I) (M := U) (g.restrictOpen U) bU _ hinvU,
    metricTracePair0SAt_eq_sum_basis (I := I) (M := M) g bM _ hinvM]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← metricRicci_apply, ← metricRicci_apply]
  exact metricRicci_restrictOpen_general (I := I) g U x (vec2 (bU i) (bU j))

private lemma perelman_prop9_1_of_isInteriorPoint
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [T3Space M]
    (D : RealTimeInterval) (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (hDT : ∀ t ∈ D.carrier, t ≤ T) (hD0 : ∀ t ∈ D.carrier, 0 ≤ t)
    (f : ℝ → M → ℝ)
    (hfjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ))
    (hu : ∀ t ∈ D.regular, t < T → ∀ y : M,
      conjHeatOp (I := I) S (perelmanU (M := M) (Module.finrank ℝ E) T f) t y = 0)
    {t : ℝ} (ht : t ∈ D.regular) (htT : t < T)
    {y : M} (hy : I.IsInteriorPoint y) :
    conjHeatOp (I := I) S (perelmanV (I := I) S (Module.finrank ℝ E) T f) t y =
      -2 * (T - t) *
        perelmanHarnackNormSq (I := I) S T f t
          (contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
            (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds htT))) y *
        perelmanU (M := M) (Module.finrank ℝ E) T f t y := by
  let U : TopologicalSpace.Opens M := Manifold.intrinsicInterior I ∞ (by simp)
  have hyU : y ∈ U := hy
  let yU : U := ⟨y, hyU⟩
  have : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have : IsManifold I 1 U := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) U := by
    change IsManifold I ∞ U; infer_instance
  let L := BoundarylessLift I U
  have : SigmaCompactSpace L :=
    ⟨⟨fun n => (BoundarylessLift.homeomorph (I := I) (M := U)).symm '' compactCovering U n,
      fun n => (@isCompact_compactCovering U _ _ n).image
        (BoundarylessLift.homeomorph (I := I) (M := U)).symm.continuous,
      by
        rw [← Set.image_iUnion, iUnion_compactCovering, Set.image_univ]
        exact (BoundarylessLift.homeomorph (I := I) (M := U)).symm.range_eq_univ⟩⟩
  have : T3Space L :=
    (BoundarylessLift.homeomorph (I := I) (M := U)).symm.t3Space
  have : IsManifold 𝓘(ℝ, E) 1 L := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  have : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) L := by
    change IsManifold 𝓘(ℝ, E) ∞ L; infer_instance
  let Φ : L ≃ₘ^∞⟮𝓘(ℝ, E), I⟯ U := BoundarylessLift.interiorDiffeomorph (I := I) (M := U)
  let SU : SolutionOn (I := I) (M := U) D :=
    CheegerGromovCompactness.solutionOnRestrictOpen (I := I) S U
  have hscU : ∀ s : ℝ, ∀ z : U, SU.scalar s z = S.scalar s (z : M) := fun s z =>
    scalar_restrictOpen_general (I := I) (S.base.metric s) U z
  have hSU : IsSolutionOn (I := I) SU :=
    { smoothMetric := CheegerGromovCompactness.metricFamilySmoothOn_restrictOpen (I := I) S hS U
      smoothConnection := fun t =>
        leviCivitaConnection_contMDiffCovariantDerivative (I := I) (SU.base.metric (t : ℝ))
      equation := by
        intro t z X Y
        let XM : TangentSpace I (z : M) := X
        let YM : TangentSpace I (z : M) := Y
        have heq := hS.equation t (z : M) XM YM
        have hric : RicciAtFamily.toTensorField (I := I) SU.ricciAt (t : ℝ) z X Y =
            RicciAtFamily.toTensorField (I := I) S.ricciAt (t : ℝ) (z : M) XM YM := by
          simp only [RicciAtFamily.toTensorField_apply]
          change metricRicciAt (I := I) ((S.base.metric (t : ℝ)).restrictOpen U) z (vec2 X Y) =
            metricRicciAt (I := I) (S.base.metric (t : ℝ)) (z : M) (vec2 XM YM)
          rw [← metricRicci_apply, ← metricRicci_apply]
          exact metricRicci_restrictOpen_general (I := I) (S.base.metric (t : ℝ)) U z (vec2 X Y)
        rw [hric]
        exact heq
      scalarCont := by
        have heq : (fun q : ℝ × U => SU.scalar q.1 q.2) =
            (fun p : ℝ × M => S.scalar p.1 p.2) ∘ fun q : ℝ × U => (q.1, (q.2 : M)) := by
          funext q; exact hscU q.1 q.2
        rw [heq]
        exact hS.scalarCont.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
          (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
      scalarTime := fun htK hKsub z => by
        have heq : (fun s : ℝ => SU.scalar s z) = fun s => S.scalar s (z : M) := by
          funext s; exact hscU s z
        rw [heq]
        exact hS.scalarTime htK hKsub (z : M)
      ricciCont := by
        apply tensor0SFamilyContinuousOnSet.congr
          (tensor0SFamilyContinuousOnSet.restrictOpen (I := I) (fun t z => S.ricci t z)
            hS.ricciCont U)
        intro s _hs z
        ext slots
        change metricRicci (I := I) (M := M) (S.base.metric s) (z : M)
            (fun q => mfderiv I I (Subtype.val : U → M) z (slots q)) =
          metricRicci (I := I) (M := U) (SU.base.metric s) z slots
        simp_rw [mfderiv_subtype_val_apply]
        exact (metricRicci_restrictOpen_general (I := I) (S.base.metric s) U z slots).symm
      rm04Cont := CheegerGromovCompactness.rm04Cont_restrictOpen (I := I) S hS U
      ricciNormSpace := fun t _ht z =>
        CheegerGromovCompactness.ricciNormSpace_restrictOpen (I := I) S U t z
      ricciNormGrad := by
        intro s _hs z
        have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) (ricciNorm (I := I) SU s) := by
          refine (contMDiff_normSq_twoTensor (I := I) (M := U) (SU.family.metric s)
            (metricRicci (I := I) (M := U) (SU.family.metric s))).congr ?_
          intro w
          simp only [ricciNorm, SolutionOn.ricci, SolutionOn.family,
            SolutionFamily.ricci_apply, SolutionFamily.ricciAt, metricRicci_apply]
        exact gradientFun_mdiffAt (I := I) (SU.family.metric s) hsmooth z }
  let SL : SolutionOn (I := 𝓘(ℝ, E)) (M := L) D := SolutionOn.pullback SU Φ
  have hSL : IsSolutionOn (I := 𝓘(ℝ, E)) SL := IsSolutionOn.pullback SU hSU Φ
  let fU : ℝ → U → ℝ := fun s z => f s (z : M)
  let fL : ℝ → L → ℝ := fun s z => fU s (Φ z)
  have hfjointU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × U => fU q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ) := by
    have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × U => (q.1, (q.2 : M))) :=
      contMDiff_fst.prodMk ((contMDiff_subtype_val (I := I) (U := U)).comp contMDiff_snd)
    exact hfjoint.comp hmap.contMDiffOn (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have hfjointL : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × L => fL q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ) := by
    have hmap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × L => (q.1, Φ q.2)) :=
      contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
    exact hfjointU.comp hmap.contMDiffOn (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have huU_eq (s : ℝ) : perelmanU (M := U) (Module.finrank ℝ E) T fU s =
      fun z : U => perelmanU (M := M) (Module.finrank ℝ E) T f s (z : M) := rfl
  have huL_eq (s : ℝ) : perelmanU (M := L) (Module.finrank ℝ E) T fL s =
      perelmanU (M := U) (Module.finrank ℝ E) T fU s ∘ (Φ : L → U) := rfl
  have hgradU (s : ℝ) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (z : U) :
      (SU.base.metric s).inner z
        (gradientFun (I := I) (SU.base.metric s) (fun w : U => φ (w : M)) z)
          (gradientFun (I := I) (SU.base.metric s) (fun w : U => φ (w : M)) z) =
        (S.base.metric s).inner (z : M) (gradientFun (I := I) (S.base.metric s) φ (z : M))
          (gradientFun (I := I) (S.base.metric s) φ (z : M)) := by
    have hg := gradFun_restrictOpen (I := I) (S.base.metric s) U φ z
      (hφ.mdifferentiable (by simp) (z : M))
    rw [mfderiv_subtype_val_apply] at hg
    change ((S.base.metric s).restrictOpen U).inner z _ _ = _
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    change (S.base.metric s).inner (z : M)
      (gradFun (I := I) ((S.base.metric s).restrictOpen U) (fun w : U => φ (w : M)) z)
      (gradFun (I := I) ((S.base.metric s).restrictOpen U) (fun w : U => φ (w : M)) z) = _
    rw [hg]
    rfl
  have hgradL (s : ℝ) {φ : U → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (z : L) :
      (SL.base.metric s).inner z (gradientFun (I := 𝓘(ℝ, E)) (SL.base.metric s) (φ ∘ (Φ : L → U)) z)
          (gradientFun (I := 𝓘(ℝ, E)) (SL.base.metric s) (φ ∘ (Φ : L → U)) z) =
        (SU.base.metric s).inner (Φ z) (gradientFun (I := I) (SU.base.metric s) φ (Φ z))
          (gradientFun (I := I) (SU.base.metric s) φ (Φ z)) := by
    have hg := gradientFun_pullbackCross (I := 𝓘(ℝ, E)) (J := I) (SU.base.metric s) Φ φ z
      (hφ.mdifferentiable (by simp) (Φ z))
    dsimp only [SL, SolutionOn.pullback]
    rw [hg, Diffeomorph.pullbackMetricCross_inner]
    have hcoe := Φ.mfderivToContinuousLinearEquiv_coe (by simp : (∞ : WithTop ℕ∞) ≠ 0) (x := z)
    have hmap : mfderiv 𝓘(ℝ, E) I (Φ : L → U) z
        ((Φ.mfderivToContinuousLinearEquiv (by simp) z).symm
          (gradientFun (I := I) (SU.base.metric s) φ (Φ z))) =
        gradientFun (I := I) (SU.base.metric s) φ (Φ z) := by
      rw [← hcoe]
      exact (Φ.mfderivToContinuousLinearEquiv (by simp) z).apply_symm_apply _
    rw [hmap]
  have hlapU (s : ℝ) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (z : U) :
      laplacianAt (I := I) (flowG (I := I) SU) s (fun w : U => φ (w : M)) z =
        laplacianAt (I := I) (flowG (I := I) S) s φ (z : M) := by
    change laplacian (I := I) (leviCivitaConnection ((S.base.metric s).restrictOpen U))
        ((S.base.metric s).restrictOpen U) (fun w : U => φ (w : M)) z =
      laplacian (I := I) (leviCivitaConnection (S.base.metric s)) (S.base.metric s) φ (z : M)
    exact laplacian_restrictOpen (I := I) (S.base.metric s) U φ hφ z
  have hlapL (s : ℝ) {φ : U → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (z : L) :
      laplacianAt (I := 𝓘(ℝ, E)) (flowG (I := 𝓘(ℝ, E)) SL) s (φ ∘ (Φ : L → U)) z =
        laplacianAt (I := I) (flowG (I := I) SU) s φ (Φ z) := by
    change laplacian (I := 𝓘(ℝ, E))
        (leviCivitaConnection (Diffeomorph.pullbackMetricCross (SU.base.metric s) Φ))
        (Diffeomorph.pullbackMetricCross (SU.base.metric s) Φ) (φ ∘ (Φ : L → U)) z =
      laplacian (I := I) (leviCivitaConnection (SU.base.metric s)) (SU.base.metric s) φ (Φ z)
    exact laplacian_pullbackCross (I := 𝓘(ℝ, E)) (J := I) (SU.base.metric s) Φ
      (hφ.contMDiffAt.of_le (by decide))
  have hU_slice (s : ℝ) (hs : s ∈ D.regular) (hsT : s < T) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (perelmanU (M := M) (Module.finrank ℝ E) T f s) := by
    exact contMDiffOn_slice_of_mem_nhds (I := I) (M := M)
      (perelmanU_jointSmooth (Module.finrank ℝ E) T hfjoint)
      (Filter.inter_mem (D.regular_mem_nhds hs) (isOpen_Iio.mem_nhds hsT))
  have huL : ∀ s ∈ D.regular, s < T → ∀ z : L,
      conjHeatOp (I := 𝓘(ℝ, E)) SL (perelmanU (M := L) (Module.finrank ℝ E) T fL) s z = 0 := by
    intro s hs hsT z
    have hus := hU_slice s hs hsT
    have husU : ContMDiff I 𝓘(ℝ, ℝ) ∞ (perelmanU (M := U) (Module.finrank ℝ E) T fU s) :=
      hus.comp (contMDiff_subtype_val (I := I) (U := U))
    unfold conjHeatOp
    have hderiv :
        deriv (fun s' => perelmanU (M := L) (Module.finrank ℝ E) T fL s' z) s =
          deriv (fun s' => perelmanU (M := M) (Module.finrank ℝ E) T f s' ((Φ z : U) : M)) s := rfl
    have hlap :
        laplacianAt (I := 𝓘(ℝ, E)) (flowG (I := 𝓘(ℝ, E)) SL) s
            (perelmanU (M := L) (Module.finrank ℝ E) T fL s) z =
          laplacianAt (I := I) (flowG (I := I) S) s
            (perelmanU (M := M) (Module.finrank ℝ E) T f s) ((Φ z : U) : M) := by
      rw [huL_eq s, hlapL s husU z, huU_eq s, hlapU s hus (Φ z)]
    have hsc : SL.scalar s z = S.scalar s ((Φ z : U) : M) := by
      rw [SolutionOn.pullback_scalar (I := 𝓘(ℝ, E)) SU Φ s z, hscU s (Φ z)]
    rw [hderiv, hlap, hsc]
    exact hu s hs hsT ((Φ z : U) : M)
  have hpropL := perelman_prop9_1_boundaryless (I := 𝓘(ℝ, E)) (M := L) D hD SL hSL T hDT hD0
    fL hfjointL huL t ht htT (Φ.symm yU)
  have hf_slice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) :=
    contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
      (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds htT))
  have hf_sliceU : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fU t) :=
    hf_slice.comp (contMDiff_subtype_val (I := I) (U := U))
  have hvU_eq (s : ℝ) (hs : s ∈ D.regular) (hsT : s < T) (z : U) :
      GenericTypeI.PendingPreview.perelmanV (I := I) SU (Module.finrank ℝ E) T fU s z =
        GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f s (z : M) := by
    have hfs := contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
      (Filter.inter_mem (D.regular_mem_nhds hs) (isOpen_Iio.mem_nhds hsT))
    unfold GenericTypeI.PendingPreview.perelmanV
    dsimp only
    rw [hlapU s hfs z, hgradU s hfs z, hscU s z]
    rfl
  have hvL_eq (s : ℝ) (hs : s ∈ D.regular) (hsT : s < T) (z : L) :
      GenericTypeI.PendingPreview.perelmanV (I := 𝓘(ℝ, E)) SL (Module.finrank ℝ E) T fL s z =
        GenericTypeI.PendingPreview.perelmanV (I := I) SU (Module.finrank ℝ E) T fU s (Φ z) := by
    have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fU s) :=
      ((contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
        (Filter.inter_mem (D.regular_mem_nhds hs) (isOpen_Iio.mem_nhds hsT))).comp
        (contMDiff_subtype_val (I := I) (U := U))).congr fun _ => rfl
    unfold GenericTypeI.PendingPreview.perelmanV
    dsimp only
    rw [show fL s = fU s ∘ (Φ : L → U) from rfl, hlapL s hfs z, hgradL s hfs z,
      SolutionOn.pullback_scalar (I := 𝓘(ℝ, E)) SU Φ s z]
    rfl
  have hvL_nhds :
      (fun s => GenericTypeI.PendingPreview.perelmanV (I := 𝓘(ℝ, E)) SL
          (Module.finrank ℝ E) T fL s (Φ.symm yU)) =ᶠ[𝓝 t]
      (fun s => GenericTypeI.PendingPreview.perelmanV (I := I) S
          (Module.finrank ℝ E) T f s y) := by
    filter_upwards [Filter.inter_mem (D.regular_isOpen.mem_nhds ht)
      (isOpen_Iio.mem_nhds htT)] with s hs
    rw [hvL_eq s hs.1 hs.2 (Φ.symm yU), hvU_eq s hs.1 hs.2 (Φ (Φ.symm yU)), Φ.apply_symm_apply]
  have hv_slice : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t) := by
    intro z
    have hv_eq_y : GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t =
        fun w : M =>
          ((T - t) * (2 * laplacianAt (I := I) (flowG (I := I) S) t (f t) w -
            (S.base.metric t).inner w (gradientFun (I := I) (S.base.metric t) (f t) w)
              (gradientFun (I := I) (S.base.metric t) (f t) w) +
            S.scalar t w) + f t w - (Module.finrank ℝ E : ℝ)) *
          perelmanU (M := M) (Module.finrank ℝ E) T f t w := rfl
    have hlap_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun w : M => laplacianAt (I := I) (flowG (I := I) S) t (f t) w) := by
      have hcongr : (fun w : M => laplacianAt (I := I) (flowG (I := I) S) t (f t) w) =
          (fun w : M => metricTracePair0SAt (I := I) (S.base.metric t)
            (hessianSec (I := I) (metricCov (I := I) (S.base.metric t))
              (metricCov_smooth (I := I) _) (f t) hf_slice w)) := by
        funext w
        change laplacian (I := I) (leviCivitaConnection (S.base.metric t))
            (S.base.metric t) (f t) w = _
        exact laplacian_eq_metricTrace_hessian (I := I)
          (metricCov (I := I) (S.base.metric t)) (metricCov_smooth (I := I) _)
          (S.base.metric t)
          (by simpa [metricCov] using leviCivitaConnection_isMetricCompatible (S.base.metric t))
          hf_slice w
      rw [hcongr]
      exact trace02_smooth (I := I) (S.base.metric t)
        (hessianSec (I := I) (metricCov (I := I) (S.base.metric t))
          (metricCov_smooth (I := I) _) (f t) hf_slice)
    have hgrad_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun w : M => (S.base.metric t).inner w
          (gradientFun (I := I) (S.base.metric t) (f t) w)
          (gradientFun (I := I) (S.base.metric t) (f t) w)) := by
      intro w
      let g_t := S.base.metric t
      let Ggrad := (DifferentialGeometry.Geometry.Operator.WithBoundary.gradFun_contMDiff_total
        (I := I) g_t hf_slice).contMDiffAt (x := w)
      have hm := (hS.smoothMetric.metricCLMSmoothAt (t := t) (x := w)
        (D.regular_isOpen.mem_nhds ht)).comp w (contMDiffAt_const.prodMk contMDiffAt_id)
      have htot : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun p : M => (⟨p, g_t.inner p (gradientFun (I := I) g_t (f t) p)
            (gradientFun (I := I) g_t (f t) p)⟩ : TotalSpace ℝ (Bundle.Trivial M ℝ))) w :=
        hm.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) Ggrad Ggrad
      exact (Bundle.contMDiffAt_totalSpace.mp htot).2
    have hsc_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun w : M => S.scalar t w) :=
      contMDiffOn_slice_of_mem_nhds (I := I) (M := M) (scalar_joint S hS)
        (D.regular_isOpen.mem_nhds ht)
    have hu_sm := hU_slice t ht htT
    rw [hv_eq_y]
    exact (((contMDiffAt_const.mul
      (((contMDiffAt_const.mul (hlap_sm z)).sub (hgrad_sm z)).add (hsc_sm z))).add
      (hf_slice z)).sub contMDiffAt_const).mul (hu_sm z)
  have hv_sliceU : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (GenericTypeI.PendingPreview.perelmanV (I := I) SU (Module.finrank ℝ E) T fU t) := by
    have hcomp := hv_slice.comp (contMDiff_subtype_val (I := I) (U := U))
    refine hcomp.congr fun z => ?_
    exact hvU_eq t ht htT z
  have hvL_eq_t : GenericTypeI.PendingPreview.perelmanV (I := 𝓘(ℝ, E)) SL
        (Module.finrank ℝ E) T fL t =
      GenericTypeI.PendingPreview.perelmanV (I := I) SU (Module.finrank ℝ E) T fU t ∘
        (Φ : L → U) := by
    funext z; exact hvL_eq t ht htT z
  have hvU_eq_t : GenericTypeI.PendingPreview.perelmanV (I := I) SU (Module.finrank ℝ E) T fU t =
      fun z : U => GenericTypeI.PendingPreview.perelmanV (I := I) S
        (Module.finrank ℝ E) T f t (z : M) := by
    funext z; exact hvU_eq t ht htT z
  have hconj :
      conjHeatOp (I := 𝓘(ℝ, E)) SL
          (GenericTypeI.PendingPreview.perelmanV (I := 𝓘(ℝ, E)) SL (Module.finrank ℝ E) T fL)
          t (Φ.symm yU) =
        conjHeatOp (I := I) S
          (GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f) t y := by
    unfold conjHeatOp
    rw [hvL_nhds.deriv_eq, hvL_eq_t, hlapL t hv_sliceU (Φ.symm yU), Φ.apply_symm_apply,
      hvU_eq_t, hlapU t hv_slice yU,
      SolutionOn.pullback_scalar (I := 𝓘(ℝ, E)) SU Φ t (Φ.symm yU),
      Φ.apply_symm_apply, hscU t yU]
    rfl
  have hnorm :
      perelmanHarnackNormSq (I := 𝓘(ℝ, E)) SL T fL t
          (contMDiffOn_slice_of_mem_nhds (I := 𝓘(ℝ, E)) (M := L) hfjointL
            (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds htT)))
          (Φ.symm yU) =
        perelmanHarnackNormSq (I := I) S T f t hf_slice y := by
    let gM := S.base.metric t
    let gU := SU.base.metric t
    let gL := SL.base.metric t
    have _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
      change IsManifold I ∞ M; infer_instance
    let AL : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := L) 2 (Φ.symm yU) :=
      metricRicciAt (I := 𝓘(ℝ, E)) gL (Φ.symm yU) +
        hessianSec (I := 𝓘(ℝ, E)) (metricCov (I := 𝓘(ℝ, E)) gL) (metricCov_smooth (I := 𝓘(ℝ, E)) gL)
          (fL t) (hf_sliceU.comp Φ.contMDiff) (Φ.symm yU) -
        (1 / (2 * (T - t))) • metricTensorField (I := 𝓘(ℝ, E)) gL (Φ.symm yU)
    let AU : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := U) 2 yU :=
      metricRicciAt (I := I) gU yU +
        hessianSec (I := I) (metricCov (I := I) gU) (metricCov_smooth (I := I) gU)
          (fU t) hf_sliceU yU -
        (1 / (2 * (T - t))) • metricTensorField (I := I) gU yU
    let AM : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 y :=
      metricRicciAt (I := I) gM y +
        hessianSec (I := I) (metricCov (I := I) gM) (metricCov_smooth (I := I) gM)
          (f t) hf_slice y -
        (1 / (2 * (T - t))) • metricTensorField (I := I) gM y
    have hALU : ∀ slots : Fin 2 → TangentSpace 𝓘(ℝ, E) (Φ.symm yU),
        AL slots = AU (fun q => mfderiv 𝓘(ℝ, E) I (Φ : L → U) (Φ.symm yU) (slots q)) := by
      intro slots
      change (metricRicci (I := 𝓘(ℝ, E)) gL (Φ.symm yU) slots +
          hessianSec (I := 𝓘(ℝ, E)) (metricCov (I := 𝓘(ℝ, E)) gL)
            (metricCov_smooth (I := 𝓘(ℝ, E)) gL)
            (fL t) (hf_sliceU.comp Φ.contMDiff) (Φ.symm yU) slots) -
          (1 / (2 * (T - t))) * gL.inner (Φ.symm yU) (slots 0) (slots 1) =
        (metricRicci (I := I) gU yU
            (fun q => mfderiv 𝓘(ℝ, E) I (Φ : L → U) (Φ.symm yU) (slots q)) +
          hessianSec (I := I) (metricCov (I := I) gU) (metricCov_smooth (I := I) gU)
            (fU t) hf_sliceU yU
            (fun q => mfderiv 𝓘(ℝ, E) I (Φ : L → U) (Φ.symm yU) (slots q))) -
          (1 / (2 * (T - t))) * gU.inner yU
            (mfderiv 𝓘(ℝ, E) I (Φ : L → U) (Φ.symm yU) (slots 0))
            (mfderiv 𝓘(ℝ, E) I (Φ : L → U) (Φ.symm yU) (slots 1))
      have hric : metricRicci (I := 𝓘(ℝ, E)) gL (Φ.symm yU) slots =
          metricRicci (I := I) gU (Φ (Φ.symm yU))
            (fun q => mfderiv 𝓘(ℝ, E) I (Φ : L → U) (Φ.symm yU) (slots q)) :=
        DifferentialGeometry.CheegerGromovCompactness.metricRicci_cross
          (I := 𝓘(ℝ, E)) (J := I) gU Φ (Φ.symm yU) slots
      have hhess := hessianSec_pullbackCross (I := 𝓘(ℝ, E)) (J := I) gU Φ hf_sliceU (Φ.symm yU)
        slots
      have hg : gL.inner (Φ.symm yU) (slots 0) (slots 1) =
          gU.inner (Φ (Φ.symm yU))
            (mfderiv 𝓘(ℝ, E) I (Φ : L → U) (Φ.symm yU) (slots 0))
            (mfderiv 𝓘(ℝ, E) I (Φ : L → U) (Φ.symm yU) (slots 1)) :=
        Diffeomorph.pullbackMetricCross_inner gU Φ (Φ.symm yU) (slots 0) (slots 1)
      rw [Φ.apply_symm_apply] at hric hhess hg
      change _ = metricRicci (I := I) gU yU _ at hric
      change hessianSec (I := 𝓘(ℝ, E)) (metricCov (I := 𝓘(ℝ, E)) gL)
          (metricCov_smooth (I := 𝓘(ℝ, E)) gL) (fL t) (hf_sliceU.comp Φ.contMDiff) (Φ.symm yU)
          slots =
        hessianSec (I := I) (metricCov (I := I) gU) (metricCov_smooth (I := I) gU)
          (fU t) hf_sliceU yU
          (fun q => mfderiv 𝓘(ℝ, E) I (Φ : L → U) (Φ.symm yU) (slots q)) at hhess
      rw [hric, hhess, hg]
      rfl
    have hnormLU : normSq0S (I := 𝓘(ℝ, E)) gL (Φ.symm yU) 2 AL =
        normSq0S (I := I) gU yU 2 AU := by
      obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := 𝓘(ℝ, E)) gL (Φ.symm yU)
      have h := CheegerGromovCompactness.normSq0S_pullbackCross_eval_of_orthonormal
        (I := 𝓘(ℝ, E)) (J := I) gU Φ (Φ.symm yU) 2 basis hON AL AU (fun slots => hALU slots)
      change normSq0S (I := 𝓘(ℝ, E)) gL (Φ.symm yU) 2 AL =
          normSq0S (I := I) gU (Φ (Φ.symm yU)) 2 AU at h
      rw [Φ.apply_symm_apply] at h
      exact h
    have hAUM : AU = AM := by
      ext slots
      change (metricRicci (I := I) gU yU slots +
          hessianSec (I := I) (metricCov (I := I) gU) (metricCov_smooth (I := I) gU)
            (fU t) hf_sliceU yU slots) -
          (1 / (2 * (T - t))) * gU.inner yU (slots 0) (slots 1) =
        (metricRicci (I := I) gM y slots +
          hessianSec (I := I) (metricCov (I := I) gM) (metricCov_smooth (I := I) gM)
            (f t) hf_slice y slots) -
          (1 / (2 * (T - t))) * gM.inner y (slots 0) (slots 1)
      have hric : metricRicci (I := I) gU yU slots = metricRicci (I := I) gM y slots :=
        metricRicci_restrictOpen_general (I := I) gM U yU slots
      have hhess := hessianSec_restrictOpen (I := I) gM U hf_slice yU slots
      simp_rw [mfderiv_subtype_val_apply] at hhess
      change hessianSec (I := I) (metricCov (I := I) gU) (metricCov_smooth (I := I) gU)
          (fU t) hf_sliceU yU slots =
        hessianSec (I := I) (metricCov (I := I) gM) (metricCov_smooth (I := I) gM)
          (f t) hf_slice y slots at hhess
      have hg' : gU.inner yU (slots 0) (slots 1) = gM.inner y (slots 0) (slots 1) :=
        SmoothRiemannianMetric.restrictOpen_inner gM U yU (slots 0) (slots 1)
      rw [hric, hhess, hg']
    have hnormUM : normSq0S (I := I) gU yU 2 AU = normSq0S (I := I) gM y 2 AM := by
      rw [hAUM]
      exact normSq0S_restrictOpen_apply (I := I) gM U 2 yU AM
    change normSq0S (I := 𝓘(ℝ, E)) gL (Φ.symm yU) 2 AL =
      normSq0S (I := I) gM y 2 AM
    exact hnormLU.trans hnormUM
  have hu_pt : perelmanU (M := L) (Module.finrank ℝ E) T fL t (Φ.symm yU) =
      perelmanU (M := M) (Module.finrank ℝ E) T f t y := by
    simp only [perelmanU, fL, fU, Φ.apply_symm_apply]; rfl
  rw [← hconj, hpropL, hnorm, hu_pt]

private lemma laplacian_and_normGradSq_jointSmooth
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) (T : ℝ) {f : ℝ → M → ℝ}
    (hfjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => laplacianAt (I := I) (flowG (I := I) S) q.1 (f q.1) q.2)
      ((D.regular ∩ Set.Iio T) ×ˢ Set.univ) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (S.base.metric q.1).inner q.2
        (gradientFun (I := I) (S.base.metric q.1) (f q.1) q.2)
        (gradientFun (I := I) (S.base.metric q.1) (f q.1) q.2))
      ((D.regular ∩ Set.Iio T) ×ˢ Set.univ) := by
  have hmain : ∀ p ∈ ((D.regular ∩ Set.Iio T) ×ˢ (Set.univ : Set M)),
      ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => laplacianAt (I := I) (flowG (I := I) S) q.1 (f q.1) q.2)
        ((D.regular ∩ Set.Iio T) ×ˢ Set.univ) p ∧
      ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => (S.base.metric q.1).inner q.2
          (gradientFun (I := I) (S.base.metric q.1) (f q.1) q.2)
          (gradientFun (I := I) (S.base.metric q.1) (f q.1) q.2))
        ((D.regular ∩ Set.Iio T) ×ˢ Set.univ) p := by
    classical
    let d := Module.finrank ℝ E
    let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
    intro ⟨s₀, x₀⟩ ⟨⟨hs₀, hs₀T⟩, _⟩
    let e := trivializationAt E (TangentSpace I : M → Type _) x₀
    have hx₀e : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have hex (i : Fin d) := ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := TangentSpace I) (n := (⊤ : ℕ∞)) x₀ (e.symmL ℝ x₀ (b i))
    let V : Fin d → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
      fun i => (hex i).choose
    have hVx₀ (i : Fin d) : V i x₀ = e.symmL ℝ x₀ (b i) := (hex i).choose_spec
    let C : M → Matrix (Fin d) (Fin d) ℝ := fun y i j =>
      b.repr (e.continuousLinearMapAt ℝ y (V i y)) j
    have hCcont : ContinuousOn C e.baseSet := by
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      have hev : ContinuousOn (fun y : M => (e ⟨y, V i y⟩).2) e.baseSet := by
        have hsrc : MapsTo (fun y : M => (⟨y, V i y⟩ : TotalSpace E (TangentSpace I)))
            e.baseSet e.source := by
          intro y hy; exact (e.mem_source).mpr hy
        exact (e.continuousOn_toFun.comp
          ((V i).contMDiff.continuous.continuousOn) hsrc).snd
      have hcongr : EqOn (fun y : M => C y i j) (fun y : M => b.repr (e ⟨y, V i y⟩).2 j)
          e.baseSet := by
        intro y hy
        simp only [C, Trivialization.continuousLinearMapAt_apply]
        rw [e.coe_linearMapAt_of_mem hy]
      exact (((continuous_apply j).comp
        b.equivFun.toLinearMap.continuous_of_finiteDimensional).comp_continuousOn hev).congr hcongr
    have hCx₀ : C x₀ = 1 := by
      ext i j
      simp only [C, Trivialization.continuousLinearMapAt_apply]
      rw [hVx₀, e.coe_linearMapAt_of_mem hx₀e]
      have hinv := congrArg Prod.snd (e.apply_mk_symm hx₀e (b i))
      rw [e.symmL_apply hx₀e]
      dsimp only at hinv ⊢
      rw [hinv, b.repr_self]
      simp [Matrix.one_apply, Finsupp.single_apply]
    let W : Set M := e.baseSet ∩ {y : M | (C y).det ≠ 0}
    have hWopen : IsOpen W := by
      have hdetCont : ContinuousOn (fun y : M => (C y).det) e.baseSet := by
        rw [show (fun y : M => (C y).det) =
            fun y : M => ∑ σ : Equiv.Perm (Fin d),
              ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, C y (σ i) i by
          funext y; simp [Matrix.det_apply, Units.smul_def]]
        exact continuousOn_finsetSum _ fun σ _ =>
          continuousOn_const.mul (continuousOn_finsetProd _ fun i _ =>
            (continuous_apply i).comp_continuousOn
              ((continuous_apply (σ i)).comp_continuousOn hCcont))
      exact ContinuousOn.isOpen_inter_preimage hdetCont e.open_baseSet isOpen_ne
    have hx₀W : x₀ ∈ W := ⟨hx₀e, by simp [hCx₀]⟩
    have hli : ∀ y ∈ W, LinearIndependent ℝ (fun i : Fin d => V i y) := by
      intro y hy
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : (Matrix.transpose (C y)) *ᵥ c = 0 := by
        ext j
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply]
        have h0 : (b.repr (e.continuousLinearMapAt ℝ y (∑ i : Fin d, c i • V i y))) j = 0 := by
          rw [hc, map_zero]
          simp
        rw [map_sum, map_sum] at h0
        simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at h0
        simpa only [C, mul_comm] using h0
      have hdetT : (Matrix.transpose (C y)).det ≠ 0 := by rw [Matrix.det_transpose]; exact hy.2
      have hinv := congrArg (fun u => (Matrix.transpose (C y))⁻¹ *ᵥ u) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact fun i => congrFun hinv i
    let B : ∀ y ∈ W, Module.Basis (Fin d) ℝ (TangentSpace I y) := fun y hy =>
      Module.Basis.mk (hli y hy)
        (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card (hli y hy)).trans
          (by rw [Fintype.card_fin]; rfl))).ge
    have hB_apply : ∀ y (hy : y ∈ W) i, B y hy i = V i y := fun y hy i => by
      simp [B]
    let G : ℝ × M → Matrix (Fin d) (Fin d) ℝ := fun q i j =>
      (S.base.metric q.1).inner q.2 (V i q.2) (V j q.2)
    have hG_smooth : ∀ i j : Fin d,
        ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => G q i j) (s₀, x₀) := by
      intro i j
      exact MetricFamilySmoothOn.pairSmoothAt hS.smoothMetric (D.regular_isOpen.mem_nhds hs₀)
        (fun a : Fin 2 => if a = 0 then V i else V j)
    have hGdet_ne : ∀ s ∈ D.regular, ∀ y ∈ W, (G (s, y)).det ≠ 0 := by
      intro s _hs y hy
      by_contra hdet
      obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      let v : TangentSpace I y := ∑ j : Fin d, c j • V j y
      have hinner0 : ∀ i : Fin d, (S.base.metric s).inner y (V i y) v = 0 := by
        intro i
        change (S.base.metric s).inner y (V i y) (∑ j : Fin d, c j • V j y) = 0
        rw [map_sum]
        have hsum : (∑ j : Fin d, (S.base.metric s).inner y (V i y) (c j • V j y)) =
            (G (s, y) *ᵥ c) i := by
          simp only [Matrix.mulVec, dotProduct, G, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hsum, hc, Pi.zero_apply]
      have hvv : (S.base.metric s).inner y v v = 0 := by
        dsimp only [v]
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, smul_eq_mul, (S.base.metric s).symm y, hinner0 i, mul_zero]
      have hv0 : v = 0 := by
        by_contra hv
        exact ((S.base.metric s).pos y v hv).ne' hvv
      exact hc0 (funext ((Fintype.linearIndependent_iff.mp (hli y hy)) c hv0))
    have hGinv_smooth : ∀ i j : Fin d,
        ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => (G q)⁻¹ i j) (s₀, x₀) := by
      intro i j
      have hfinProd : ∀ (s : Finset (Fin d)) (F : Fin d → ℝ × M → ℝ),
          (∀ k ∈ s, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (F k) (s₀, x₀)) →
          ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q => ∏ k ∈ s, F k q) (s₀, x₀) := by
        intro s F hF
        induction s using Finset.induction with
        | empty => simpa using contMDiffAt_const
        | insert a s ha ih =>
          have hpe : (fun q => ∏ k ∈ insert a s, F k q) =
              fun q => F a q * ∏ k ∈ s, F k q := by
            funext q; exact Finset.prod_insert ha
          rw [hpe]
          exact (hF a (Finset.mem_insert_self a s)).mul
            (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))
      have hdet : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => (G q).det) (s₀, x₀) := by
        have heq : (fun q : ℝ × M => (G q).det) =
            fun q => ∑ σ : Equiv.Perm (Fin d),
              ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin d, G q (σ k) k := by
          funext q; simp [Matrix.det_apply, Units.smul_def]
        rw [heq]
        exact ContMDiffAt.sum fun σ _ =>
          contMDiffAt_const.mul (hfinProd Finset.univ _ fun k _ => hG_smooth (σ k) k)
      have hadj : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => (G q).adjugate i j) (s₀, x₀) := by
        have heq : (fun q : ℝ × M => (G q).adjugate i j) =
            fun q => ((G q).updateRow j (Pi.single i 1)).det := by
          funext q; exact Matrix.adjugate_apply (G q) i j
        rw [heq]
        have hdet_upd : (fun q : ℝ × M => ((G q).updateRow j (Pi.single i 1)).det) =
            fun q => ∑ σ : Equiv.Perm (Fin d),
              ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                ∏ k : Fin d, ((G q).updateRow j (Pi.single i 1)) (σ k) k := by
          funext q; simp [Matrix.det_apply, Units.smul_def]
        rw [hdet_upd]
        refine ContMDiffAt.sum fun σ _ =>
          contMDiffAt_const.mul (hfinProd Finset.univ _ fun k _ => ?_)
        by_cases hσ : σ k = j
        · simp only [hσ, Matrix.updateRow_self]
          exact contMDiffAt_const
        · simp only [Matrix.updateRow_ne hσ]
          exact hG_smooth (σ k) k
      have heq : (fun q : ℝ × M => (G q)⁻¹ i j) =
          fun q => (G q).det⁻¹ * (G q).adjugate i j := by
        funext q
        rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
      rw [heq]
      exact (hdet.inv₀ (hGdet_ne s₀ hs₀ x₀ hx₀W)).mul hadj
    have hf_nhds : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => f q.1 q.2) (s₀, x₀) :=
      hfjoint.contMDiffAt (prod_mem_nhds
        (Filter.inter_mem (D.regular_mem_nhds hs₀) (isOpen_Iio.mem_nhds hs₀T))
        Filter.univ_mem)
    have hdf_smooth (j : Fin d) :
        ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => mvfderiv (I := I) (f q.1) q.2 (V j q.2)) (s₀, x₀) :=
      DifferentialGeometry.contMDiffAt_partial_mvfderiv_apply_infty
        (F := fun p : ℝ × M => f p.1 p.2) hf_nhds (V j).contMDiff.contMDiffAt
    have hddf_smooth (i j : Fin d) :
        ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => mvfderiv (I := I)
            (fun z : M => mvfderiv (I := I) (f q.1) z (V j z)) q.2 (V i q.2)) (s₀, x₀) := by
      let gj : ℝ × M → ℝ := fun p => mvfderiv (I := I) (f p.1) p.2 (V j p.2)
      exact DifferentialGeometry.contMDiffAt_partial_mvfderiv_apply_infty
        (F := gj) (hdf_smooth j) (V i).contMDiff.contMDiffAt
    have hkoszul_smooth (i j k : Fin d) :
        ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M =>
            koszulScalar (I := I) (S.base.metric q.1) (fun y => V i y) (fun y => V j y)
              (fun y => V k y) q.2) (s₀, x₀) := by
      have hd_inner (a b c : Fin d) :
          ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × M => mvfderiv (I := I)
              (fun z : M => (S.base.metric q.1).inner z (V a z) (V b z)) q.2 (V c q.2))
            (s₀, x₀) := by
        have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × M => (S.base.metric q.1).inner q.2 (V a q.2) (V b q.2)) (s₀, x₀) :=
          MetricFamilySmoothOn.pairSmoothAt hS.smoothMetric (D.regular_isOpen.mem_nhds hs₀)
            (fun p : Fin 2 => if p = 0 then V a else V b)
        exact DifferentialGeometry.contMDiffAt_partial_mvfderiv_apply_infty hpair
          (V c).contMDiff.contMDiffAt
      have hbr_inner (a b c : Fin d) :
          ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × M => (S.base.metric q.1).inner q.2 (V a q.2)
              (VectorField.mlieBracket I (fun y => V b y) (fun y => V c y) q.2)) (s₀, x₀) := by
        let Wbc : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
          ⟨VectorField.mlieBracket I (fun y => V b y) (fun y => V c y),
            mlieBracket_contMDiff (I := I) (V b).contMDiff (V c).contMDiff⟩
        exact MetricFamilySmoothOn.pairSmoothAt hS.smoothMetric (D.regular_isOpen.mem_nhds hs₀)
          (fun p : Fin 2 => if p = 0 then V a else Wbc)
      unfold koszulScalar
      exact (((((hd_inner j k i).add (hd_inner k i j)).sub (hd_inner i j k)).sub
        (hbr_inner i j k)).add (hbr_inner j k i)).add (hbr_inner k i j)
    let c : Fin d → ℝ × M → ℝ := fun k q => ∑ l : Fin d, (G q)⁻¹ l k *
      mvfderiv (I := I) (f q.1) q.2 (V l q.2)
    have hc_smooth (k : Fin d) :
        ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (c k) (s₀, x₀) :=
      ContMDiffAt.sum fun l _ => (hGinv_smooth l k).mul (hdf_smooth l)
    let expr : ℝ × M → ℝ := fun q =>
      ∑ i : Fin d, ∑ j : Fin d, (G q)⁻¹ i j *
        (mvfderiv (I := I) (fun z : M => mvfderiv (I := I) (f q.1) z (V j z)) q.2 (V i q.2) -
          ∑ k : Fin d, c k q * ((1 / 2 : ℝ) * koszulScalar (I := I) (S.base.metric q.1)
            (fun y => V i y) (fun y => V j y) (fun y => V k y) q.2))
    have hexpr_smooth : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ expr (s₀, x₀) := by
      refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ?_
      refine (hGinv_smooth i j).mul ((hddf_smooth i j).sub ?_)
      exact ContMDiffAt.sum fun k _ =>
        (hc_smooth k).mul (contMDiffAt_const.mul (hkoszul_smooth i j k))
    have hgrad_exp : ∀ s ∈ D.regular, ∀ hsT : s < T, ∀ y, ∀ hyW : y ∈ W,
        gradientFun (I := I) (S.base.metric s) (f s) y = ∑ k : Fin d, c k (s, y) • V k y := by
      intro s hs hsT y hyW
      have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f s) :=
        contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
          (Filter.inter_mem (D.regular_mem_nhds hs) (isOpen_Iio.mem_nhds hsT))
      apply eq_of_inner_basis_eq (I := I) (S.base.metric s) y (B y hyW)
      intro m
      rw [hB_apply y hyW m]
      have hinv : MetricInverseInBasis (I := I) (S.base.metric s) y (B y hyW)
          (fun i j => (G (s, y))⁻¹ i j) := by
        intro i j
        have hdet := isUnit_iff_ne_zero.mpr (hGdet_ne s hs y hyW)
        have hL : (∑ k : Fin d, (G (s, y))⁻¹ i k * (S.base.metric s).inner y
            (B y hyW k) (B y hyW j)) = if i = j then 1 else 0 := by
          have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
            (Matrix.nonsing_inv_mul (G (s, y)) hdet)
          simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
          simp only [hB_apply y hyW]
          exact hmul
        have hR : (∑ k : Fin d, (S.base.metric s).inner y (B y hyW i) (B y hyW k) *
            (G (s, y))⁻¹ k j) = if i = j then 1 else 0 := by
          have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
            (Matrix.mul_nonsing_inv (G (s, y)) hdet)
          simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
          simp only [hB_apply y hyW]
          exact hmul
        exact ⟨hL, hR⟩
      have hR : (S.base.metric s).inner y (∑ k : Fin d, c k (s, y) • V k y) (V m y) =
          mvfderiv (I := I) (f s) y (V m y) := by
        have hsumL :
            (S.base.metric s).inner y (∑ k : Fin d, c k (s, y) • V k y) (V m y) =
              ∑ k : Fin d, c k (s, y) * (S.base.metric s).inner y (V k y) (V m y) := by
          rw [map_sum]
          simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
        rw [hsumL]
        simp only [c, Finset.sum_mul]
        rw [Finset.sum_comm]
        calc
          ∑ l : Fin d, ∑ k : Fin d,
              (G (s, y))⁻¹ l k * mvfderiv (I := I) (f s) y (V l y) *
                (S.base.metric s).inner y (V k y) (V m y)
            = ∑ l : Fin d, mvfderiv (I := I) (f s) y (V l y) *
                ∑ k : Fin d, (G (s, y))⁻¹ l k * G (s, y) k m := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              dsimp only [G]
              ring
          _ = ∑ l : Fin d, mvfderiv (I := I) (f s) y (V l y) *
                (if l = m then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              congr 1
              simpa only [hB_apply y hyW] using (hinv l m).1
          _ = mvfderiv (I := I) (f s) y (V m y) := by simp
      have hL : (S.base.metric s).inner y (gradientFun (I := I) (S.base.metric s) (f s) y)
          (V m y) = mvfderiv (I := I) (f s) y (V m y) := inner_gradientFun _ _ _ _
      exact hL.trans hR.symm
    have hev : (fun q : ℝ × M => laplacianAt (I := I) (flowG (I := I) S) q.1 (f q.1) q.2) =ᶠ[𝓝
        (s₀, x₀)]
        expr := by
      have hmem : ((D.regular ∩ Set.Iio T) ×ˢ W) ∈ 𝓝 (s₀, x₀) :=
        prod_mem_nhds (Filter.inter_mem (D.regular_isOpen.mem_nhds hs₀) (isOpen_Iio.mem_nhds hs₀T))
          (hWopen.mem_nhds hx₀W)
      filter_upwards [hmem] with ⟨s, y⟩ ⟨⟨hs, hsT⟩, hyW⟩
      have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f s) :=
        contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
          (Filter.inter_mem (D.regular_mem_nhds hs) (isOpen_Iio.mem_nhds hsT))
      have hinv : MetricInverseInBasis (I := I) (S.base.metric s) y (B y hyW)
          (fun i j => (G (s, y))⁻¹ i j) := by
        intro i j
        have hdet := isUnit_iff_ne_zero.mpr (hGdet_ne s hs y hyW)
        have hL : (∑ k : Fin d, (G (s, y))⁻¹ i k * (S.base.metric s).inner y
            (B y hyW k) (B y hyW j)) = if i = j then 1 else 0 := by
          have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
            (Matrix.nonsing_inv_mul (G (s, y)) hdet)
          simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
          simp only [hB_apply y hyW]
          exact hmul
        have hR : (∑ k : Fin d, (S.base.metric s).inner y (B y hyW i) (B y hyW k) *
            (G (s, y))⁻¹ k j) = if i = j then 1 else 0 := by
          have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
            (Matrix.mul_nonsing_inv (G (s, y)) hdet)
          simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
          simp only [hB_apply y hyW]
          exact hmul
        exact ⟨hL, hR⟩
      change laplacian (I := I) (metricCov (I := I) (S.base.metric s))
          (S.base.metric s) (f s) y = expr (s, y)
      rw [laplacian_eq_metricTrace_hessian (I := I)
        (metricCov (I := I) (S.base.metric s)) (metricCov_smooth (I := I) _)
        (S.base.metric s)
        (by simpa [metricCov] using leviCivitaConnection_isMetricCompatible (S.base.metric s))
        hfs y]
      rw [metricTracePair0SAt_eq_sum_basis (I := I) (S.base.metric s) (B y hyW)
        (fun i j => (G (s, y))⁻¹ i j) hinv]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [hessSec_inner_cov (I := I) (metricCov (I := I) (S.base.metric s))
        (metricCov_smooth (I := I) _) (S.base.metric s)
        (by simpa [metricCov] using leviCivitaConnection_isMetricCompatible (S.base.metric s))
        (f s) hfs y (B y hyW i) (B y hyW j),
        hB_apply y hyW i, hB_apply y hyW j]
      change (S.base.metric s).inner y
        ((leviCivitaConnection (I := I) (S.base.metric s)
          (fun z => gradientFun (I := I) (S.base.metric s) (f s) z) y) (V i y)) (V j y) = _
      have hgf_mdiff : MDiffAt (T% (fun z => gradientFun (I := I) (S.base.metric s) (f s) z)) y :=
        (DifferentialGeometry.Geometry.Operator.WithBoundary.gradFun_contMDiff_total
          (I := I) (S.base.metric s) hfs).contMDiffAt.mdifferentiableAt (by simp)
      have hVj_mdiff : MDiffAt (T% (fun z => V j z)) y :=
        (V j).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      have hVi_mdiff : MDiffAt (T% (fun z => V i z)) y :=
        (V i).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      have hmc := (leviCivitaConnection_isMetricCompatible (I := I) (S.base.metric s)).apply
        hgf_mdiff hVj_mdiff (V i y)
      have hpair_eq :
          (fun z : M => (S.base.metric s).inner z
            (gradientFun (I := I) (S.base.metric s) (f s) z) (V j z)) =
          (fun z : M => mvfderiv (I := I) (f s) z (V j z)) := by
        funext z
        exact inner_gradientFun _ _ _ _
      rw [hpair_eq] at hmc
      have hsplit :
          (S.base.metric s).inner y
              (leviCivitaConnection (I := I) (S.base.metric s)
                (fun z => gradientFun (I := I) (S.base.metric s) (f s) z) y (V i y)) (V j y) =
            mvfderiv (I := I) (fun z : M => mvfderiv (I := I) (f s) z (V j z)) y (V i y) -
              (S.base.metric s).inner y (gradientFun (I := I) (S.base.metric s) (f s) y)
                (leviCivitaConnection (I := I) (S.base.metric s) (fun z => V j z) y (V i y)) :=
        eq_sub_of_add_eq hmc.symm
      rw [hsplit, hgrad_exp s hs hsT y hyW]
      congr 1
      rw [map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hVk_mdiff : MDiffAt (T% (fun z => V k z)) y :=
        (V k).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      rw [(S.base.metric s).symm y (V k y),
        leviCivitaConnection_inner_eq_koszulScalar (I := I) (S.base.metric s)
          (fun z => V i z) (fun z => V j z) (fun z => V k z) y hVi_mdiff hVj_mdiff hVk_mdiff]
    let gnorm_expr : ℝ × M → ℝ := fun q =>
      ∑ k : Fin d, c k q * mvfderiv (I := I) (f q.1) q.2 (V k q.2)
    have hgnorm_smooth : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ gnorm_expr (s₀, x₀) :=
      ContMDiffAt.sum fun k _ => (hc_smooth k).mul (hdf_smooth k)
    have hev_gnorm :
        (fun q : ℝ × M => (S.base.metric q.1).inner q.2
          (gradientFun (I := I) (S.base.metric q.1) (f q.1) q.2)
          (gradientFun (I := I) (S.base.metric q.1) (f q.1) q.2)) =ᶠ[𝓝 (s₀, x₀)]
          gnorm_expr := by
      have hmem : ((D.regular ∩ Set.Iio T) ×ˢ W) ∈ 𝓝 (s₀, x₀) :=
        prod_mem_nhds (Filter.inter_mem (D.regular_isOpen.mem_nhds hs₀) (isOpen_Iio.mem_nhds hs₀T))
          (hWopen.mem_nhds hx₀W)
      filter_upwards [hmem] with ⟨s, y⟩ ⟨⟨hs, hsT⟩, hyW⟩
      dsimp only [gnorm_expr]
      conv_rhs =>
        arg 2; ext k
        rw [← inner_gradientFun (I := I) (S.base.metric s) (f s) y]
      have hsum :
          ∑ k : Fin d, c k (s, y) * (S.base.metric s).inner y
              (gradientFun (I := I) (S.base.metric s) (f s) y) (V k y) =
            (S.base.metric s).inner y (gradientFun (I := I) (S.base.metric s) (f s) y)
              (∑ k : Fin d, c k (s, y) • V k y) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul]
      rw [hsum, ← hgrad_exp s hs hsT y hyW]
    exact ⟨(hexpr_smooth.congr_of_eventuallyEq hev).contMDiffWithinAt,
      (hgnorm_smooth.congr_of_eventuallyEq hev_gnorm).contMDiffWithinAt⟩
  exact ⟨fun p hp => (hmain p hp).1, fun p hp => (hmain p hp).2⟩

private lemma perelmanV_jointSmooth
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) (T : ℝ) {f : ℝ → M → ℝ}
    (hfjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M =>
        perelmanV (I := I) S (Module.finrank ℝ E) T f q.1 q.2)
      ((D.regular ∩ Set.Iio T) ×ˢ Set.univ) := by
  let J : Set ℝ := D.regular ∩ Set.Iio T
  have hJ_sub : J ×ˢ (Set.univ : Set M) ⊆ (D.carrier ∩ Set.Iio T) ×ˢ Set.univ :=
    Set.prod_mono (fun s hs => ⟨D.regular_subset hs.1, hs.2⟩) Set.Subset.rfl
  have hf_reg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) (J ×ˢ Set.univ) := hfjoint.mono hJ_sub
  have hu_reg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => perelmanU (M := M) (Module.finrank ℝ E) T f q.1 q.2) (J ×ˢ Set.univ) :=
    (perelmanU_jointSmooth (Module.finrank ℝ E) T hfjoint).mono hJ_sub
  obtain ⟨hlap, hgrad_sq⟩ := laplacian_and_normGradSq_jointSmooth hS T hfjoint
  have hsc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => S.scalar q.1 q.2) (J ×ˢ Set.univ) :=
    (scalar_joint S hS).mono (Set.prod_mono (fun _ hs => hs.1) Set.Subset.rfl)
  have hT_sub : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => T - q.1) (J ×ˢ Set.univ) :=
    (contMDiff_const.sub contMDiff_fst).contMDiffOn
  have hveq : (fun q : ℝ × M => perelmanV (I := I) S (Module.finrank ℝ E) T f q.1 q.2) =
      fun q => ((T - q.1) * (2 * laplacianAt (I := I) (flowG (I := I) S) q.1 (f q.1) q.2 -
        (S.base.metric q.1).inner q.2
          (gradientFun (I := I) (S.base.metric q.1) (f q.1) q.2)
          (gradientFun (I := I) (S.base.metric q.1) (f q.1) q.2) +
        S.scalar q.1 q.2) + f q.1 q.2 - (Module.finrank ℝ E : ℝ)) *
        perelmanU (M := M) (Module.finrank ℝ E) T f q.1 q.2 := rfl
  rw [hveq]
  exact (((hT_sub.mul (((contMDiffOn_const.mul hlap).sub hgrad_sq).add hsc)).add hf_reg).sub
    contMDiffOn_const).mul hu_reg

theorem perelman_prop9_1
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [T3Space M] :
    GenericTypeI.PendingPreview.PerelmanProp9_1Statement
      (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS T hDT hD0 f hfjoint hu t ht htT y
  have hv_joint := perelmanV_jointSmooth hS T hfjoint
  have hf_slice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) :=
    contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
      (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds htT))
  have hv_slice : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t) :=
    contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hv_joint
      (Filter.inter_mem (D.regular_isOpen.mem_nhds ht) (isOpen_Iio.mem_nhds htT))
  have hu_slice : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (perelmanU (M := M) (Module.finrank ℝ E) T f t) :=
    contMDiffOn_slice_of_mem_nhds (I := I) (M := M)
      (perelmanU_jointSmooth (Module.finrank ℝ E) T hfjoint)
      (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds htT))
  have hdt_cont : Continuous (fun z : M =>
      deriv (fun s : ℝ => GenericTypeI.PendingPreview.perelmanV (I := I) S
        (Module.finrank ℝ E) T f s z) t) := by
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z : M =>
        deriv (fun s : ℝ => GenericTypeI.PendingPreview.perelmanV (I := I) S
          (Module.finrank ℝ E) T f s z) t) := by
      intro z
      have hV_at : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : M × ℝ => GenericTypeI.PendingPreview.perelmanV (I := I) S
            (Module.finrank ℝ E) T f p.2 p.1) (z, t) := by
        have hswap : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞ (Prod.swap : M × ℝ → ℝ × M) :=
          (contMDiff_snd (I := I) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ)).prodMk contMDiff_fst
        have hAt := hv_joint.contMDiffAt (x := (t, z)) (prod_mem_nhds
          (Filter.inter_mem (D.regular_isOpen.mem_nhds ht) (isOpen_Iio.mem_nhds htT))
          Filter.univ_mem)
        exact hAt.comp (z, t) hswap.contMDiffAt
      have h1 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)).tangent ∞
          (fun p : M × ℝ => (⟨p.2, (1 : TangentSpace 𝓘(ℝ, ℝ) p.2)⟩ :
            TangentBundle 𝓘(ℝ, ℝ) ℝ)) (z, t) := by
        rw [Bundle.contMDiffAt_totalSpace]
        refine ⟨contMDiffAt_snd, ?_⟩
        have hc : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun _ : M × ℝ => (1 : ℝ)) (z, t) :=
          contMDiffAt_const
        exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by
          simp [mfld_simps]; rfl)
      have hp := ContMDiffAt.partial_mfderiv_apply (P := M) (N := ℝ) (M := ℝ)
        (Φ := fun x s => GenericTypeI.PendingPreview.perelmanV (I := I) S
          (Module.finrank ℝ E) T f s x)
        (w := fun p : M × ℝ => (1 : TangentSpace 𝓘(ℝ, ℝ) p.2)) hV_at h1 (by simp)
      have hcomp := hp.comp z (contMDiffAt_id.prodMk contMDiffAt_const)
      have hmf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun w : M =>
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => GenericTypeI.PendingPreview.perelmanV (I := I) S
            (Module.finrank ℝ E) T f s w) t) (1 : ℝ)) z :=
        ((Bundle.contMDiffAt_totalSpace.mp hcomp).2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => by simp [mfld_simps]; rfl)
      refine hmf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
      change deriv (fun s => GenericTypeI.PendingPreview.perelmanV (I := I) S
          (Module.finrank ℝ E) T f s w) t =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => GenericTypeI.PendingPreview.perelmanV (I := I) S
          (Module.finrank ℝ E) T f s w) t) 1
      rw [mfderiv_eq_fderiv]; rfl
    exact hsm.continuous
  have hlap_cont : Continuous (fun z : M =>
      laplacianAt (I := I) (flowG (I := I) S) t
        (GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t) z) := by
    have hcongr : (fun z : M =>
        laplacianAt (I := I) (flowG (I := I) S) t
          (GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t) z) =
        fun z : M => metricTracePair0SAt (I := I) (S.base.metric t)
          (hessianSec (I := I) (metricCov (I := I) (S.base.metric t))
            (metricCov_smooth (I := I) _)
            (GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t)
            hv_slice z) := by
      funext z
      change laplacian (I := I) (leviCivitaConnection (S.base.metric t))
          (S.base.metric t) (GenericTypeI.PendingPreview.perelmanV (I := I) S
            (Module.finrank ℝ E) T f t) z = _
      exact laplacian_eq_metricTrace_hessian (I := I)
        (metricCov (I := I) (S.base.metric t)) (metricCov_smooth (I := I) _)
        (S.base.metric t)
        (by simpa [metricCov] using leviCivitaConnection_isMetricCompatible (S.base.metric t))
        hv_slice z
    rw [hcongr]
    exact (trace02_smooth (I := I) (S.base.metric t)
      (hessianSec (I := I) (metricCov (I := I) (S.base.metric t))
        (metricCov_smooth (I := I) _)
        (GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t)
        hv_slice)).continuous
  have hsc_cont : Continuous (fun z : M => S.scalar t z) :=
    (contMDiffOn_slice_of_mem_nhds (I := I) (M := M) (scalar_joint S hS)
      (D.regular_isOpen.mem_nhds ht)).continuous
  have hLHS_cont : Continuous (fun z : M =>
      conjHeatOp (I := I) S
        (GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f) t z) :=
    (hdt_cont.neg.sub hlap_cont).add (hsc_cont.mul hv_slice.continuous)
  have _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M; infer_instance
  let A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 2 :=
    metricRicci (I := I) (S.base.metric t) +
      hessianSec (I := I) (metricCov (I := I) (S.base.metric t))
        (metricCov_smooth (I := I) _) (f t) hf_slice -
      (1 / (2 * (T - t))) • metricTensorField (I := I) (S.base.metric t)
  have hnorm_cont : Continuous (fun z : M =>
      perelmanHarnackNormSq (I := I) S T f t hf_slice z) := by
    have hcongr : (fun z : M => perelmanHarnackNormSq (I := I) S T f t hf_slice z) =
        fun z : M => normSq0S (I := I) (S.base.metric t) z 2 (A z) := by
      funext z
      change normSq0S (I := I) (S.base.metric t) z 2
          (metricRicciAt (I := I) (S.base.metric t) z +
            hessianSec (I := I) (metricCov (I := I) (S.base.metric t))
              (metricCov_smooth (I := I) _) (f t) hf_slice z -
            (1 / (2 * (T - t))) • metricTensorField (I := I) (S.base.metric t) z) = _
      simp only [A]; rfl
    rw [hcongr]
    exact (contMDiff_normSq_twoTensor (I := I) (S.base.metric t) A).continuous
  have hRHS_cont : Continuous (fun z : M =>
      -2 * (T - t) * perelmanHarnackNormSq (I := I) S T f t hf_slice z *
        perelmanU (M := M) (Module.finrank ℝ E) T f t z) :=
    ((continuous_const.mul hnorm_cont).mul hu_slice.continuous)
  have heq_int : ∀ z ∈ I.interior M,
      conjHeatOp (I := I) S
          (GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f) t z =
        -2 * (T - t) * perelmanHarnackNormSq (I := I) S T f t hf_slice z *
          perelmanU (M := M) (Module.finrank ℝ E) T f t z :=
    fun z hz => perelman_prop9_1_of_isInteriorPoint D hD S hS T hDT hD0 f hfjoint hu ht htT hz
  have hdr : DenseRange ((↑) : I.interior M → M) := by
    rw [DenseRange, Subtype.range_coe]
    exact ModelWithCorners.dense_interior I
  exact congrFun (hdr.equalizer hLHS_cont hRHS_cont (funext fun z => heq_int z.1 z.2)) y

end Prop91General

section Cor93Reduction

open MeasureTheory Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Tensor.RSTensor

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private lemma perelmanU_pos {M : Type u} (n : ℕ) {T t : ℝ} (htT : t < T)
    (f : ℝ → M → ℝ) (y : M) :
    0 < perelmanU (M := M) n T f t y := by
  unfold perelmanU
  exact mul_pos (Real.rpow_pos_of_pos (by positivity [sub_pos.mpr htT]) _) (Real.exp_pos _)

private lemma icc_subset_regular_lt {D : RealTimeInterval} (hD : D.IsGenuine)
    {t₀ s₁ T : ℝ} (ht₀ : t₀ ∈ D.regular) (hs₁ : s₁ ∈ Set.Ioo t₀ T) (hT : T ∈ D.carrier) :
    Set.Icc t₀ s₁ ⊆ D.regular ∩ Set.Iio T := by
  intro r hr
  refine ⟨?_, lt_of_le_of_lt hr.2 hs₁.2⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hlt
  · exact ht₀
  · have hIoo : Set.Ioo t₀ T ⊆ D.regular := by
      rw [hD.regular_eq]
      exact fun q hq =>
        interior_mono (hD.ordConnected.out (D.regular_subset ht₀) hT) (by rwa [interior_Icc])
    exact hIoo ⟨hlt, lt_of_le_of_lt hr.2 hs₁.2⟩

private lemma gram_contMDiffOn_reg
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) {U : Set ℝ} (hU : U ⊆ D.regular)
    (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
          (S.family.metric p.1) x₀ p.2 i j)
      (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  let e := trivializationAt E (TangentSpace I) x₀
  let bE := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  have hframe : IsLocalFrameOn I E ∞ (e.localFrame bE) e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet I ∞ bE
  refine ((hS.smoothMetric.frameCompSmooth (e.localFrame bE) hframe i j).mono
    (Set.prod_mono hU Set.Subset.rfl)).congr fun p hp => ?_
  dsimp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
    DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber]
  have hi : e.localFrame bE i p.2 = (e.symmL ℝ p.2) (bE i) := by
    rw [e.localFrame_apply_of_mem_baseSet bE hp.2, Bundle.Trivialization.basisAt,
      Module.Basis.map_apply]
    exact (e.symmL_apply hp.2 (bE i)).symm
  have hj : e.localFrame bE j p.2 = (e.symmL ℝ p.2) (bE j) := by
    rw [e.localFrame_apply_of_mem_baseSet bE hp.2, Bundle.Trivialization.basisAt,
      Module.Basis.map_apply]
    exact (e.symmL_apply hp.2 (bE j)).symm
  rw [hi, hj]

private lemma traceTimeDerivMetric_flow_reg [I.Boundaryless]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    traceTimeDerivMetric (I := I) S.family.metric t x = -2 * S.scalar t x := by
  have hpde : ∀ (z : M) (v w : TangentSpace I z),
      HasDerivAt (fun s => (S.family.metric s).inner z v w)
        (-2 * ricciTensor (I := I) (S.family.metric t) z v w) t := by
    intro z v w
    have heq := (hS.equation ⟨t, ht⟩ z v w).hasDerivAt (D.regular_mem_nhds ht)
    refine heq.congr_deriv ?_
    simp only [RicciAtFamily.toTensorField_apply, SolutionOn.ricciAt,
      SolutionFamily.ricciAt, SolutionOn.family_metric]
    rw [metricRicciAt_apply_eq_ricciTensor]
  have h := traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow S.family.metric hpde x
  simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family_metric] using h

private lemma perelmanV_pullback_cross
    [BoundarylessManifold I M]
    {L : Type u} [TopologicalSpace L] [T2Space L] [SigmaCompactSpace L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (Φ : L ≃ₘ^∞⟮𝓘(ℝ, E), I⟯ M) (T : ℝ) (f : ℝ → M → ℝ)
    {s : ℝ} (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f s)) (z : L) :
    GenericTypeI.PendingPreview.perelmanV (I := 𝓘(ℝ, E)) (S.pullback Φ)
        (Module.finrank ℝ E) T (fun r w => f r (Φ w)) s z =
      GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f s (Φ z) := by
  have hlap :
      laplacianAt (I := 𝓘(ℝ, E)) (flowG (I := 𝓘(ℝ, E)) (S.pullback Φ)) s
          (fun w => f s (Φ w)) z =
        laplacianAt (I := I) (flowG (I := I) S) s (f s) (Φ z) := by
    unfold laplacianAt
    change laplacian (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric s) Φ))
        (Diffeomorph.pullbackMetricCross (S.base.metric s) Φ) (f s ∘ Φ) z =
      laplacian (leviCivitaConnection (S.base.metric s)) (S.base.metric s) (f s) (Φ z)
    exact laplacian_pullbackCross (S.base.metric s) Φ (hs.contMDiffAt.of_le (by decide))
  have hgrad :
      (((S.pullback Φ).base.metric s).inner z
          (gradientFun (I := 𝓘(ℝ, E)) ((S.pullback Φ).base.metric s) (fun w => f s (Φ w)) z)
          (gradientFun (I := 𝓘(ℝ, E)) ((S.pullback Φ).base.metric s) (fun w => f s (Φ w)) z)) =
        ((S.base.metric s).inner (Φ z)
          (gradientFun (I := I) (S.base.metric s) (f s) (Φ z))
          (gradientFun (I := I) (S.base.metric s) (f s) (Φ z))) := by
    have hpull := gradientFun_pullbackCross (S.base.metric s) Φ (f s) z
      ((hs.contMDiffAt (x := Φ z)).mdifferentiableAt (by simp))
    change (Diffeomorph.pullbackMetricCross (S.base.metric s) Φ).inner z
        (gradientFun (Diffeomorph.pullbackMetricCross (S.base.metric s) Φ) (f s ∘ Φ) z)
        (gradientFun (Diffeomorph.pullbackMetricCross (S.base.metric s) Φ) (f s ∘ Φ) z) = _
    rw [hpull, Diffeomorph.pullbackMetricCross_inner]
    have hcoe := Φ.mfderivToContinuousLinearEquiv_coe (by simp : (∞ : WithTop ℕ∞) ≠ 0) (x := z)
    have hmap : mfderiv 𝓘(ℝ, E) I (Φ : L → M) z
        ((Φ.mfderivToContinuousLinearEquiv (by simp) z).symm
          (gradientFun (I := I) (S.base.metric s) (f s) (Φ z))) =
        gradientFun (I := I) (S.base.metric s) (f s) (Φ z) := by
      rw [← hcoe]
      exact (Φ.mfderivToContinuousLinearEquiv (by simp) z).apply_symm_apply _
    rw [hmap]
  have hsc := SolutionOn.pullback_scalar (I := 𝓘(ℝ, E)) S Φ s z
  unfold GenericTypeI.PendingPreview.perelmanV
  dsimp only
  rw [hlap, hgrad, hsc]
  rfl

private lemma cor9_3_of_heat_pairing_regular_boundaryless
    [I.Boundaryless] [CompactSpace M]
    (D : RealTimeInterval) (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (hT : T ∈ D.carrier)
    (hDT : ∀ t ∈ D.carrier, t ≤ T) (hD0 : ∀ t ∈ D.carrier, 0 ≤ t)
    (f : ℝ → M → ℝ)
    (hfjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ))
    (hu : ∀ t ∈ D.regular, t < T → ∀ y : M,
      conjHeatOp (I := I) S (perelmanU (M := M) (Module.finrank ℝ E) T f) t y = 0)
    (hpair : ∀ (t₀ : ℝ), t₀ ∈ D.regular → ∀ (ht₀T : t₀ < T),
      ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ φ → (∀ z : M, 0 ≤ φ z) →
      ∃ h : ℝ → M → ℝ,
        IsHeatOn (RealTimeInterval.closed t₀ T ht₀T.le) (flowG (I := I) S) h ∧
        h t₀ = φ ∧
        ∀ ε : ℝ, 0 < ε → ∃ s₁ ∈ Set.Ioo t₀ T,
          ∫ z, h s₁ z *
            GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f s₁ z
              ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s₁) ≤ ε) :
    ∀ t ∈ D.regular, t < T → ∀ y : M,
      GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t y ≤ 0 := by
  classical
  have : SigmaCompactSpace M := inferInstance
  have : T3Space M := inferInstance
  have : IsManifold I 1 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  have : CompleteSpace E := inferInstance
  have hv_joint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M =>
        GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f q.1 q.2)
      ((D.regular ∩ Set.Iio T) ×ˢ Set.univ) :=
    perelmanV_jointSmooth (I := I) hS T hfjoint
  intro t₀ ht₀ ht₀T y₀
  by_contra hy₀_neg
  have hy₀_pos :
      0 < GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t₀ y₀ :=
    lt_of_not_ge hy₀_neg
  let v := GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f
  have hv_cont : Continuous (v t₀) :=
    (contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hv_joint
      (Filter.inter_mem (D.regular_isOpen.mem_nhds ht₀) (isOpen_Iio.mem_nhds ht₀T))).continuous
  have hU_open : IsOpen {z : M | 0 < v t₀ z} := isOpen_lt continuous_const hv_cont
  obtain ⟨φb, _, hφb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) y₀).mem_iff.mp (hU_open.mem_nhds hy₀_pos)
  let μ := fun s => riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)
  let _ : (μ t₀).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (S.base.metric t₀)
  have hF0_cont : Continuous (fun z : M => φb z * v t₀ z) :=
    φb.contMDiff.continuous.mul hv_cont
  have hF0_int : Integrable (fun z : M => φb z * v t₀ z) (μ t₀) :=
    hF0_cont.integrable_of_hasCompactSupport_riemannianVolumeMeasure (S.base.metric t₀)
      (HasCompactSupport.of_compactSpace _)
  have hF0_nonneg : 0 ≤ fun z : M => φb z * v t₀ z := by
    intro z
    change 0 ≤ φb z * v t₀ z
    by_cases hz : z ∈ tsupport φb
    · exact mul_nonneg φb.nonneg (hφb hz).le
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hF0_ne : φb y₀ * v t₀ y₀ ≠ 0 := by
    rw [φb.eq_one, one_mul]; exact hy₀_pos.ne'
  have hI₀_pos : 0 < ∫ z, φb z * v t₀ z ∂μ t₀ :=
    integral_pos_of_integrable_nonneg_nonzero hF0_cont hF0_int hF0_nonneg hF0_ne
  obtain ⟨h, hh_sol, hh_init, hh_term⟩ :=
    hpair t₀ ht₀ ht₀T φb φb.contMDiff (fun _ => φb.nonneg)
  have hh_nonneg : ∀ s ∈ Set.Icc t₀ T, ∀ z : M, 0 ≤ h s z := by
    let ΔT := T - t₀
    have hΔT : 0 ≤ ΔT := sub_nonneg.mpr ht₀T.le
    let G_sh : MetricConnectionFamily (I := I) (M := M) ℝ :=
      { metric := fun r => (flowG (I := I) S).metric (r + t₀)
        connection := fun r => (flowG (I := I) S).connection (r + t₀)
        metricCompatible := fun r => (flowG (I := I) S).metricCompatible (r + t₀) }
    let h_sh : ℝ → M → ℝ := fun r z => h (r + t₀) z
    have hh_sh : IsHeatOn (RealTimeInterval.closed 0 ΔT hΔT) G_sh h_sh :=
      { jointSmooth := by
          have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
              (fun p : ℝ × M => (p.1 + t₀, p.2)) :=
            (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
          have hmaps : Set.MapsTo (fun p : ℝ × M => (p.1 + t₀, p.2))
              ((RealTimeInterval.closed 0 ΔT hΔT).regular ×ˢ Set.univ)
              ((RealTimeInterval.closed t₀ T ht₀T.le).regular ×ˢ Set.univ) := by
            rintro ⟨r, z⟩ ⟨⟨hr0, hrΔ⟩, _⟩
            exact ⟨⟨by linarith, by dsimp [ΔT] at hrΔ; linarith⟩, Set.mem_univ z⟩
          exact hh_sol.jointSmooth.comp hmap.contMDiffOn hmaps
        jointCont := by
          have hmap : Continuous (fun p : ℝ × M => (p.1 + t₀, p.2)) :=
            (continuous_fst.add continuous_const).prodMk continuous_snd
          have hmaps : Set.MapsTo (fun p : ℝ × M => (p.1 + t₀, p.2))
              ((RealTimeInterval.closed 0 ΔT hΔT).carrier ×ˢ Set.univ)
              ((RealTimeInterval.closed t₀ T ht₀T.le).carrier ×ˢ Set.univ) := by
            rintro ⟨r, z⟩ ⟨⟨hr0, hrΔ⟩, _⟩
            exact ⟨⟨by linarith, by dsimp [ΔT] at hrΔ; linarith⟩, Set.mem_univ z⟩
          exact hh_sol.jointCont.comp hmap.continuousOn hmaps
        sliceSmooth := fun r hr => hh_sol.sliceSmooth (r + t₀)
          ⟨by linarith [hr.1], by dsimp [ΔT] at hr; linarith [hr.2]⟩
        equation := fun r hr z => by
          have hr' : r + t₀ ∈ (RealTimeInterval.closed t₀ T ht₀T.le).regular :=
            ⟨by linarith [hr.1], by dsimp [ΔT] at hr; linarith [hr.2]⟩
          have heq := hh_sol.equation (r + t₀) hr' z
          have hadd : HasDerivAt (fun q : ℝ => q + t₀) 1 r := (hasDerivAt_id r).add_const t₀
          simpa [h_sh, G_sh, laplacianAt, Function.comp_def] using heq.comp r hadd }
    have hnonneg := heat_nonneg (I := I) G_sh hΔT h_sh hh_sh (fun z => by
      simpa [h_sh, hh_init] using φb.nonneg)
    intro s hs z
    have hs' : s - t₀ ∈ Set.Icc 0 ΔT := ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 t₀⟩
    simpa [h_sh, sub_add_cancel] using hnonneg (s - t₀) hs' z
  let I₀ := ∫ z, φb z * v t₀ z ∂μ t₀
  obtain ⟨s₁, hs₁, hs₁_le⟩ := hh_term (I₀ / 2) (half_pos hI₀_pos)
  let F : ℝ → ℝ := fun s => ∫ z, h s z * v s z ∂μ s
  have hIcc_reg : Set.Icc t₀ s₁ ⊆ D.regular :=
    fun r hr => (icc_subset_regular_lt hD ht₀ hs₁ hT hr).1
  have hIcc_reg_lt : Set.Icc t₀ s₁ ⊆ D.regular ∩ Set.Iio T :=
    icc_subset_regular_lt hD ht₀ hs₁ hT
  have hF_cont : ContinuousOn F (Set.Icc t₀ s₁) := by
    have hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
            (I := I) (S.family.metric p.1) x₀ p.2 i j)
          (Set.Icc t₀ s₁ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
      fun x₀ i j => (gram_contMDiffOn_reg hS hIcc_reg x₀ i j).continuousOn
    have hcont_prod : ContinuousOn (fun p : ℝ × M => h p.1 p.2 * v p.1 p.2)
        (Set.Icc t₀ s₁ ×ˢ Set.univ) := by
      have hh_c := hh_sol.jointCont.mono
        (Set.prod_mono (Set.Icc_subset_Icc_right hs₁.2.le) Set.Subset.rfl)
      have hv_c := hv_joint.continuousOn.mono (Set.prod_mono hIcc_reg_lt Set.Subset.rfl)
      exact hh_c.mul hv_c
    have hc := integral_family_cont (I := I) (M := M) (g := S.family.metric)
      (f := fun s z => h s z * v s z) isCompact_Icc hg hcont_prod
    refine hc.congr fun s _ => ?_
    simp [F, μ, riemannianMeasureFamily_def, SolutionOn.family_metric]
  have hF_deriv : ∀ s ∈ Set.Ioo t₀ s₁,
      ∃ hf_s : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f s),
      HasDerivAt F
        (∫ z, 2 * (T - s) * h s z *
          perelmanHarnackNormSq (I := I) S T f s hf_s z *
          perelmanU (M := M) (Module.finrank ℝ E) T f s z ∂μ s) s := by
    intro s hs
    have hs_reg : s ∈ D.regular := hIcc_reg ⟨hs.1.le, hs.2.le⟩
    have hs_lt : s < T := lt_trans hs.2 hs₁.2
    have hf_s : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f s) :=
      contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
        (Filter.inter_mem (D.regular_mem_nhds hs_reg) (isOpen_Iio.mem_nhds hs_lt))
    refine ⟨hf_s, ?_⟩
    have hIoo_sub : Set.Ioo t₀ s₁ ⊆ D.regular :=
      fun r hr => hIcc_reg ⟨hr.1.le, hr.2.le⟩
    have hIoo_sub_lt : Set.Ioo t₀ s₁ ⊆ D.regular ∩ Set.Iio T :=
      fun r hr => hIcc_reg_lt ⟨hr.1.le, hr.2.le⟩
    have hIoo_heat : Set.Ioo t₀ s₁ ⊆ (RealTimeInterval.closed t₀ T ht₀T.le).regular :=
      fun r hr => ⟨hr.1, lt_trans hr.2 hs₁.2⟩
    have hh_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => h q.1 q.2) (Set.Ioo t₀ s₁ ×ˢ Set.univ) :=
      hh_sol.jointSmooth.mono (Set.prod_mono hIoo_heat Set.Subset.rfl)
    have hv_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => v q.1 q.2) (Set.Ioo t₀ s₁ ×ˢ Set.univ) :=
      hv_joint.mono (Set.prod_mono hIoo_sub_lt Set.Subset.rfl)
    have hvar := first_var_joint (I := I) (M := M) (g_fam := S.family.metric)
      (f := fun r z => h r z * v r z) (U := Set.Ioo t₀ s₁) (t := s)
      isOpen_Ioo hs (gram_contMDiffOn_reg hS hIoo_sub) (hh_sm.mul hv_sm)
    have hh_slice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h s) :=
      hh_sol.sliceSmooth s ⟨hs.1.le, hs_lt.le⟩
    have hv_slice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v s) :=
      contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hv_joint
        (Filter.inter_mem (D.regular_isOpen.mem_nhds hs_reg) (isOpen_Iio.mem_nhds hs_lt))
    have hgreen := integral_smul_laplacian_sub_eq_zero_family (I := I) (M := M)
      S.family.metric hv_slice hh_slice s
    let hM : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨h s, hh_slice⟩
    let vM : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨v s, hv_slice⟩
    have hlap_h (z : M) :
        laplacianAt (I := I) (flowG (I := I) S) s (h s) z = ΔG (I := I) (S.family.metric s) hM z :=
      laplacianAt_eq_delta (flowG (I := I) S) s hh_slice rfl z
    have hlap_v (z : M) :
        laplacianAt (I := I) (flowG (I := I) S) s (v s) z = ΔG (I := I) (S.family.metric s) vM z :=
      laplacianAt_eq_delta (flowG (I := I) S) s hv_slice rfl z
    have hderiv_v (z : M) : DifferentiableAt ℝ (fun r : ℝ => v r z) s := by
      have hv_time : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => v r z) s := by
        have hcomp := hv_joint.comp (contMDiffOn_id.prodMk contMDiffOn_const)
          (s := D.regular ∩ Set.Iio T) (fun r hr => ⟨hr, Set.mem_univ z⟩)
        exact hcomp.contMDiffAt (Filter.inter_mem (D.regular_isOpen.mem_nhds hs_reg)
          (isOpen_Iio.mem_nhds hs_lt))
      exact (hv_time.mdifferentiableAt (by simp)).differentiableAt
    have hderiv_eq :
        (∫ z, (deriv (fun r : ℝ => h r z * v r z) s +
            (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) S.family.metric s z * (h s z * v s z))
          ∂riemannianMeasureFamily (I := I) (M := M) S.family.metric s) =
        ∫ z, 2 * (T - s) * h s z *
          perelmanHarnackNormSq (I := I) S T f s hf_s z *
          perelmanU (M := M) (Module.finrank ℝ E) T f s z ∂μ s := by
      have hsub :
          (∫ z, (deriv (fun r : ℝ => h r z * v r z) s +
              (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) S.family.metric s z * (h s z * v s z))
            ∂riemannianMeasureFamily (I := I) (M := M) S.family.metric s) =
          ∫ z, ((v s z * ΔG (I := I) (S.family.metric s) hM z -
              h s z * ΔG (I := I) (S.family.metric s) vM z) +
            (-h s z * conjHeatOp (I := I) S v s z))
            ∂riemannianMeasureFamily (I := I) (M := M) S.family.metric s := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        have hh_eq := hh_sol.equation s ⟨hs.1, hs_lt⟩ z
        simp only [zero_mul, add_zero] at hh_eq
        have hv_eq : HasDerivAt (fun r : ℝ => v r z) (deriv (fun r : ℝ => v r z) s) s :=
          (hderiv_v z).hasDerivAt
        have hmul_d : deriv (fun r : ℝ => h r z * v r z) s =
            laplacianAt (I := I) (flowG (I := I) S) s (h s) z * v s z +
              h s z * deriv (fun r : ℝ => v r z) s :=
          (hh_eq.mul hv_eq).deriv
        rw [hmul_d, traceTimeDerivMetric_flow_reg hS hs_reg z, hlap_h z]
        have hconj_eq : conjHeatOp (I := I) S v s z =
            -deriv (fun r : ℝ => v r z) s -
              ΔG (I := I) (S.family.metric s) vM z + S.scalar s z * v s z := by
          unfold conjHeatOp; rw [hlap_v z]
        rw [hconj_eq]
        ring
      rw [hsub]
      have hcont1 : Continuous (fun z : M =>
          v s z * ΔG (I := I) (S.family.metric s) hM z -
            h s z * ΔG (I := I) (S.family.metric s) vM z) := by
        have hc1 : Continuous (fun z : M => ΔG (I := I) (S.family.metric s) hM z) := by
          simp_rw [← hlap_h]
          have hcongr : (fun z : M => laplacianAt (I := I) (flowG (I := I) S) s (h s) z) =
              fun z => metricTracePair0SAt (I := I) (S.base.metric s)
                (hessianSec (I := I) (metricCov (I := I) (S.base.metric s))
                  (metricCov_smooth (I := I) _) (h s) hh_slice z) := by
            funext z
            exact laplacian_eq_metricTrace_hessian (I := I) _ (metricCov_smooth (I := I) _)
              (S.base.metric s)
              (by simpa [metricCov] using leviCivitaConnection_isMetricCompatible (S.base.metric s))
              hh_slice z
          rw [hcongr]
          exact (trace02_smooth (I := I) (S.base.metric s) _).continuous
        have hc2 : Continuous (fun z : M => ΔG (I := I) (S.family.metric s) vM z) := by
          simp_rw [← hlap_v]
          have hcongr : (fun z : M => laplacianAt (I := I) (flowG (I := I) S) s (v s) z) =
              fun z => metricTracePair0SAt (I := I) (S.base.metric s)
                (hessianSec (I := I) (metricCov (I := I) (S.base.metric s))
                  (metricCov_smooth (I := I) _) (v s) hv_slice z) := by
            funext z
            exact laplacian_eq_metricTrace_hessian (I := I) _ (metricCov_smooth (I := I) _)
              (S.base.metric s)
              (by simpa [metricCov] using leviCivitaConnection_isMetricCompatible (S.base.metric s))
              hv_slice z
          rw [hcongr]
          exact (trace02_smooth (I := I) (S.base.metric s) _).continuous
        exact (hv_slice.continuous.mul hc1).sub (hh_slice.continuous.mul hc2)
      have hcont2 : Continuous (fun z : M => -h s z * conjHeatOp (I := I) S v s z) := by
        have hprop : (fun z : M => -h s z * conjHeatOp (I := I) S v s z) = fun z : M =>
            2 * (T - s) * h s z *
              perelmanHarnackNormSq (I := I) S T f s
                (contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
                  (Filter.inter_mem (D.regular_mem_nhds hs_reg) (isOpen_Iio.mem_nhds hs_lt))) z *
              perelmanU (M := M) (Module.finrank ℝ E) T f s z := by
          funext z
          rw [perelman_prop9_1 D hD S hS T hDT hD0 f hfjoint hu s hs_reg hs_lt z]
          ring
        rw [hprop]
        have hf_s : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f s) := contMDiffOn_slice_of_mem_nhds (I := I) (M := M)
          hfjoint (Filter.inter_mem (D.regular_mem_nhds hs_reg) (isOpen_Iio.mem_nhds hs_lt))
        have _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
          change IsManifold I ∞ M; infer_instance
        let A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 2 :=
          metricRicci (I := I) (S.base.metric s) +
            hessianSec (I := I) (metricCov (I := I) (S.base.metric s))
              (metricCov_smooth (I := I) _) (f s) hf_s -
            (1 / (2 * (T - s))) • metricTensorField (I := I) (S.base.metric s)
        have hnorm_c : Continuous (fun z : M =>
            perelmanHarnackNormSq (I := I) S T f s hf_s z) := by
          have hc : (fun z : M => perelmanHarnackNormSq (I := I) S T f s hf_s z) =
              fun z => normSq0S (I := I) (S.base.metric s) z 2 (A z) := by
            funext z; simp only [A]; rfl
          rw [hc]
          exact (contMDiff_normSq_twoTensor (I := I) (S.base.metric s) A).continuous
        have hu_c : Continuous (fun z : M => perelmanU (M := M) (Module.finrank ℝ E) T f s z) :=
          ((continuous_const.mul (Real.continuous_exp.comp hf_s.continuous.neg)))
        exact (((continuous_const.mul hh_slice.continuous).mul hnorm_c).mul hu_c)
      have hint1 : Integrable (fun z : M =>
          v s z * ΔG (I := I) (S.family.metric s) hM z -
            h s z * ΔG (I := I) (S.family.metric s) vM z)
          (riemannianMeasureFamily (I := I) (M := M) S.family.metric s) := by
        simpa [riemannianMeasureFamily_def, SolutionOn.family_metric] using
          hcont1.integrable_of_hasCompactSupport_riemannianVolumeMeasure (S.base.metric s)
            (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun z : M => -h s z * conjHeatOp (I := I) S v s z)
          (riemannianMeasureFamily (I := I) (M := M) S.family.metric s) := by
        simpa [riemannianMeasureFamily_def, SolutionOn.family_metric] using
          hcont2.integrable_of_hasCompactSupport_riemannianVolumeMeasure (S.base.metric s)
            (HasCompactSupport.of_compactSpace _)
      rw [integral_add hint1 hint2, hgreen, zero_add]
      have hprop_int : (fun z : M => -h s z * conjHeatOp (I := I) S v s z) = fun z : M =>
          2 * (T - s) * h s z *
            perelmanHarnackNormSq (I := I) S T f s hf_s z *
            perelmanU (M := M) (Module.finrank ℝ E) T f s z := by
        funext z
        rw [perelman_prop9_1 D hD S hS T hDT hD0 f hfjoint hu s hs_reg hs_lt z]
        ring
      simp only [riemannianMeasureFamily_def, SolutionOn.family_metric, μ, hprop_int]
    exact hvar.congr_deriv hderiv_eq
  have hF_mono : MonotoneOn F (Set.Icc t₀ s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ s₁) hF_cont ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hF_deriv s hs).choose_spec.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hF_deriv s hs).choose_spec.deriv]
      refine integral_nonneg fun z => ?_
      have hs_lt : s < T := lt_trans hs.2 hs₁.2
      have hh_z := hh_nonneg s ⟨hs.1.le, hs_lt.le⟩ z
      have hnsq_z : 0 ≤ perelmanHarnackNormSq (I := I) S T f s
          (hF_deriv s hs).choose z := normSq0S_nonneg _ _ _ _
      have hu_z := (perelmanU_pos (Module.finrank ℝ E) hs_lt f z).le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hh_z) hnsq_z) hu_z
  have hle := hF_mono ⟨le_rfl, hs₁.1.le⟩ ⟨hs₁.1.le, le_rfl⟩ hs₁.1.le
  have hFt₀ : F t₀ = I₀ := by simp [F, I₀, hh_init]
  have hFs₁ : F s₁ ≤ I₀ / 2 := hs₁_le
  linarith

/-- Conditional reduction of `PerelmanCor9_3Statement` at regular preterminal times to the
existence of forward heat test functions `□ h = 0` whose pairing with `v` is arbitrarily small at
some time prior to `T`.  All other ingredients—the differential Harnack identity
(`perelman_prop9_1`), parabolic nonnegativity of `h`, differentiation of `∫ h v dg_t`, and
bump-function localization—are proved unconditionally with zero axioms. -/
theorem perelman_cor9_3_of_heat_pairing_regular
    [CompactSpace M] [BoundarylessManifold I M]
    (D : RealTimeInterval) (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (hT : T ∈ D.carrier)
    (hDT : ∀ t ∈ D.carrier, t ≤ T) (hD0 : ∀ t ∈ D.carrier, 0 ≤ t)
    (f : ℝ → M → ℝ)
    (hfjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ))
    (hu : ∀ t ∈ D.regular, t < T → ∀ y : M,
      conjHeatOp (I := I) S (perelmanU (M := M) (Module.finrank ℝ E) T f) t y = 0)
    (hpair : ∀ (t₀ : ℝ), t₀ ∈ D.regular → ∀ (ht₀T : t₀ < T),
      ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ φ → (∀ z : M, 0 ≤ φ z) →
      ∃ h : ℝ → M → ℝ,
        IsHeatOn (RealTimeInterval.closed t₀ T ht₀T.le) (flowG (I := I) S) h ∧
        h t₀ = φ ∧
        ∀ ε : ℝ, 0 < ε → ∃ s₁ ∈ Set.Ioo t₀ T,
          ∫ z, h s₁ z *
            GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f s₁ z
              ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s₁) ≤ ε) :
    ∀ t ∈ D.regular, t < T → ∀ y : M,
      GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t y ≤ 0 := by
  have : SigmaCompactSpace M := inferInstance
  have : T3Space M := inferInstance
  have : IsManifold I 1 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  have : CompleteSpace E := inferInstance
  let L := BoundarylessLift I M
  have : T3Space L := (BoundarylessLift.homeomorph (I := I) (M := M)).symm.t3Space
  have : IsManifold 𝓘(ℝ, E) 1 L := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace L := borel L
  let _ : BorelSpace L := ⟨rfl⟩
  let Φ : L ≃ₘ^∞⟮𝓘(ℝ, E), I⟯ M := BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let SL : SolutionOn (I := 𝓘(ℝ, E)) (M := L) D := S.pullback Φ
  have hSL : IsSolutionOn (I := 𝓘(ℝ, E)) SL := IsSolutionOn.pullback S hS Φ
  let fL : ℝ → L → ℝ := fun s z => f s (Φ z)
  have hfjointL : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × L => fL q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ) :=
    hfjoint.comp (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)).contMDiffOn
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have huL : ∀ t ∈ D.regular, t < T → ∀ z : L,
      conjHeatOp (I := 𝓘(ℝ, E)) SL (perelmanU (M := L) (Module.finrank ℝ E) T fL) t z = 0 := by
    intro t ht htT z
    have hsm := contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
      (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds htT))
    have husm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (perelmanU (M := M) (Module.finrank ℝ E) T f t) :=
      contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp hsm.neg)
    have hlap : laplacianAt (I := 𝓘(ℝ, E)) (flowG (I := 𝓘(ℝ, E)) SL) t
          (perelmanU (M := L) (Module.finrank ℝ E) T fL t) z =
        laplacianAt (I := I) (flowG (I := I) S) t
          (perelmanU (M := M) (Module.finrank ℝ E) T f t) (Φ z) := by
      unfold laplacianAt
      change laplacian (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ))
          (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ)
          (perelmanU (M := M) (Module.finrank ℝ E) T f t ∘ Φ) z =
        laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t)
          (perelmanU (M := M) (Module.finrank ℝ E) T f t) (Φ z)
      exact laplacian_pullbackCross (S.base.metric t) Φ (husm.contMDiffAt.of_le (by decide))
    have hsc := SolutionOn.pullback_scalar (I := 𝓘(ℝ, E)) S Φ t z
    have h0 := hu t ht htT (Φ z)
    unfold conjHeatOp at h0 ⊢
    rw [hlap, hsc]
    simpa [perelmanU, fL, SL] using h0
  have hpairL : ∀ (t₀ : ℝ), t₀ ∈ D.regular → ∀ (ht₀T : t₀ < T),
      ∀ φL : L → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φL → (∀ z : L, 0 ≤ φL z) →
      ∃ hL : ℝ → L → ℝ,
        IsHeatOn (RealTimeInterval.closed t₀ T ht₀T.le) (flowG (I := 𝓘(ℝ, E)) SL) hL ∧
        hL t₀ = φL ∧
        ∀ ε : ℝ, 0 < ε → ∃ s₁ ∈ Set.Ioo t₀ T,
          ∫ z, hL s₁ z *
            GenericTypeI.PendingPreview.perelmanV (I := 𝓘(ℝ, E)) SL (Module.finrank ℝ E) T fL s₁ z
              ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := L) (SL.base.metric s₁) ≤ ε := by
    intro t₀ ht₀ ht₀T φL hφL hφL_nonneg
    let φ : M → ℝ := fun w => φL (Φ.symm w)
    obtain ⟨h, hh_sol, hh_init, hh_term⟩ := hpair t₀ ht₀ ht₀T φ (hφL.comp Φ.symm.contMDiff)
      (fun w => hφL_nonneg _)
    refine ⟨fun s z => h s (Φ z), ?_, ?_, ?_⟩
    · refine
        { jointSmooth := hh_sol.jointSmooth.comp
            (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)).contMDiffOn
            (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
          jointCont := hh_sol.jointCont.comp
            (continuous_fst.prodMk (Φ.continuous.comp continuous_snd)).continuousOn
            (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
          sliceSmooth := fun r hr => (hh_sol.sliceSmooth r hr).comp Φ.contMDiff
          equation := fun r hr z => by
            have heq := hh_sol.equation r hr (Φ z)
            have hsm := hh_sol.sliceSmooth r ⟨hr.1.le, hr.2.le⟩
            have hlap : laplacianAt (I := 𝓘(ℝ, E)) (flowG (I := 𝓘(ℝ, E)) SL) r
                  (fun w => h r (Φ w)) z =
                laplacianAt (I := I) (flowG (I := I) S) r (h r) (Φ z) := by
              unfold laplacianAt
              change laplacian
                  (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric r) Φ))
                  (Diffeomorph.pullbackMetricCross (S.base.metric r) Φ) (h r ∘ Φ) z =
                laplacian (leviCivitaConnection (S.base.metric r)) (S.base.metric r) (h r) (Φ z)
              exact laplacian_pullbackCross (S.base.metric r) Φ (hsm.contMDiffAt.of_le (by decide))
            exact heq.congr_deriv (by rw [hlap]) }
    · funext z
      simp [hh_init, φ]
    · intro ε hε
      obtain ⟨s₁, hs₁, hs₁_le⟩ := hh_term ε hε
      refine ⟨s₁, hs₁, ?_⟩
      have hs₁_reg : s₁ ∈ D.regular := by
        rw [hD.regular_eq]
        exact interior_mono (hD.ordConnected.out (D.regular_subset ht₀) hT)
          (by rw [interior_Icc]; exact hs₁)
      have hfs₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f s₁) :=
        contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
          (Filter.inter_mem (D.regular_mem_nhds hs₁_reg) (isOpen_Iio.mem_nhds hs₁.2))
      have hmeas : riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := L) (SL.base.metric s₁) =
          Measure.map (Φ.symm : M → L)
            (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s₁)) :=
        riemannianVolumeMeasure_pullback_cross (S.base.metric s₁) Φ
      have hv_joint := perelmanV_jointSmooth (I := I) hS T hfjoint
      have hv_cont : Continuous (GenericTypeI.PendingPreview.perelmanV (I := I) S
          (Module.finrank ℝ E) T f s₁) :=
        (contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hv_joint
          (Filter.inter_mem (D.regular_isOpen.mem_nhds hs₁_reg)
            (isOpen_Iio.mem_nhds hs₁.2))).continuous
      have hcontL : Continuous (fun z : L => h s₁ (Φ z) *
          GenericTypeI.PendingPreview.perelmanV (I := 𝓘(ℝ, E)) SL
            (Module.finrank ℝ E) T fL s₁ z) := by
        have heq : (fun z : L => h s₁ (Φ z) *
              GenericTypeI.PendingPreview.perelmanV (I := 𝓘(ℝ, E)) SL
                (Module.finrank ℝ E) T fL s₁ z) =
            fun z : L => h s₁ (Φ z) *
              GenericTypeI.PendingPreview.perelmanV (I := I) S
                (Module.finrank ℝ E) T f s₁ (Φ z) := by
          funext z; rw [perelmanV_pullback_cross S Φ T f hfs₁ z]
        rw [heq]
        exact ((hh_sol.sliceSmooth s₁ ⟨hs₁.1.le, hs₁.2.le⟩).continuous.comp Φ.continuous).mul
          (hv_cont.comp Φ.continuous)
      rw [hmeas, integral_map Φ.symm.continuous.aemeasurable hcontL.aestronglyMeasurable]
      have hcongr : (fun w : M => h s₁ (Φ (Φ.symm w)) *
            GenericTypeI.PendingPreview.perelmanV (I := 𝓘(ℝ, E)) SL
              (Module.finrank ℝ E) T fL s₁ (Φ.symm w)) =
          fun w : M => h s₁ w *
            GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f s₁ w := by
        funext w
        rw [perelmanV_pullback_cross S Φ T f hfs₁ (Φ.symm w), Φ.apply_symm_apply]
      simpa only [hcongr] using hs₁_le
  have hres := cor9_3_of_heat_pairing_regular_boundaryless D hD SL hSL T hT hDT hD0
    fL hfjointL huL hpairL
  intro t ht htT y
  have hft : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) :=
    contMDiffOn_slice_of_mem_nhds (I := I) (M := M) hfjoint
      (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds htT))
  have heq := perelmanV_pullback_cross S Φ T f hft (Φ.symm y)
  rw [Φ.apply_symm_apply] at heq
  rw [← heq]
  exact hres t ht htT (Φ.symm y)

/-- Full conditional reduction of `PerelmanCor9_3Statement` including non-regular boundary
times `t ∈ D.carrier \ D.regular` (`t < T`) under right-continuity of `v` at those boundary
times. -/
theorem perelman_cor9_3_of_heat_pairing
    [CompactSpace M] [BoundarylessManifold I M]
    (D : RealTimeInterval) (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (hT : T ∈ D.carrier)
    (hDT : ∀ t ∈ D.carrier, t ≤ T) (hD0 : ∀ t ∈ D.carrier, 0 ≤ t)
    (f : ℝ → M → ℝ)
    (hfjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ))
    (hu : ∀ t ∈ D.regular, t < T → ∀ y : M,
      conjHeatOp (I := I) S (perelmanU (M := M) (Module.finrank ℝ E) T f) t y = 0)
    (hpair : ∀ (t₀ : ℝ), t₀ ∈ D.regular → ∀ (ht₀T : t₀ < T),
      ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ φ → (∀ z : M, 0 ≤ φ z) →
      ∃ h : ℝ → M → ℝ,
        IsHeatOn (RealTimeInterval.closed t₀ T ht₀T.le) (flowG (I := I) S) h ∧
        h t₀ = φ ∧
        ∀ ε : ℝ, 0 < ε → ∃ s₁ ∈ Set.Ioo t₀ T,
          ∫ z, h s₁ z *
            GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f s₁ z
              ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s₁) ≤ ε)
    (hv_bdry : ∀ t ∈ D.carrier \ D.regular, t < T → ∀ y : M,
      ContinuousWithinAt
        (fun s => GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f s y)
        (D.regular ∩ Set.Iio T) t) :
    ∀ t ∈ D.carrier, t < T → ∀ y : M,
      GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f t y ≤ 0 := by
  have hreg := perelman_cor9_3_of_heat_pairing_regular D hD S hS T hT hDT hD0 f hfjoint hu hpair
  intro t ht htT y
  by_cases htr : t ∈ D.regular
  · exact hreg t htr htT y
  · have hlim := hv_bdry t ⟨ht, htr⟩ htT y
    have hIoo_sub : Set.Ioo t T ⊆ D.regular ∩ Set.Iio T := by
      intro s hs
      refine ⟨?_, hs.2⟩
      rw [hD.regular_eq]
      exact interior_mono (hD.ordConnected.out ht hT) (by rwa [interior_Icc])
    have hmem_cl : t ∈ closure (Set.Ioo t T) := by
      rw [closure_Ioo htT.ne]; exact ⟨le_rfl, htT.le⟩
    have : (𝓝[Set.Ioo t T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    refine le_of_tendsto (hlim.mono_left (nhdsWithin_mono t hIoo_sub)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hreg s (hIoo_sub hs).1 hs.2 y

end Cor93Reduction

section Cor94OfCor93

open _root_.Bundle MeasureTheory Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Entropy

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private lemma carrier_inter_Iio_eq_Ico_of_notMem_regular
    {D : RealTimeInterval} (hD : D.IsGenuine) {t T : ℝ}
    (ht : t ∈ D.carrier) (ht_nreg : t ∉ D.regular) (htT : t < T)
    (hT : T ∈ D.carrier) :
    D.carrier ∩ Set.Iio T = Set.Ico t T := by
  ext r
  constructor
  · rintro ⟨hr, hrT⟩
    refine ⟨?_, hrT⟩
    by_contra hlt
    have hrt : r < t := lt_of_not_ge hlt
    have hreg : t ∈ D.regular := by
      rw [hD.regular_eq]
      exact interior_mono (hD.ordConnected.out hr hT)
        (by rw [interior_Icc]; exact ⟨hrt, htT⟩)
    exact ht_nreg hreg
  · rintro ⟨htr, hrT⟩
    exact ⟨hD.ordConnected.out ht hT ⟨htr, hrT.le⟩, hrT⟩

private lemma f_eq_perelmanPotential
    {D : RealTimeInterval} {M : Type u} {x : M}
    (n : ℕ) (T : ℝ) (K : M → ℝ → M → ℝ → ℝ) (f : ℝ → M → ℝ)
    (hu : ∀ s ∈ D.carrier, s < T → ∀ y : M, perelmanU (M := M) n T f s y = K x T y s)
    {s : ℝ} (hs : s ∈ D.carrier) (hsT : s < T) (y : M) :
    f s y = perelmanPotential n (T - s) (fun z => K x T z s) y := by
  have hueq := (hu s hs hsT y).symm
  simp only [perelmanU] at hueq
  have hpref : 0 < perelmanDensityPrefactor n (T - s) := prefactor_pos n (sub_pos.mpr hsT)
  have hueq' : K x T y s = perelmanDensityPrefactor n (T - s) * Real.exp (-f s y) := by
    simpa only [perelmanDensityPrefactor, Real.rpow_eq_pow] using hueq
  simp only [perelmanPotential]
  rw [hueq', mul_div_cancel_left₀ _ hpref.ne', Real.log_exp, neg_neg]

private lemma deriv_time_from_kernel
    [CompactSpace M]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {K : M → ℝ → M → ℝ → ℝ}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (x : M) {T : ℝ} (hT : T ∈ D.carrier)
    (f : ℝ → M → ℝ)
    (hu : ∀ s ∈ D.carrier, s < T → ∀ y : M,
      perelmanU (M := M) (Module.finrank ℝ E) T f s y = K x T y s)
    {s : ℝ} (hs : s ∈ D.regular) (hsT : s < T) (y : M) :
    HasDerivAt (fun r : ℝ => f r y)
      (-laplacianAt (I := I) (flowG (I := I) S) s (f s) y +
        (S.base.metric s).inner y
          (gradientFun (I := I) (S.base.metric s) (f s) y)
          (gradientFun (I := I) (S.base.metric s) (f s) y) -
        S.scalar s y + (Module.finrank ℝ E : ℝ) / (2 * (T - s))) s := by
  obtain ⟨δ, hδ, hδsub⟩ :=
    Metric.isOpen_iff.mp (D.regular_isOpen.inter isOpen_Iio) s ⟨hs, hsT⟩
  let D_rev := RealTimeInterval.openInterval (T - (s + δ)) (T - (s - δ)) (T - s)
    ⟨by linarith, by linarith⟩
  have hcar : ∀ τ ∈ D_rev.carrier, T - τ ∈ D.carrier ∧ 0 < τ := by
    intro τ hτ
    have hr : T - τ ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [D_rev, RealTimeInterval.openInterval] at hτ
      constructor <;> linarith [hτ.1, hτ.2]
    have hlt : T - τ < T := (hδsub hr).2
    change T - τ < T at hlt
    exact ⟨D.regular_subset (hδsub hr).1, by linarith⟩
  have hreg : ∀ τ ∈ D_rev.regular, T - τ ∈ D.regular ∧ 0 < τ := by
    intro τ hτ
    have hr : T - τ ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [D_rev, RealTimeInterval.openInterval] at hτ
      constructor <;> linarith [hτ.1, hτ.2]
    have hlt : T - τ < T := (hδsub hr).2
    change T - τ < T at hlt
    exact ⟨(hδsub hr).1, by linarith⟩
  have hconj := hK.isConjHeatOn hsm x hT hcar hreg
  have hpde := potential_pde D_rev (reverseFamily (I := I) (M := M) (flowG (I := I) S) T)
    (fun τ z => -S.scalar (T - τ) z) (reverseHeat T (fun r z => K x T z r))
    (Module.finrank ℝ E) hconj (s := T - s) ⟨by linarith, by linarith⟩ (sub_pos.mpr hsT)
    (fun z => by simpa [reverseHeat] using hpos x T hT z s (D.regular_subset hs) hsT) y
  have hsub : HasDerivAt (fun r : ℝ => T - r) (-1) s := (hasDerivAt_id s).const_sub T
  have hcomp : HasDerivAt ((fun τ : ℝ => perelmanPotential (Module.finrank ℝ E) τ
      (reverseHeat T (fun r z => K x T z r) τ) y) ∘ fun r : ℝ => T - r)
      ((laplacianAt (I := I) (reverseFamily (I := I) (M := M) (flowG (I := I) S) T)
          (T - s) (perelmanPotential (Module.finrank ℝ E) (T - s)
            (reverseHeat T (fun r z => K x T z r) (T - s))) y -
        ((reverseFamily (I := I) (M := M) (flowG (I := I) S) T).metric (T - s)).inner y
          (gradientFun (I := I)
            ((reverseFamily (I := I) (M := M) (flowG (I := I) S) T).metric (T - s))
            (perelmanPotential (Module.finrank ℝ E) (T - s)
              (reverseHeat T (fun r z => K x T z r) (T - s))) y)
          (gradientFun (I := I)
            ((reverseFamily (I := I) (M := M) (flowG (I := I) S) T).metric (T - s))
            (perelmanPotential (Module.finrank ℝ E) (T - s)
              (reverseHeat T (fun r z => K x T z r) (T - s))) y) -
        (-S.scalar (T - (T - s)) y) - (Module.finrank ℝ E : ℝ) / (2 * (T - s))) * -1) s :=
    hpde.comp s hsub
  have hev :
      ((fun τ : ℝ => perelmanPotential (Module.finrank ℝ E) τ
          (reverseHeat T (fun q z => K x T z q) τ) y) ∘ fun r : ℝ => T - r) =ᶠ[𝓝 s]
        fun r => f r y := by
    filter_upwards [Metric.ball_mem_nhds s hδ] with r hr
    have hrm := hδsub hr
    have hpot := f_eq_perelmanPotential (x := x) (Module.finrank ℝ E) T K f hu
      (D.regular_subset hrm.1) hrm.2 y
    change perelmanPotential (Module.finrank ℝ E) (T - r)
        (reverseHeat T (fun q z => K x T z q) (T - r)) y = f r y
    have hrev : reverseHeat T (fun q z => K x T z q) (T - r) = fun z => K x T z r := by
      funext z; simp [reverseHeat]
    rw [hrev]
    exact hpot.symm
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hpot_s : perelmanPotential (Module.finrank ℝ E) (T - s)
      (reverseHeat T (fun q z => K x T z q) (T - s)) = f s := by
    have hrev : reverseHeat T (fun q z => K x T z q) (T - s) = fun z => K x T z s := by
      funext z; simp [reverseHeat]
    rw [hrev]
    funext z
    exact (f_eq_perelmanPotential (x := x) (Module.finrank ℝ E) T K f hu
      (D.regular_subset hs) hsT z).symm
  have hmet_s : (flowG (I := I) S).metric s = S.base.metric s := rfl
  dsimp only [Function.comp_def, reverseFamily, laplacianAt]
  rw [sub_sub_cancel, hpot_s, hmet_s]
  ring

private lemma cor94_alg (L g2 dg gdot2 R fv D2 nR : ℝ)
    (h1 : L - 1 / 2 * g2 + 1 / 2 * R + fv / D2 - nR / D2 ≤ 0)
    (h2 : 0 ≤ g2 + 2 * dg + gdot2) :
    -(-L + g2 - R + nR / D2 + dg) ≤ 1 / 2 * (R + gdot2) - fv / D2 := by
  linarith

private lemma inner_curve_continuousOn
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t T : ℝ} (ht : t ∈ D.carrier) (hT : T ∈ D.carrier)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContinuousOn
      (fun s : ℝ => (S.base.metric s).inner (γ s)
        ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1) ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1))
      (Set.Ico t T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let P := {s : ℝ // s ∈ Set.Ico t T}
  have h1 : Continuous (fun s : ℝ =>
      (⟨s, (1 : TangentSpace 𝓘(ℝ, ℝ) s)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    rw [continuous_iff_continuousAt]
    intro s
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
        (fun q : ℝ => (⟨q, (1 : TangentSpace 𝓘(ℝ, ℝ) q)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) s := by
      rw [Bundle.contMDiffAt_totalSpace]
      exact ⟨contMDiffAt_id, contMDiffAt_const.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp [mfld_simps]; rfl)⟩
    exact hc.continuousAt
  have htm : Continuous (fun s : ℝ =>
      TotalSpace.mk' E (E := fun z : M => TangentSpace I z) (γ s)
        ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1)) := by
    have hc := (ContMDiff.contMDiff_tangentMap hγ (m := 0) (by simp)).continuous.comp h1
    exact hc.congr fun s => rfl
  let hv : ∀ _ : Fin 2, Continuous (fun p : P =>
      TotalSpace.mk' E (E := fun z : M => TangentSpace I z) (γ p.1)
        ((mfderiv 𝓘(ℝ, ℝ) I γ p.1) 1)) := fun _ => htm.comp continuous_subtype_val
  exact hS.smoothMetric.metricTensor_cont.eval_continuous (P := P)
    (τ := Subtype.val) continuous_subtype_val
    (fun s => hD.ordConnected.out ht hT ⟨s.2.1, s.2.2.le⟩)
    (hγ.continuous.comp continuous_subtype_val) hv

/-- Unconditional zero-axiom implication `PerelmanCor9_3Statement → PerelmanCor9_4Statement`.
At interior times `t ∈ D.regular ∩ Iio T`, we combine `perelman_prop9_1` / `PerelmanCor9_3Statement`
(`perelmanV ≤ 0`), the conjugate-heat potential PDE (`potential_pde`), and the spacetime chain
rule along `γ` (`hasDerivAt_along_curve`); non-regular endpoint times `t ∈ D.carrier \ D.regular`
follow by right-sided continuity on `D.carrier ∩ Iio T = Ico t T`. -/
theorem perelman_cor9_4_of_cor9_3
    [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
    (hCor93 : GenericTypeI.PendingPreview.PerelmanCor9_3Statement (I := I) (M := M)) :
    GenericTypeI.PendingPreview.PerelmanCor9_4Statement (I := I) (M := M) := by
  intro D hD S hS K hK hsm hpos _hmass x T hT hT0 hTT f hfjoint hu t ht htT γ hγ
  have hu_conj : ∀ s ∈ D.regular, s < T → ∀ y : M,
      conjHeatOp (I := I) S (perelmanU (M := M) (Module.finrank ℝ E) T f) s y = 0 := by
    intro s hs hsT y
    have hev : (fun r : ℝ => perelmanU (M := M) (Module.finrank ℝ E) T f r y) =ᶠ[𝓝 s]
        fun r => K x T y r := by
      filter_upwards [Filter.inter_mem (D.regular_mem_nhds hs) (isOpen_Iio.mem_nhds hsT)] with
        r hr
      exact hu r hr.1 hr.2 y
    have hslice : perelmanU (M := M) (Module.finrank ℝ E) T f s = fun z => K x T z s := by
      funext z; exact hu s (D.regular_subset hs) hsT z
    unfold conjHeatOp
    rw [hev.deriv_eq, hslice]
    have h0 := hK.conjHeatOp_eq_zero x hT hs hsT y
    simpa only [conjHeatOp, (hK.conj_heat_eq_regular x hT hs hsT y).deriv] using h0
  have hdelta : ∀ φ : M → ℝ, Continuous φ →
      Tendsto
        (fun s : ℝ => ∫ y, φ y * perelmanU (M := M) (Module.finrank ℝ E) T f s y
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))
        (𝓝[D.carrier ∩ Set.Iio T] T) (𝓝 (φ x)) := by
    intro φ hφ
    refine (hK.conj_heat_terminal x T hT φ hφ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hu s hs.1 hs.2 y]
  have hv_le : ∀ s ∈ D.carrier, s < T → ∀ y : M,
      GenericTypeI.PendingPreview.perelmanV (I := I) S (Module.finrank ℝ E) T f s y ≤ 0 :=
    hCor93 D hD S hS x T hT hT0 hTT f hfjoint hu_conj hdelta
  have h_interior : ∀ s ∈ D.regular, ∀ (hsT : s < T),
      -deriv (fun r : ℝ => f r (γ r)) s ≤
        1 / 2 * (S.scalar s (γ s) +
          (S.base.metric s).inner (γ s)
            ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1) ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1)) -
          f s (γ s) / (2 * (T - s)) := by
    intro s hs hsT
    have htime := deriv_time_from_kernel hK hsm hpos x hT f hu hs hsT (γ s)
    have hF_at : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
        (fun p : ℝ × M => f p.1 p.2) (s, γ s) :=
      (hfjoint.contMDiffAt (prod_mem_nhds
        (Filter.inter_mem (D.regular_mem_nhds hs) (isOpen_Iio.mem_nhds hsT))
        Filter.univ_mem)).mdifferentiableAt (by simp)
    have hcurve := DifferentialGeometry.Analysis.Calculus.hasDerivAt_along_curve
      (S.base.metric s) hF_at (hγ.mdifferentiableAt (by simp)) htime
    rw [hcurve.deriv]
    have hv_s := hv_le s (D.regular_subset hs) hsT (γ s)
    have hu_pos := perelmanU_pos (M := M) (Module.finrank ℝ E) hsT f (γ s)
    have hfac_nonpos :
        (T - s) * (2 * laplacianAt (I := I) (flowG (I := I) S) s (f s) (γ s) -
          (S.base.metric s).inner (γ s)
            (gradientFun (I := I) (S.base.metric s) (f s) (γ s))
            (gradientFun (I := I) (S.base.metric s) (f s) (γ s)) +
          S.scalar s (γ s)) + f s (γ s) - (Module.finrank ℝ E : ℝ) ≤ 0 := by
      have hmul : _ * perelmanU (M := M) (Module.finrank ℝ E) T f s (γ s) ≤ 0 := hv_s
      exact nonpos_of_mul_nonpos_left hmul hu_pos
    have hpos_sq : 0 ≤ (S.base.metric s).inner (γ s)
        (gradientFun (I := I) (S.base.metric s) (f s) (γ s) + (mfderiv 𝓘(ℝ, ℝ) I γ s) 1)
        (gradientFun (I := I) (S.base.metric s) (f s) (γ s) + (mfderiv 𝓘(ℝ, ℝ) I γ s) 1) := by
      by_cases hz : gradientFun (I := I) (S.base.metric s) (f s) (γ s) +
          (mfderiv 𝓘(ℝ, ℝ) I γ s) 1 = 0
      · rw [hz]; simp
      · exact ((S.base.metric s).pos _ _ hz).le
    have hexpand :
        (S.base.metric s).inner (γ s)
            (gradientFun (I := I) (S.base.metric s) (f s) (γ s) + (mfderiv 𝓘(ℝ, ℝ) I γ s) 1)
            (gradientFun (I := I) (S.base.metric s) (f s) (γ s) + (mfderiv 𝓘(ℝ, ℝ) I γ s) 1) =
          (S.base.metric s).inner (γ s)
            (gradientFun (I := I) (S.base.metric s) (f s) (γ s))
            (gradientFun (I := I) (S.base.metric s) (f s) (γ s)) +
          2 * (S.base.metric s).inner (γ s)
            (gradientFun (I := I) (S.base.metric s) (f s) (γ s))
            ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1) +
          (S.base.metric s).inner (γ s)
            ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1) ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1) := by
      simp only [map_add, add_apply]
      rw [(S.base.metric s).symm (γ s) ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1)
        (gradientFun (I := I) (S.base.metric s) (f s) (γ s))]
      ring
    have hT_pos : 0 < 2 * (T - s) := by linarith
    have hdiv := div_nonpos_of_nonpos_of_nonneg hfac_nonpos hT_pos.le
    rw [sub_div, add_div] at hdiv
    have hsimp :
        (T - s) * (2 * laplacianAt (I := I) (flowG (I := I) S) s (f s) (γ s) -
          (S.base.metric s).inner (γ s)
            (gradientFun (I := I) (S.base.metric s) (f s) (γ s))
            (gradientFun (I := I) (S.base.metric s) (f s) (γ s)) +
          S.scalar s (γ s)) / (2 * (T - s)) =
        laplacianAt (I := I) (flowG (I := I) S) s (f s) (γ s) -
          1 / 2 * (S.base.metric s).inner (γ s)
            (gradientFun (I := I) (S.base.metric s) (f s) (γ s))
            (gradientFun (I := I) (S.base.metric s) (f s) (γ s)) +
          1 / 2 * S.scalar s (γ s) := by
      field_simp [ne_of_gt (sub_pos.mpr hsT)]
    rw [hsimp] at hdiv
    rw [hexpand] at hpos_sq
    exact cor94_alg _ _ _ _ _ _ _ _ hdiv hpos_sq
  by_cases htr : t ∈ D.regular
  · have hnhds : D.carrier ∩ Set.Iio T ∈ 𝓝 t :=
      Filter.inter_mem (D.regular_mem_nhds htr) (isOpen_Iio.mem_nhds htT)
    rw [derivWithin_of_mem_nhds hnhds]
    exact h_interior t htr htT
  · have hdom : D.carrier ∩ Set.Iio T = Set.Ico t T :=
      carrier_inter_Iio_eq_Ico_of_notMem_regular hD ht htr htT hT
    have hIoo_sub : Set.Ioo t T ⊆ D.regular ∩ Set.Iio T := by
      intro s hs
      refine ⟨?_, hs.2⟩
      rw [hD.regular_eq]
      exact interior_mono (hD.ordConnected.out ht hT) (by rwa [interior_Icc])
    have hg_smooth : ContDiffOn ℝ ∞ (fun s : ℝ => f s (γ s)) (Set.Ico t T) := by
      have hcomp := hfjoint.comp ((contMDiff_id.prodMk hγ).contMDiffOn) (fun s hs => by
        rw [hdom]; exact ⟨hs, Set.mem_univ _⟩)
      exact (contMDiffOn_iff_contDiffOn.mp hcomp).congr fun _ _ => rfl
    have hLHS_lim : Tendsto (fun s : ℝ => -deriv (fun r : ℝ => f r (γ r)) s)
        (𝓝[Set.Ioo t T] t)
        (𝓝 (-derivWithin (fun r : ℝ => f r (γ r)) (D.carrier ∩ Set.Iio T) t)) := by
      have hdw_cont : ContinuousOn (derivWithin (fun r : ℝ => f r (γ r)) (Set.Ico t T))
          (Set.Ico t T) :=
        hg_smooth.continuousOn_derivWithin (uniqueDiffOn_Ico t T) (by simp)
      have htend := hdw_cont t ⟨le_rfl, htT⟩
      rw [hdom]
      refine (htend.neg.mono_left (nhdsWithin_mono t Set.Ioo_subset_Ico_self)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Pi.neg_apply, derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Set.Ioo_subset_Ico_self)]
    have hRHS_lim : Tendsto (fun s : ℝ =>
          1 / 2 * (S.scalar s (γ s) +
            (S.base.metric s).inner (γ s)
              ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1) ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1)) -
            f s (γ s) / (2 * (T - s)))
        (𝓝[Set.Ioo t T] t)
        (𝓝 (1 / 2 * (S.scalar t (γ t) +
            (S.base.metric t).inner (γ t)
              ((mfderiv 𝓘(ℝ, ℝ) I γ t) 1) ((mfderiv 𝓘(ℝ, ℝ) I γ t) 1)) -
            f t (γ t) / (2 * (T - t)))) := by
      have hsc_c : ContinuousOn (fun s : ℝ => S.scalar s (γ s)) (Set.Ico t T) := by
        have hc := hS.scalarCont.comp (continuous_id.prodMk hγ.continuous).continuousOn
          (fun s (hs : s ∈ Set.Ico t T) =>
            ⟨hD.ordConnected.out ht hT ⟨hs.1, hs.2.le⟩, Set.mem_univ _⟩)
        exact hc
      have hgam_c := inner_curve_continuousOn hD S hS ht hT γ hγ
      have hf_c : ContinuousOn (fun s : ℝ => f s (γ s)) (Set.Ico t T) := by
        have hc := hfjoint.continuousOn.comp (continuous_id.prodMk hγ.continuous).continuousOn
          (fun s (hs : s ∈ Set.Ico t T) => by rw [hdom]; exact ⟨hs, Set.mem_univ _⟩)
        exact hc
      have hdiv_c : ContinuousOn (fun s : ℝ => f s (γ s) / (2 * (T - s))) (Set.Ico t T) :=
        hf_c.div₀ (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun s hs => mul_ne_zero two_ne_zero (sub_pos.mpr hs.2).ne')
      have htot := (((continuousOn_const (c := (1 / 2 : ℝ))).mul (hsc_c.add hgam_c)).sub hdiv_c)
        t ⟨le_rfl, htT⟩
      exact htot.mono_left (nhdsWithin_mono t Set.Ioo_subset_Ico_self)
    have hmem_cl : t ∈ closure (Set.Ioo t T) := by
      rw [closure_Ioo htT.ne]; exact ⟨le_rfl, htT.le⟩
    have : (𝓝[Set.Ioo t T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
      (eventually_nhdsWithin_of_forall fun s hs => h_interior s (hIoo_sub hs).1 hs.2)

end Cor94OfCor93

section HarnackEq92OfCor94

open MeasureTheory Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Entropy

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Unconditional zero-axiom implication `PerelmanCor9_4Statement → PerelmanHarnackEq9_2Statement`:
restricts to `[T - b, T]`, recovers joint smoothness of `f` from `hsm.jointSmooth_right` and
positivity `hpos`, applies `PerelmanCor9_4Statement` to the constant spatial curve `γ(s) = y`,
reparametrizes `v = T - s` for `φ(v) = √v · f(T - v, y)`, and integrates over `[a, b]`. -/
theorem perelman_harnack_eq9_2_of_cor9_4
    [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
    (hCor94 : GenericTypeI.PendingPreview.PerelmanCor9_4Statement (I := I) (M := M)) :
    GenericTypeI.PendingPreview.PerelmanHarnackEq9_2Statement (I := I) (M := M) := by
  intro D hD S hS K hK hsm hpos hmass x T hT hT0 hTT f hu a b ha_pos hab ha_reg hb_reg y
  have : SigmaCompactSpace M := inferInstance
  have : CompleteSpace E := inferInstance
  have : IsManifold I 1 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  let D' := RealTimeInterval.closed (T - b) T (by linarith)
  have hD' : D'.IsGenuine := RealTimeInterval.closed_isGenuine (by linarith)
  have hD'_car : D'.carrier ⊆ D.carrier :=
    hD.ordConnected.out (D.regular_subset hb_reg) hT
  have hD'_reg : D'.regular ⊆ D.regular := by
    rw [hD.regular_eq]
    intro s hs
    change s ∈ Set.Ioo (T - b) T at hs
    have h1 : s ∈ interior (Set.Icc (T - b) T) := by rwa [interior_Icc]
    exact interior_mono hD'_car h1
  let S' := S.timeRestrict D'
  have hS' : IsSolutionOn (I := I) S' :=
    isSolutionOn_timeRestrict (I := I) hS hD'_car hD'_reg
  have hK' : IsHeatKernel (I := I) S' K :=
    { sliceSmooth_left := fun z s hs t ht hst =>
        hK.sliceSmooth_left z s (hD'_car hs) t (hD'_car ht) hst
      sliceSmooth_right := fun z t ht s hs hst =>
        hK.sliceSmooth_right z t (hD'_car ht) s (hD'_car hs) hst
      heat_eq := fun z s hs t ht hst w =>
        (hK.heat_eq z s (hD'_car hs) t (hD'_car ht) hst w).mono hD'_car
      heat_initial := fun z s hs φ hφ =>
        (hK.heat_initial z s (hD'_car hs) φ hφ).mono_left
          (nhdsWithin_mono s (Set.inter_subset_inter_left _ hD'_car))
      conj_heat_eq := fun z t ht s hs hst w =>
        (hK.conj_heat_eq z t (hD'_car ht) s (hD'_car hs) hst w).mono hD'_car
      conj_heat_terminal := fun z t ht φ hφ =>
        (hK.conj_heat_terminal z t (hD'_car ht) φ hφ).mono_left
          (nhdsWithin_mono t (Set.inter_subset_inter_left _ hD'_car)) }
  have hsm' : IsHeatKernelSmooth (I := I) D' K :=
    { jointSmooth_left := fun z s hs =>
        (hsm.jointSmooth_left z s (hD'_car hs)).mono
          (Set.prod_mono (Set.inter_subset_inter_left _ hD'_reg) Set.Subset.rfl)
      jointCont_left := fun z s hs =>
        (hsm.jointCont_left z s (hD'_car hs)).mono
          (Set.prod_mono (Set.inter_subset_inter_left _ hD'_car) Set.Subset.rfl)
      jointSmooth_right := fun z t ht =>
        (hsm.jointSmooth_right z t (hD'_car ht)).mono
          (Set.prod_mono (Set.inter_subset_inter_left _ hD'_reg) Set.Subset.rfl)
      jointCont_right := fun z t ht =>
        (hsm.jointCont_right z t (hD'_car ht)).mono
          (Set.prod_mono (Set.inter_subset_inter_left _ hD'_car) Set.Subset.rfl)
      jointSmooth_all :=
        hsm.jointSmooth_all.mono (fun p hp => ⟨hD'_reg hp.1, hD'_reg hp.2.1, hp.2.2⟩) }
  have hpos' : IsHeatKernelPositive D' K :=
    fun z t ht w s hs hst => hpos z t (hD'_car ht) w s (hD'_car hs) hst
  have hmass' : IsHeatKernelUnitMass (I := I) S' K :=
    fun z t ht s hs hst => hmass z t (hD'_car ht) s (hD'_car hs) hst
  have hD'_sub_reg : D'.carrier ∩ Set.Iio T ⊆ D.regular ∩ Set.Iio T := by
    rintro s ⟨⟨hs1, _⟩, hsT⟩
    refine ⟨?_, hsT⟩
    rcases eq_or_lt_of_le hs1 with rfl | hlt
    · exact hb_reg
    · exact hD'_reg ⟨hlt, hsT⟩
  have hf_pot_smooth : ∀ {U : Set ℝ}, U ⊆ D.regular ∩ Set.Iio T →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => f q.1 q.2) (U ×ˢ Set.univ) := by
    intro U hU
    have hK_sm0 := (hsm.jointSmooth_right x T hT).mono (Set.prod_mono hU Set.Subset.rfl)
    refine ContMDiffOn.congr ?_ (fun p hp =>
      f_eq_perelmanPotential (x := x) (Module.finrank ℝ E) T K f hu
        (D.regular_subset (hU hp.1).1) (hU hp.1).2 p.2)
    intro q hq
    have hK_at := hK_sm0 q hq
    have hsub_pos : 0 < T - q.1 := sub_pos.mpr (hU hq.1).2
    have hpref_at : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => perelmanDensityPrefactor (Module.finrank ℝ E) (T - p.1)) q := by
      have hsub : ContDiffAt ℝ ∞ (fun r : ℝ => 4 * Real.pi * (T - r)) q.1 :=
        contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)
      have hrp : ContDiffAt ℝ ∞ (fun z : ℝ => z ^ (-(Module.finrank ℝ E : ℝ) / 2))
          (4 * Real.pi * (T - q.1)) :=
        Real.contDiffAt_rpow_const_of_ne (x := 4 * Real.pi * (T - q.1))
          (p := -(Module.finrank ℝ E : ℝ) / 2) (by positivity)
      exact (hrp.comp q.1 hsub).comp_contMDiffAt (contMDiffAt_fst (I := 𝓘(ℝ, ℝ)) (J := I))
    have hq_div := hK_at.div₀ hpref_at.contMDiffWithinAt (prefactor_pos _ hsub_pos).ne'
    have hlog : ContDiffAt ℝ ∞ Real.log
        (K x T q.2 q.1 / perelmanDensityPrefactor (Module.finrank ℝ E) (T - q.1)) :=
      Real.contDiffAt_log.2
        (div_pos (hpos x T hT q.2 q.1 (D.regular_subset (hU hq.1).1) (hU hq.1).2)
          (prefactor_pos _ hsub_pos)).ne'
    exact (hlog.contMDiffAt.comp_contMDiffWithinAt q hq_div).neg
  have hfjoint' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D'.carrier ∩ Set.Iio T) ×ˢ Set.univ) :=
    hf_pot_smooth hD'_sub_reg
  have hCor_const : ∀ s ∈ Set.Ioo a b,
      -deriv (fun r : ℝ => f r y) (T - s) ≤
        1 / 2 * S.scalar (T - s) y - f (T - s) y / (2 * s) := by
    intro s hs
    have hTs_car : T - s ∈ D'.carrier := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hTs_lt : T - s < T := by linarith [hs.1]
    have hc := hCor94 D' hD' S' hS' K hK' hsm' hpos' hmass' x T
      ⟨by linarith, le_rfl⟩ (fun r hr => hT0 r (hD'_car hr)) (fun r hr => hr.2)
      f hfjoint' (fun r hr hrT z => hu r (hD'_car hr) hrT z) (T - s) hTs_car hTs_lt
      (fun _ => y) contMDiff_const
    have hnhds : D'.carrier ∩ Set.Iio T ∈ 𝓝 (T - s) := by
      refine Filter.inter_mem ?_ (isOpen_Iio.mem_nhds hTs_lt)
      exact Icc_mem_nhds (by linarith [hs.2]) (by linarith [hs.1])
    rw [derivWithin_of_mem_nhds hnhds] at hc
    have hmf0 : (mfderiv 𝓘(ℝ, ℝ) I (fun _ : ℝ => y) (T - s)) 1 = 0 := by
      rw [mfderiv_const]; rfl
    simp only [hmf0, map_zero, add_zero, sub_sub_cancel] at hc
    exact hc
  let φ : ℝ → ℝ := fun v => Real.sqrt v * f (T - v) y
  let φ' : ℝ → ℝ := fun v =>
    (1 / (2 * Real.sqrt v)) * f (T - v) y - Real.sqrt v * deriv (fun r : ℝ => f r y) (T - v)
  have hf_time_sm : ContDiffOn ℝ ∞ (fun r : ℝ => f r y) (Set.Ico (T - b) T) := by
    have h1 := hfjoint'.comp ((contMDiff_id.prodMk contMDiff_const).contMDiffOn)
      (s := Set.Ico (T - b) T) (fun r hr => ⟨⟨⟨hr.1, hr.2.le⟩, hr.2⟩, Set.mem_univ y⟩)
    exact (contMDiffOn_iff_contDiffOn.mp h1).congr fun _ _ => rfl
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := by
    have hmap : ContinuousOn (fun v : ℝ => T - v) (Set.Icc a b) :=
      (continuous_const.sub continuous_id).continuousOn
    have hmaps : Set.MapsTo (fun v : ℝ => T - v) (Set.Icc a b) (Set.Ico (T - b) T) :=
      fun v hv => ⟨by linarith [hv.2], by linarith [lt_of_lt_of_le ha_pos hv.1]⟩
    exact (Real.continuous_sqrt.continuousOn).mul (hf_time_sm.continuousOn.comp hmap hmaps)
  have hφ_deriv : ∀ v ∈ Set.Ioo a b, HasDerivAt φ (φ' v) v := by
    intro v hv
    have hv_pos : 0 < v := lt_trans ha_pos hv.1
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt v)) v :=
      Real.hasDerivAt_sqrt hv_pos.ne'
    have hsub : HasDerivAt (fun w : ℝ => T - w) (-1) v :=
      (hasDerivAt_id v).const_sub T
    have hf_diff : DifferentiableAt ℝ (fun r : ℝ => f r y) (T - v) := by
      have hnhds : Set.Ico (T - b) T ∈ 𝓝 (T - v) :=
        Ico_mem_nhds (by linarith [hv.2]) (by linarith [hv.1])
      exact (hf_time_sm.differentiableOn (by simp)).differentiableAt hnhds
    have hf_comp : HasDerivAt (fun w : ℝ => f (T - w) y)
        (-deriv (fun r : ℝ => f r y) (T - v)) v := by
      simpa [Function.comp_def] using hf_diff.hasDerivAt.comp v hsub
    have hprod := hsq.mul hf_comp
    refine hprod.congr_deriv ?_
    dsimp only [φ']
    ring
  have hφ'_int : IntervalIntegrable φ' volume a b := by
    have hmap : ContinuousOn (fun v : ℝ => T - v) (Set.Icc a b) :=
      (continuous_const.sub continuous_id).continuousOn
    have hf_reg : ContDiffOn ℝ ∞ (fun r : ℝ => f r y) (D.regular ∩ Set.Iio T) := by
      have hcomp := (hf_pot_smooth Subset.rfl).comp
        ((contMDiff_id.prodMk contMDiff_const).contMDiffOn)
        (s := D.regular ∩ Set.Iio T) (fun r hr => ⟨hr, Set.mem_univ y⟩)
      exact (contMDiffOn_iff_contDiffOn.mp hcomp).congr fun _ _ => rfl
    have hderiv_cont : ContinuousOn (deriv (fun r : ℝ => f r y)) (D.regular ∩ Set.Iio T) := by
      have hopen : IsOpen (D.regular ∩ Set.Iio T) := D.regular_isOpen.inter isOpen_Iio
      have hc := hf_reg.continuousOn_derivWithin hopen.uniqueDiffOn (by simp)
      refine hc.congr fun r hr => ?_
      rw [derivWithin_of_mem_nhds (hopen.mem_nhds hr)]
    have hmaps_reg : Set.MapsTo (fun v : ℝ => T - v) (Set.Icc a b) (D.regular ∩ Set.Iio T) := by
      intro v hv
      have hva : 0 < v := lt_of_lt_of_le ha_pos hv.1
      refine ⟨?_, by change T - v < T; linarith⟩
      rcases eq_or_lt_of_le hv.2 with hvb | hvb
      · rw [hvb]; exact hb_reg
      · exact hD'_reg (by change T - v ∈ Set.Ioo (T - b) T; exact ⟨by linarith, by linarith⟩)
    have hφ'_cont : ContinuousOn φ' (Set.Icc a b) := by
      have h1 : ContinuousOn (fun v : ℝ => 1 / (2 * Real.sqrt v)) (Set.Icc a b) :=
        continuousOn_const.div₀ (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
          (fun v hv => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (lt_of_lt_of_le ha_pos hv.1)).ne')
      have hf_c := hf_reg.continuousOn.comp hmap hmaps_reg
      have hd_c := hderiv_cont.comp hmap hmaps_reg
      exact (h1.mul hf_c).sub (Real.continuous_sqrt.continuousOn.mul hd_c)
    exact hφ'_cont.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hφ_cont hφ_deriv hφ'_int
  have hrhs_cont : ContinuousOn (fun v : ℝ => (1 / 2 : ℝ) * (Real.sqrt v * S.scalar (T - v) y))
      (Set.Icc a b) := by
    have hmap : ContinuousOn (fun v : ℝ => (T - v, y)) (Set.Icc a b) :=
      ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn
    have hmaps : Set.MapsTo (fun v : ℝ => (T - v, y)) (Set.Icc a b) (D.carrier ×ˢ Set.univ) :=
      fun v hv => ⟨hD'_car ⟨by linarith [hv.2], by linarith [lt_of_lt_of_le ha_pos hv.1]⟩,
        Set.mem_univ y⟩
    have hsc := hS.scalarCont.comp hmap hmaps
    exact continuousOn_const.mul (Real.continuous_sqrt.continuousOn.mul hsc)
  have hrhs_int : IntervalIntegrable (fun v : ℝ => (1 / 2 : ℝ) * (Real.sqrt v * S.scalar (T - v) y))
      volume a b :=
    hrhs_cont.intervalIntegrable_of_Icc hab
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab hφ'_int hrhs_int ?_
  · rw [hftc, intervalIntegral.integral_const_mul] at hmono
    have hsqb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
    have hdiv := div_le_div_of_nonneg_right (by linarith [hmono] :
      Real.sqrt b * f (T - b) y ≤ Real.sqrt a * f (T - a) y +
        1 / 2 * ∫ v in a..b, Real.sqrt v * S.scalar (T - v) y) hsqb_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hsqb_pos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    rw [Real.sqrt_div ha_pos.le]
    field_simp [hsqb_pos.ne']
  · intro v hv
    have hc := hCor_const v hv
    have hv_pos : 0 < v := lt_trans ha_pos hv.1
    have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    have hpt : φ' v = Real.sqrt v *
        (-deriv (fun r : ℝ => f r y) (T - v) + f (T - v) y / (2 * v)) := by
      dsimp only [φ']
      field_simp [hsq_pos.ne', hv_pos.ne']
      rw [Real.sq_sqrt hv_pos.le]
      ring
    rw [hpt]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith [hc] :
      -deriv (fun r : ℝ => f r y) (T - v) + f (T - v) y / (2 * v) ≤
        1 / 2 * S.scalar (T - v) y) hsq_pos.le]

end HarnackEq92OfCor94

end DifferentialGeometry.RicciFlow
