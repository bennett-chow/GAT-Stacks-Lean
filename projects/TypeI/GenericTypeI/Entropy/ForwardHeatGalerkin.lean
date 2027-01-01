module

public import DGExt.Analysis.Parabolic.ForwardHeatGalerkin.Classical
public import GenericTypeI.Entropy.BamLem27
public import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates

/-!
# Global Smooth Forward-Heat Existence and Unconditional Proof of Bamler's Lemma 2.7

This file discharges the two headline requirements of packet `x-h1-forward-heat-global-lem27`
using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `forwardHeatSmoothExists : ForwardHeatSmoothExistsStatement`, proved for arbitrary
   compact boundaryless manifolds `M` (handling boundaryless model via `BoundarylessLift`,
   the zero-dimensional case `Module.finrank ℝ E = 0` directly, and positive dimensions via
   `fwd_exists_heat_solution_global` in
   `DGExt.Analysis.Parabolic.ForwardHeatGalerkin.Classical`);
2. `bamEntropy_lem2_7_proved : BamEntropyLem2_7Statement`, proved unconditionally via
   `bamEntropy_lem2_7_of_forwardHeatExists` from `GenericTypeI/Entropy/BamLem27.lean`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI.PendingPreview

open MeasureTheory Set Filter
open scoped ENNReal Manifold ContDiff Topology BigOperators

open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.RicciFlow.Entropy.Forward

universe u uE uH

section FixedManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M]

private local instance instMeasurableSpaceFwdE : MeasurableSpace E := borel E
private local instance instBorelSpaceFwdE : BorelSpace E := ⟨rfl⟩
private local instance instMeasurableSpaceFwdM : MeasurableSpace M := borel M
private local instance instBorelSpaceFwdM : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- **Unconditional global smooth forward-heat existence with endpoint `C¹` gradient
regularity** on compact regular intervals `[a, b] ⊆ D.regular`, discharging
`ForwardHeatSmoothExistsStatement` from `GenericTypeI/Entropy/BamLem27.lean`. -/
theorem forwardHeatSmoothExists :
    ForwardHeatSmoothExistsStatement (E := E) (H := H) (I := I) (M := M) := by
  classical
  intro D _hD S hS a b hab hreg u₀ hu₀
  by_cases hdim : Module.finrank Real E = 0
  · have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hdim
    let Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M :=
      BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
    refine ⟨fun _ x => u₀ x, ?_, rfl, ?_⟩
    · refine
        { jointSmooth := (hu₀.comp contMDiff_snd).contMDiffOn
          jointCont := (hu₀.continuous.comp continuous_snd).continuousOn
          sliceSmooth := fun _ _ => hu₀
          equation := fun t _ht x => ?_ }
      simp only [zero_mul, add_zero]
      have hconst : HasDerivAt (fun _ : Real => u₀ x) 0 t := hasDerivAt_const t (u₀ x)
      refine hconst.congr_deriv ?_
      symm
      let z : BoundarylessLift I M := Φ.symm x
      let gL : SmoothRiemannianMetric 𝓘(Real, E) (BoundarylessLift I M) :=
        Diffeomorph.pullbackMetricCross (S.base.metric t) Φ
      have hpull : laplacianAt (I := I) (flowG (I := I) S) t u₀ x =
          laplacian (I := 𝓘(Real, E)) (leviCivitaConnection gL) gL (u₀ ∘ Φ) z := by
        rw [← Φ.apply_symm_apply x]
        unfold laplacianAt
        change laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t) u₀
            (Φ z) =
          laplacian (leviCivitaConnection gL) gL (u₀ ∘ Φ) z
        exact (laplacian_pullbackCross (S.base.metric t) Φ
          (hu₀.contMDiffAt.of_le (by decide))).symm
      let φ := extChartAt 𝓘(Real, E) z
      let uE : E → Real := fun e => u₀ (Φ (φ.symm e))
      have hz_src : z ∈ (chartAt E z).source := mem_chart_source E z
      have huE_inf : ContDiffAt Real ∞ uE (φ z) := by
        have h1 : ContMDiffAt 𝓘(Real, E) 𝓘(Real, Real) ∞ (u₀ ∘ Φ) z :=
          (hu₀.comp Φ.contMDiff).contMDiffAt
        have hV : φ.target ∈ 𝓝 (φ z) :=
          (isOpen_extChartAt_target (I := 𝓘(Real, E)) z).mem_nhds (mem_extChartAt_target z)
        have hsym : ContMDiffAt 𝓘(Real, E) 𝓘(Real, E) ∞ φ.symm (φ z) :=
          (contMDiffOn_extChartAt_symm (I := 𝓘(Real, E)) (x := z) _
            (mem_extChartAt_target z)).contMDiffAt hV
        have hleft : φ.symm (φ z) = z := φ.left_inv (mem_extChartAt_source z)
        have h1' : ContMDiffAt 𝓘(Real, E) 𝓘(Real, Real) ∞ (u₀ ∘ Φ) (φ.symm (φ z)) := by
          simpa only [hleft] using h1
        exact (h1'.comp (φ z) hsym).contDiffAt
      have huE_sm : ContDiffAt Real 2 uE (φ z) :=
        huE_inf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      have hcongr : (uE ∘ φ) =ᶠ[𝓝 z] (u₀ ∘ Φ) := by
        filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(Real, E)) z] with z' hz'
        simp only [Function.comp_apply, uE, φ.left_inv hz']
      have hlap_congr :
          laplacian (I := 𝓘(Real, E)) (leviCivitaConnection gL) gL (u₀ ∘ Φ) z =
            laplacian (I := 𝓘(Real, E)) (leviCivitaConnection gL) gL (uE ∘ φ) z :=
        laplacian_congr_of_eventuallyEq (leviCivitaConnection gL) gL
          (hu₀.comp Φ.contMDiff).contMDiffAt
          (huE_inf.contMDiffAt.comp z (contMDiffAt_extChartAt (I := 𝓘(Real, E)) (x := z)))
          hcongr.symm
      have hcoord := laplacian_comp_extChartAt (I := 𝓘(Real, E)) gL z hz_src huE_sm
      rw [hpull, hlap_congr, hcoord]
      exact Finset.sum_eq_zero fun i _ =>
        absurd (lt_of_lt_of_eq i.isLt hdim) (Nat.not_lt_zero _)
    · refine (continuousOn_const (c := (0 : Real))).congr ?_
      rintro ⟨t, x⟩ _
      have hgrad0 : gradFun (I := I) (S.base.metric t) u₀ x = 0 :=
        @Subsingleton.elim (TangentSpace I x) hsubE _ _
      dsimp only
      rw [normGradSqFun_def]
      change (S.base.metric t).inner x (gradFun (I := I) (S.base.metric t) u₀ x)
          (gradFun (I := I) (S.base.metric t) u₀ x) = 0
      rw [hgrad0]
      simp
  · have : NeZero (Module.finrank Real E) := ⟨hdim⟩
    let L := BoundarylessLift I M
    let : IsManifold 𝓘(Real, E) 1 L := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
    let Φ : L ≃ₘ^∞⟮𝓘(Real, E), I⟯ M := BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
    let SL : SolutionOn (I := 𝓘(Real, E)) (M := L) D := S.pullback Φ
    have hSL : IsSolutionOn (I := 𝓘(Real, E)) SL := hS.pullback S Φ
    obtain ⟨uL, huL_heat, huL_init, huL_grad⟩ :=
      fwd_exists_heat_solution_global (I := 𝓘(Real, E)) (M := L)
        SL.family.metric hSL.smoothMetric hab hreg (u₀ ∘ Φ) (hu₀.comp Φ.contMDiff)
    let u : Real → M → Real := fun t x => uL t (Φ.symm x)
    refine ⟨u, ?_, ?_, ?_⟩
    · refine
        { jointSmooth := ?_
          jointCont := ?_
          sliceSmooth := ?_
          equation := ?_ }
      · have hmap : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod 𝓘(Real, E)) ∞
            (fun q : Real × M => (q.1, Φ.symm q.2)) :=
          contMDiff_fst.prodMk (Φ.symm.contMDiff.comp contMDiff_snd)
        have hmaps : Set.MapsTo (fun q : Real × M => (q.1, Φ.symm q.2))
            (Set.Ioo a b ×ˢ Set.univ) (Set.Ioo a b ×ˢ Set.univ) :=
          fun q hq => ⟨hq.1, Set.mem_univ _⟩
        exact huL_heat.jointSmooth.comp hmap.contMDiffOn hmaps
      · have hmap : Continuous (fun q : Real × M => (q.1, Φ.symm q.2)) :=
          continuous_fst.prodMk (Φ.symm.continuous.comp continuous_snd)
        have hmaps : Set.MapsTo (fun q : Real × M => (q.1, Φ.symm q.2))
            (Set.Icc a b ×ˢ Set.univ) (Set.Icc a b ×ˢ Set.univ) :=
          fun q hq => ⟨hq.1, Set.mem_univ _⟩
        exact huL_heat.jointCont.comp hmap.continuousOn hmaps
      · intro t ht
        exact (huL_heat.sliceSmooth t ht).comp Φ.symm.contMDiff
      · intro t ht x
        have heq := huL_heat.equation t ht (Φ.symm x)
        simp only [zero_mul, add_zero] at heq ⊢
        have hus : ContMDiff I 𝓘(Real, Real) ∞ (u t) :=
          (huL_heat.sliceSmooth t ⟨ht.1.le, ht.2.le⟩).comp Φ.symm.contMDiff
        have hcomp_eq : (u t ∘ (Φ : L → M)) = uL t := by
          funext z; simp only [Function.comp_apply, u, Φ.symm_apply_apply]
        have hlap : laplacianAt (I := I) (flowG (I := I) S) t (u t) x =
            laplacianAt (I := 𝓘(Real, E)) (fwdFlow (I := 𝓘(Real, E)) SL.family.metric)
              t (uL t) (Φ.symm x) := by
          rw [← Φ.apply_symm_apply x]
          unfold laplacianAt
          change laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t) (u t)
              (Φ (Φ.symm x)) =
            laplacian (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ))
              (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ) (uL t) (Φ.symm x)
          rw [← hcomp_eq]
          exact (laplacian_pullbackCross (S.base.metric t) Φ
            (hus.contMDiffAt.of_le (by decide))).symm
        rw [hlap]
        exact heq
    · funext x
      change uL a (Φ.symm x) = u₀ x
      rw [huL_init]
      simp only [Function.comp_apply, Φ.apply_symm_apply]
    · have hmap : Continuous (fun p : Real × M => (p.1, Φ.symm p.2)) :=
        continuous_fst.prodMk (Φ.symm.continuous.comp continuous_snd)
      have hmaps : Set.MapsTo (fun p : Real × M => (p.1, Φ.symm p.2))
          (Set.Icc a b ×ˢ Set.univ) (Set.Icc a b ×ˢ Set.univ) :=
        fun p hp => ⟨hp.1, Set.mem_univ _⟩
      refine (huL_grad.comp hmap.continuousOn hmaps).congr ?_
      rintro ⟨t, x⟩ ⟨ht, _⟩
      have hut : ContMDiff I 𝓘(Real, Real) ∞ (u t) :=
        (huL_heat.sliceSmooth t ht).comp Φ.symm.contMDiff
      have hcomp_eq : (u t ∘ (Φ : L → M)) = uL t := by
        funext z; simp only [Function.comp_apply, u, Φ.symm_apply_apply]
      have hpull := normGradSqFun_pullbackCross (H := H) (S.base.metric t) Φ (u t) (Φ.symm x)
        (hut.mdifferentiable (by simp) (Φ (Φ.symm x)))
      rw [hcomp_eq, Φ.apply_symm_apply] at hpull
      exact hpull.symm

/-- **Unconditional proof of Bamler's Lemma 2.7 (`BamEntropyLem2_7Statement`)** via
global smooth forward-heat existence (`forwardHeatSmoothExists`) and
`bamEntropy_lem2_7_of_forwardHeatExists`. -/
theorem bamEntropy_lem2_7_proved [ConnectedSpace M] :
    BamEntropyLem2_7Statement (E := E) (H := H) (I := I) (M := M) :=
  bamEntropy_lem2_7_of_forwardHeatExists (I := I) (forwardHeatSmoothExists (I := I))

end FixedManifold

end GenericTypeI.PendingPreview
