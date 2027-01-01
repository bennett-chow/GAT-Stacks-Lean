import Continuation.DiracH2GraphMollifier.H2GraphMollifier
import Continuation.DiracH1CutoffJets.Analysis.VectorWeakDerivative
import Continuation.DiracWeakCutoff.FirstJetExpression
import Continuation.DiracLocalGraph.EuclideanKernel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A concrete, nonzero, variable-principal-coefficient consumer. Every weak
jet and the weak PDE below are constructed from smooth compactly supported
functions on the actual one-dimensional Euclidean volume space. -/
noncomputable section
namespace Smoothability.DiracH2GraphMollifier.NonzeroScalarConsumer
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open IndexTheory.Index
local notation "Dfirst" => IndexTheory.Index.FirstOrderGraphMollification.firstOrder
local notation "L2mollify" => IndexTheory.Index.L2ApproximateIdentity.mollify

private abbrev E := EuclideanSpace ℝ (Fin 1)
private abbrev ScalarL2 := Lp ℝ 2 (volume : Measure E)
private def dirs (i : Fin 1) : E := EuclideanSpace.single i 1
private def ell : E →L[ℝ] ℝ := EuclideanSpace.proj 0
private def beta : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
private def u (x : E) : ℝ := beta x * (1 + ell x) ^ 2
private def c (x : E) : ℝ := beta x * (1 + ell x)
private def a (_i : Fin 1) (x : E) : ℝ →L[ℝ] ℝ :=
  c x • ContinuousLinearMap.id ℝ ℝ
private def b (_x : E) : ℝ →L[ℝ] ℝ := 0
private def partialFn (v : E → ℝ) (i : Fin 1) (x : E) : ℝ :=
  fderiv ℝ v x (dirs i)
private def f : E → ℝ := Dfirst a b dirs u

private theorem partial_smooth {v : E → ℝ} (hv : ContDiff ℝ ∞ v) (i : Fin 1) :
    ContDiff ℝ ∞ (partialFn v i) :=
  (hv.fderiv_right (by simp)).clm_apply contDiff_const

private theorem partial_compact {v : E → ℝ} (hv : HasCompactSupport v) (i : Fin 1) :
    HasCompactSupport (partialFn v i) := hv.fderiv_apply ℝ (dirs i)

private theorem smoothCompact_memLp {v : E → ℝ}
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) : MemLp v 2 volume :=
  hv.continuous.memLp_of_hasCompactSupport hc

private def smoothLp (v : E → ℝ) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : ScalarL2 := (smoothCompact_memLp hv hc).toLp v

private def firstLp (v : E → ℝ) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (i : Fin 1) : ScalarL2 :=
  smoothLp (partialFn v i) (partial_smooth hv i) (partial_compact hc i)

private def secondLp (v : E → ℝ) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (i j : Fin 1) : ScalarL2 :=
  firstLp (partialFn v i) (partial_smooth hv i) (partial_compact hc i) j

-- The constant sequence constructs genuine scalarized weak partials of the
-- actual Lp representatives, including their a.e. representative choices.
private theorem smoothLp_weak_partial (v : E → ℝ) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (i : Fin 1) :
    ∀ L : ℝ →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (firstLp v hv hc i x))
      (fun x => L (smoothLp v hv hc x)) Set.univ := by
  exact VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume
    (u := fun _ : ℕ => v) i (fun _ => hv.of_le (by simp))
    (fun _ => smoothCompact_memLp hv hc)
    (fun _ => smoothCompact_memLp (partial_smooth hv i) (partial_compact hc i))
    tendsto_const_nhds tendsto_const_nhds

private theorem u_smooth : ContDiff ℝ ∞ u :=
  beta.contDiff.mul ((contDiff_const.add ell.contDiff).pow 2)
private theorem u_compact : HasCompactSupport u := beta.hasCompactSupport.mul_right
private theorem c_smooth : ContDiff ℝ ∞ c :=
  beta.contDiff.mul (contDiff_const.add ell.contDiff)
private theorem c_compact : HasCompactSupport c := beta.hasCompactSupport.mul_right
private theorem a_smooth (i : Fin 1) : ContDiff ℝ ∞ (a i) :=
  c_smooth.smul contDiff_const
private theorem a_compact (i : Fin 1) : HasCompactSupport (a i) :=
  c_compact.smul_right
private theorem b_smooth : ContDiff ℝ ∞ b := contDiff_const
private theorem b_compact : HasCompactSupport b := by
  exact HasCompactSupport.zero

private theorem f_eq : f = fun x => c x * partialFn u 0 x := by
  funext x
  simp [f, IndexTheory.Index.FirstOrderGraphMollification.firstOrder, a, b, partialFn]

private theorem f_smooth : ContDiff ℝ ∞ f := by
  rw [f_eq]
  exact c_smooth.mul (partial_smooth u_smooth 0)
private theorem f_compact : HasCompactSupport f := by
  rw [f_eq]
  exact c_compact.mul_right

private def U : ScalarL2 := smoothLp u u_smooth u_compact
private def Uj : Fin 1 → ScalarL2 := firstLp u u_smooth u_compact
private def Urr : Fin 1 → Fin 1 → ScalarL2 := secondLp u u_smooth u_compact
private def F : ScalarL2 := smoothLp f f_smooth f_compact
private def Fj : Fin 1 → ScalarL2 := firstLp f f_smooth f_compact
private def Frr : Fin 1 → Fin 1 → ScalarL2 := secondLp f f_smooth f_compact

private theorem hU (i : Fin 1) : ∀ L : ℝ →L[ℝ] ℝ,
    DeGiorgi.HasWeakPartialDeriv i (fun x => L (Uj i x)) (fun x => L (U x)) Set.univ :=
  smoothLp_weak_partial u u_smooth u_compact i
private theorem hUU (i j : Fin 1) : ∀ L : ℝ →L[ℝ] ℝ,
    DeGiorgi.HasWeakPartialDeriv j (fun x => L (Urr i j x))
      (fun x => L (Uj i x)) Set.univ :=
  smoothLp_weak_partial (partialFn u i) (partial_smooth u_smooth i)
    (partial_compact u_compact i) j
private theorem hF (i : Fin 1) : ∀ L : ℝ →L[ℝ] ℝ,
    DeGiorgi.HasWeakPartialDeriv i (fun x => L (Fj i x)) (fun x => L (F x)) Set.univ :=
  smoothLp_weak_partial f f_smooth f_compact i
private theorem hFF (i j : Fin 1) : ∀ L : ℝ →L[ℝ] ℝ,
    DeGiorgi.HasWeakPartialDeriv j (fun x => L (Frr i j x))
      (fun x => L (Fj i x)) Set.univ :=
  smoothLp_weak_partial (partialFn f i) (partial_smooth f_smooth i)
    (partial_compact f_compact i) j

-- The firstJetLp expression equals the class of the actual Dfirst image;
-- the alternate MemLp proof disappears by proof irrelevance.
private theorem actual_weak_equation :
    IndexTheory.Index.FirstOrderGraphMollification.WeakEquation volume a b dirs U F := by
  have he : DiracWeakCutoff.firstJetLp a (fun i => (a_smooth i).continuous)
      a_compact b b_smooth.continuous b_compact U Uj = F := by
    exact DiracWeakCutoff.firstJetLp_toLp a (fun i => (a_smooth i).continuous)
      a_compact b b_smooth.continuous b_compact
      (smoothCompact_memLp u_smooth u_compact)
      (fun i => smoothCompact_memLp (partial_smooth u_smooth i)
        (partial_compact u_compact i))
  rw [← he]
  exact DiracWeakCutoff.firstJetLp_weakEquation a (fun i => (a_smooth i).continuous)
    a_compact b b_smooth.continuous b_compact a_smooth U Uj hU

private theorem beta_zero : beta (0 : E) = 1 :=
  beta.one_of_mem_closedBall (by simp [beta])
private theorem u_zero : u (0 : E) = 1 := by simp [u, beta_zero]
private theorem c_zero : c (0 : E) = 1 := by simp [c, beta_zero]

private theorem u_eq_polynomial : u =ᶠ[𝓝 (0 : E)] fun x => (1 + ell x) ^ 2 := by
  filter_upwards [beta.eventuallyEq_one] with x hx
  simp only [u, hx, Pi.one_apply, one_mul]

private theorem c_eq_affine : c =ᶠ[𝓝 (0 : E)] fun x => 1 + ell x := by
  filter_upwards [beta.eventuallyEq_one] with x hx
  simp only [c, hx, Pi.one_apply, one_mul]

private theorem u_partial_zero : partialFn u 0 (0 : E) = 2 := by
  have hp := ((ell.hasFDerivAt (x := (0 : E))).const_add 1).pow 2
  have hu := hp.congr_of_eventuallyEq u_eq_polynomial
  change (fderiv ℝ u 0) (dirs 0) = 2
  rw [hu.fderiv]
  simp [dirs, ell]

-- This certifies variation of the PRINCIPAL coefficient itself.
private theorem principal_partial_zero :
    (fderiv ℝ (a 0) (0 : E) (dirs 0)) (1 : ℝ) = 1 := by
  have hc := ((ell.hasFDerivAt (x := (0 : E))).const_add 1).congr_of_eventuallyEq
    c_eq_affine
  have ha : HasFDerivAt (a 0) (ell.smulRight (ContinuousLinearMap.id ℝ ℝ)) 0 :=
    hc.smul_const (ContinuousLinearMap.id ℝ ℝ)
  rw [ha.fderiv]
  simp [dirs, ell]

private theorem f_zero : f (0 : E) = 2 := by
  rw [f_eq]
  simp only [c_zero, u_partial_zero, one_mul]

-- An isolated nonzero point would not suffice: continuity plus full-support
-- Euclidean volume upgrades a.e. equality to pointwise equality here.
private theorem smoothLp_ne_zero {v : E → ℝ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (h0 : v 0 ≠ 0) : smoothLp v hv hc ≠ 0 := by
  intro hz
  have ha : v =ᵐ[volume] (0 : E → ℝ) := by
    have hrep := (smoothCompact_memLp hv hc).coeFn_toLp
    change smoothLp v hv hc =ᵐ[volume] v at hrep
    rw [hz] at hrep
    exact hrep.symm.trans (Lp.coeFn_zero ℝ 2 (volume : Measure E))
  have he : v = (0 : E → ℝ) := MeasureTheory.Measure.eq_of_ae_eq ha hv.continuous continuous_const
  exact h0 (congrFun he 0)

private theorem U_ne_zero : U ≠ 0 :=
  smoothLp_ne_zero u_smooth u_compact (by rw [u_zero]; norm_num)
private theorem F_ne_zero : F ≠ 0 :=
  smoothLp_ne_zero f_smooth f_compact (by rw [f_zero]; norm_num)

-- Literal output-second-derivative limits are retained, alongside the other
-- five families, for ONE original canonical mollifier and the actual output.
private def SixLimits (ρ : E → ℝ) : Prop :=
  Tendsto (fun ε : ℝ => eLpNorm (L2mollify volume ρ ε U - ⇑U) 2 volume)
    (𝓝[>] 0) (𝓝 0) ∧
  (∀ i, Tendsto (fun ε : ℝ => eLpNorm
    ((fun x => fderiv ℝ (L2mollify volume ρ ε U) x (dirs i)) - ⇑(Uj i)) 2 volume)
    (𝓝[>] 0) (𝓝 0)) ∧
  (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
    ((fun x => fderiv ℝ (fun y => fderiv ℝ (L2mollify volume ρ ε U) y (dirs i))
      x (dirs j)) - ⇑(Urr i j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
  Tendsto (fun ε : ℝ => eLpNorm (Dfirst a b dirs (L2mollify volume ρ ε U) - ⇑F) 2 volume)
    (𝓝[>] 0) (𝓝 0) ∧
  (∀ i, Tendsto (fun ε : ℝ => eLpNorm
    ((fun x => fderiv ℝ (Dfirst a b dirs (L2mollify volume ρ ε U)) x (dirs i)) - ⇑(Fj i))
      2 volume) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
    ((fun x => fderiv ℝ (fun y => fderiv ℝ
      (Dfirst a b dirs (L2mollify volume ρ ε U)) y (dirs i)) x (dirs j)) - ⇑(Frr i j))
    2 volume) (𝓝[>] 0) (𝓝 0))

private theorem all_six_limits {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) : SixLimits ρ :=
  IndexTheory.Index.H2GraphMollifier.tendsto_h2_graph_mollify U Uj Urr F Fj Frr
    hU hUU hF hFF a_smooth a_compact b_smooth b_compact actual_weak_equation hρ hc hn hm

example : ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
    tsupport ρ ⊆ Metric.ball 0 1 ∧ (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x = 1) ∧
    U ≠ 0 ∧ F ≠ 0 ∧
    (fderiv ℝ (a 0) (0 : E) (dirs 0)) (1 : ℝ) = 1 ∧ SixLimits ρ := by
  obtain ⟨ρ, hρ, hc, hs, hn, hm⟩ := DiracLocalGraph.exists_euclidean_unit_mollifier 1
  exact ⟨ρ, hρ, hc, hs, hn, hm, U_ne_zero, F_ne_zero, principal_partial_zero,
    all_six_limits hρ hc hn hm⟩

end Smoothability.DiracH2GraphMollifier.NonzeroScalarConsumer
