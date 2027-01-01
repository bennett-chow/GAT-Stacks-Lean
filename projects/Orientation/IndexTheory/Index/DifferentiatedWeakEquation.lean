import IndexTheory.Index.FirstOrderWeakPartials
import IndexTheory.Index.MatrixWeakDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Swapping first weak partials against actual differentiated matrix tests.
Only the smooth test is differentiated twice; no second weak derivative of
the original L2 value is assumed or constructed. -/

noncomputable section
namespace IndexTheory.Index.MatrixPartialSwap
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal

variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Two supplied first weak partials of the same actual L2 value satisfy
the mixed matrix-test swap, by integration by parts and symmetry of the
actual smooth matrix test's Hessian. -/
theorem integral_partial_matrix_weak_swap
    (i l : Fin d) (U Gi Gl : Lp V 2 (volume : Measure E))
    (hwi : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Gi x)) (fun x => L (U x)) Set.univ)
    (hwl : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Gl x)) (fun x => L (U x)) Set.univ)
    {K : E → V →L[ℝ] W} (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) :
    (∫ x, (fderiv ℝ K x (EuclideanSpace.single l 1)) (Gi x)) =
      ∫ x, (fderiv ℝ K x (EuclideanSpace.single i 1)) (Gl x) := by
  have hdK : ContDiff ℝ ∞ (fderiv ℝ K) := hK.fderiv_right (by simp)
  have heval (x v w : E) :
      fderiv ℝ (fun y => fderiv ℝ K y v) x w = fderiv ℝ (fderiv ℝ K) x w v := by
    let A : (E →L[ℝ] (V →L[ℝ] W)) →L[ℝ] (V →L[ℝ] W) :=
      ContinuousLinearMap.apply ℝ (V →L[ℝ] W) v
    have h := (A.hasFDerivAt.comp x
      (hdK.differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun T : E →L[ℝ] (V →L[ℝ] W) => T w) h
  have hswap (x : E) :
      fderiv ℝ (fun y => fderiv ℝ K y (EuclideanSpace.single l 1)) x
          (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y => fderiv ℝ K y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single l 1) := by
    rw [heval, heval]
    exact (hK.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  rw [MatrixWeakDerivative.integral_matrix_weak_partial i U Gi hwi
    (hdK.clm_apply contDiff_const) (hc.fderiv_apply ℝ (EuclideanSpace.single l 1)),
    MatrixWeakDerivative.integral_matrix_weak_partial l U Gl hwl
      (hdK.clm_apply contDiff_const) (hc.fderiv_apply ℝ (EuclideanSpace.single i 1))]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => congrArg (fun T : V →L[ℝ] W => T (U x)) (hswap x)

end IndexTheory.Index.MatrixPartialSwap

namespace IndexTheory.Index.DifferentiatedWeakEquation
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open MatrixWeakDerivative FirstOrderWeakPartials FirstOrderGraphMollification
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- The entire differentiated right-hand side belongs to the original
ordinary L2 space, with coefficient bounds derived from compact support. -/
theorem memLp_differentiated_rhs
    (l : Fin d) (U : Lp V 2 (volume : Measure E))
    (Uj : Fin d → Lp V 2 (volume : Measure E)) (Fl : Lp W 2 (volume : Measure E))
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hac : ∀ j, HasCompactSupport (a j))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    MemLp (fun x => Fl x - (∑ j, (fderiv ℝ (a j) x (dirs l)) (Uj j x)) -
      (fderiv ℝ b x (dirs l)) (U x)) 2 volume := by
  exact ((Lp.memLp Fl).sub (memLp_finsetSum Finset.univ (fun j _ =>
    memLp_compact_coefficient_apply
      (((ha j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hac j).fderiv_apply ℝ (dirs l)) (Lp.memLp (Uj j))))).sub
        (memLp_compact_coefficient_apply
          ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hbc.fderiv_apply ℝ (dirs l)) (Lp.memLp U))

/-- Differentiating the actual first-order weak equation uses only the GIVEN
first weak partials. Mixed derivatives commute only on smooth matrix tests. -/
theorem weakEquation_differentiated
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (l : Fin d) (U : Lp V 2 (volume : Measure E))
    (Uj : Fin d → Lp V 2 (volume : Measure E))
    (F Fl : Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Fl x)) (fun x => L (F x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hac : ∀ j, HasCompactSupport (a j))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F) :
    WeakEquation volume a b dirs (Uj l)
      (fun x => Fl x - (∑ j, (fderiv ℝ (a j) x (dirs l)) (Uj j x)) -
        (fderiv ℝ b x (dirs l)) (U x)) := by
  have hFe := ae_eq_first_partials_of_weakEquation U Uj hU ha hac hb.continuous hbc
    ((Lp.memLp F).locallyIntegrable (by norm_num)) hw
  intro φ hφ hc
  have hdφ (j : Fin d) : Continuous (fun x => fderiv ℝ φ x (dirs j)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφc (j : Fin d) : HasCompactSupport (fun x => fderiv ℝ φ x (dirs j)) :=
    hc.fderiv_apply ℝ (dirs j)
  have hi (i j k : Fin d) :
      Integrable (fun x => fderiv ℝ φ x (dirs i) • a j x (Uj k x)) volume :=
    integrable_scalar_coefficient volume (hdφ i) (hdφc i) (ha j).continuous (Lp.memLp (Uj k))
  have hiD (i j k : Fin d) :
      Integrable (fun x => φ x • (fderiv ℝ (a j) x (dirs i)) (Uj k x)) volume :=
    integrable_scalar_coefficient volume hφ.continuous hc
      (((ha j).continuous_fderiv (by simp)).clm_apply continuous_const) (Lp.memLp (Uj k))
  have hswap (j : Fin d) :
      (∫ x, fderiv ℝ φ x (dirs l) • a j x (Uj j x)) +
          (∫ x, φ x • (fderiv ℝ (a j) x (dirs l)) (Uj j x)) =
        (∫ x, fderiv ℝ φ x (dirs j) • a j x (Uj l x)) +
          (∫ x, φ x • (fderiv ℝ (a j) x (dirs j)) (Uj l x)) := by
    have hs := MatrixPartialSwap.integral_partial_matrix_weak_swap j l U (Uj j) (Uj l)
      (hU j) (hU l) (hφ.smul (ha j)) hc.smul_right
    have hd (i : Fin d) (x : E) : fderiv ℝ (fun y => φ y • a j y) x (dirs i) =
        fderiv ℝ φ x (dirs i) • a j x + φ x • fderiv ℝ (a j) x (dirs i) := by
      rw [fderiv_fun_smul (hφ.differentiable (by simp) x) ((ha j).differentiable (by simp) x)]
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, add_comm]
    change (∫ x, (fderiv ℝ (fun y => φ y • a j y) x (dirs l)) (Uj j x)) =
      ∫ x, (fderiv ℝ (fun y => φ y • a j y) x (dirs j)) (Uj l x) at hs
    simp_rw [hd, _root_.add_apply, _root_.smul_apply] at hs
    rwa [integral_add (hi l j j) (hiD l j j),
      integral_add (hi j j l) (hiD j j l)] at hs
  have hsums := congrArg (fun f : Fin d → W => ∑ j, f j) (funext hswap)
  simp only [Finset.sum_add_distrib] at hsums
  have hFl : (∫ x, φ x • Fl x) = -(∫ x, fderiv ℝ φ x (dirs l) • F x) := by
    have h := integral_coefficient_weak_partial l F Fl hF
      (a := fun _ => ContinuousLinearMap.id ℝ W) contDiff_const hφ hc
    simpa only [ContinuousLinearMap.id_apply, fderiv_const_apply,
      _root_.zero_apply, smul_zero, integral_zero, sub_zero] using h
  have hbU : Integrable (fun x => fderiv ℝ φ x (dirs l) • b x (U x)) volume :=
    integrable_scalar_coefficient volume (hdφ l) (hdφc l) hb.continuous (Lp.memLp U)
  have hbdU : Integrable (fun x => φ x • (fderiv ℝ b x (dirs l)) (U x)) volume :=
    integrable_scalar_coefficient volume hφ.continuous hc
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const) (Lp.memLp U)
  have hbweak := integral_coefficient_weak_partial l U (Uj l) (hU l) hb hφ hc
  have hFi : (∫ x, fderiv ℝ φ x (dirs l) • F x) =
      (∑ j, ∫ x, fderiv ℝ φ x (dirs l) • a j x (Uj j x)) +
        ∫ x, fderiv ℝ φ x (dirs l) • b x (U x) := by
    rw [integral_congr_ae (hFe.mono (fun x hx => congrArg (fun z => fderiv ℝ φ x (dirs l) • z) hx))]
    simp_rw [smul_add, Finset.smul_sum]
    rw [integral_add (integrable_finsetSum Finset.univ (fun j _ => hi l j j)) hbU,
      integral_finsetSum Finset.univ (fun j _ => hi l j j)]
  have hFlI : Integrable (fun x => φ x • Fl x) volume :=
    ((Lp.memLp Fl).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hc
  have hmainI : Integrable (fun x => φ x • Fl x -
      ∑ j, φ x • (fderiv ℝ (a j) x (dirs l)) (Uj j x)) volume :=
    hFlI.sub (integrable_finsetSum Finset.univ (fun j _ => hiD l j j))
  simp_rw [smul_sub, Finset.smul_sum]
  rw [integral_sub hmainI hbdU,
    integral_sub hFlI (integrable_finsetSum Finset.univ (fun j _ => hiD l j j)),
    integral_finsetSum Finset.univ (fun j _ => hiD l j j), hFl, hFi]
  rw [hbweak]
  convert congrArg (fun z : W => -z -
    (∫ x, fderiv ℝ φ x (dirs l) • b x (U x)) -
    (∫ x, φ x • (fderiv ℝ b x (dirs l)) (U x))) hsums using 1 <;> abel

/-- The differentiated source is packaged in the SAME ordinary Lp carrier,
and its representative satisfies the actual first-order weak equation. -/
theorem exists_Lp_differentiated_rhs
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (l : Fin d) (U : Lp V 2 (volume : Measure E))
    (Uj : Fin d → Lp V 2 (volume : Measure E))
    (F Fl : Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Fl x)) (fun x => L (F x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hac : ∀ j, HasCompactSupport (a j))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F) :
    ∃ G : Lp W 2 (volume : Measure E),
      (⇑G =ᵐ[volume] fun x => Fl x - (∑ j, (fderiv ℝ (a j) x (dirs l)) (Uj j x)) -
        (fderiv ℝ b x (dirs l)) (U x)) ∧
      WeakEquation volume a b dirs (Uj l) G := by
  let g : E → W := fun x => Fl x - (∑ j, (fderiv ℝ (a j) x (dirs l)) (Uj j x)) -
    (fderiv ℝ b x (dirs l)) (U x)
  have hg : MemLp g 2 volume := memLp_differentiated_rhs l U Uj Fl ha hac hb hbc
  refine ⟨hg.toLp g, hg.coeFn_toLp, ?_⟩
  intro φ hφ hc
  rw [integral_congr_ae (hg.coeFn_toLp.mono (fun x hx => congrArg (fun z => φ x • z) hx))]
  exact weakEquation_differentiated l U Uj F Fl hU hF ha hac hb hbc hw φ hφ hc

end IndexTheory.Index.DifferentiatedWeakEquation
