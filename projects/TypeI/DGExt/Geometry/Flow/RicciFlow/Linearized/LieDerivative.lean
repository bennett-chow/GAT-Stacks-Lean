/-
Copyright (c) 2026 GenericTypeI project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Weitzenbock
public import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
public import DifferentialGeometry.Geometry.Operator.LichnerowiczLaplacian
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Comparison
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# The parabolic Lichnerowicz equation for Lie derivatives along Ricci flow

This file formalises the core geometric PDE identities of Simon Brendle,
*Ancient solutions to the Ricci flow in dimension 3*, Acta Math. 225 (2020), §5
(`sources/B/src-1811.02559v3/main.tex`, lines 1316--1391), as used in Step 4 of
`prop:proper-early-seed` in `paper/generic-type-i.tex`.

The file provides:

* Brendle's component formula for the Lichnerowicz Laplacian
  (`brendleLichnerowiczLaplacian`) and its comparison with DGprod's
  `DifferentialGeometry.Geometry.Lichnerowicz.lichnerowiczLaplacian`, including the
  curvature sign convention (`lichnerowiczLaplacian_eq_brendle`);
* the Lie derivative `h = L_V g` (`brendleH`) with Cartan's formula
  (`brendleH_apply`), and Brendle's `Z = div h - (1/2) ∇(tr h)` (`brendleZForm`);
* the Bochner identity `Δ(|V|^2) = 2 <ΔV, V> + 2 |DV|^2` for an arbitrary smooth
  vector field (`laplacian_inner_self_eq_two_inner_connLaplacian_add_two_frobenius`);
* Brendle, Proposition 5.3: the squared evolution identity
  `∂_t |V|^2 = Δ|V|^2 - 2 |DV|^2 + 2 <V, Q>` along a Ricci flow
  (`evolution_normSq`), the sharp Kato inequality (`kato_inner_self`,
  `kato_normAt`), the pointwise norm inequality
  `∂_t |V| ≤ Δ|V| + |Q|` on `{V ≠ 0}` with the `Q` term (`evolution_normAt_le`),
  its parabolic maximum-principle consequence `|V(t)| ≤ C` on a closed manifold
  (`normSq_le_initial`, `normAt_le_initial`), and the `L^∞` form with the initial
  supremum, including arbitrary starting time `t₀` (`normAt_le_initial_linfty`,
  `..._from`).
* the concrete curvature-sign instantiation for the project paper's convention
  `g^{kl} R_{ikjl} = Ric_{ij}` (`paperRiemannComp_trace`,
  `lichnerowiczLaplacian_eq_paper`).

The two deeper identities of Brendle, Proposition 5.1 (the formula for `Z` as
`ΔV + Ric^♯(V)` and the formula for `L_V Ric`), together with Corollary 5.2, are not
proved in this file; see `the project notes` for the precise remaining statements and the
DGprod ingredients that are available for them.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace RicciFlow
namespace Linearized

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Lichnerowicz
open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow.Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]

/-! ## Component form of the Lichnerowicz Laplacian -/

/-- Brendle's component formula for the Lichnerowicz Laplacian,
`Δ_L h_{ik} = Δ h_{ik} + 2 R_{ijkl} h^{jl} - Ric_i^l h_{kl} - Ric_k^l h_{il}`
(source `sources/B/src-1811.02559v3/main.tex`, line 1321).  The index conventions are
those of the source: `RmB i j k l` is Brendle's `R_{ijkl}`, and `gInv`, `ricci`, `h`,
`hRaised`, `roughLap` are the inverse metric, Ricci tensor, `h`, `h` with both indices
raised, and the rough Laplacian of `h`, respectively. -/
def brendleLichnerowiczLaplacian {Idx : Type*} [Fintype Idx]
    (RmB : Idx → Idx → Idx → Idx → ℝ) (gInv ricci h hRaised : Idx → Idx → ℝ)
    (roughLap : Idx → Idx → ℝ) (i k : Idx) : ℝ :=
  roughLap i k + 2 * (∑ j : Idx, ∑ l : Idx, RmB i j k l * hRaised j l) -
    (∑ l : Idx, (∑ a : Idx, gInv l a * ricci i a) * h k l) -
      (∑ l : Idx, (∑ a : Idx, gInv l a * ricci k a) * h i l)

/-- DGprod's `lichnerowiczLaplacian` is Brendle's formula when the curvature component
arrays are related by `RmDG i j k l = - RmB i j k l`, i.e. when the two conventions
differ by the sign on the first pair of indices (with the remaining index order fixed).
This is the sign convention recorded in the packet; it is instantiated concretely for
DGprod's `rm04Comp = g(e_l, riemannOp e_i e_j e_k)` and the project paper's convention
`g^{kl} R_{ikjl} = Ric_{ij}` by `paperRiemannComp_trace` and
`lichnerowiczLaplacian_eq_paper` below. -/
theorem lichnerowiczLaplacian_eq_brendle
    {Idx : Type*} [Fintype Idx]
    (RmDG RmB : Idx → Idx → Idx → Idx → ℝ)
    (gInv ricci h hRaised : Idx → Idx → ℝ) (roughLap : Idx → Idx → ℝ)
    (hRm : ∀ i j k l : Idx, RmDG i j k l = - RmB i j k l)
    (hSymm : ∀ a b : Idx, h a b = h b a) (i k : Idx) :
    brendleLichnerowiczLaplacian RmB gInv ricci h hRaised roughLap i k =
      lichnerowiczLaplacian RmDG gInv ricci h hRaised roughLap i k := by
  classical
  unfold brendleLichnerowiczLaplacian lichnerowiczLaplacian curvatureContraction
    ricciCompositionLeft ricciCompositionRight tensorOneUp
  have hRm' : ∀ j l : Idx, RmB i j k l = - RmDG i j k l := by
    intro j l
    have h := hRm i j k l
    linarith
  have hsum : ∀ j : Idx, (∑ l : Idx, RmB i j k l * hRaised j l) =
      - (∑ l : Idx, RmDG i j k l * hRaised j l) := by
    intro j
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun l _ => by rw [hRm' j l]; ring)
  simp_rw [hsum]
  simp_rw [Finset.sum_neg_distrib]
  have hA : (∑ l : Idx, (∑ a : Idx, gInv l a * ricci i a) * h k l) =
      ∑ l : Idx, (∑ a : Idx, gInv l a * ricci i a) * h l k :=
    Finset.sum_congr rfl (fun l _ => by rw [hSymm k l])
  have hB : (∑ l : Idx, (∑ a : Idx, gInv l a * ricci k a) * h i l) =
      ∑ l : Idx, (∑ a : Idx, gInv l a * ricci k a) * h l i :=
    Finset.sum_congr rfl (fun l _ => by rw [hSymm i l])
  rw [hA, hB]
  ring

/-- The same comparison with the opposite orientation of the sign hypothesis. -/
theorem lichnerowiczLaplacian_eq_brendle_of_Rm_eq_neg
    {Idx : Type*} [Fintype Idx]
    (RmDG RmB : Idx → Idx → Idx → Idx → ℝ)
    (gInv ricci h hRaised : Idx → Idx → ℝ) (roughLap : Idx → Idx → ℝ)
    (hRm : ∀ i j k l : Idx, RmB i j k l = - RmDG i j k l)
    (hSymm : ∀ a b : Idx, h a b = h b a) (i k : Idx) :
    brendleLichnerowiczLaplacian RmB gInv ricci h hRaised roughLap i k =
      lichnerowiczLaplacian RmDG gInv ricci h hRaised roughLap i k :=
  lichnerowiczLaplacian_eq_brendle RmDG RmB gInv ricci h hRaised roughLap
    (fun i j k l => by rw [hRm i j k l]; ring) hSymm i k


/-- Consistency check for the curvature sign convention: in an orthonormal frame,
under the trace relation `Ric_{ij} = -∑_k Rm i k j k`, the Lichnerowicz Laplacian of
the metric itself vanishes, `Δ_L g = 0`.  This is the component form of the fact that
the scaling direction lies in the kernel of the linearized Ricci operator
(`D Ric(g) = 0`).  The concrete DGprod instantiation of the trace relation with
`rm04Comp` and the project paper's convention `g^{kl} R_{ikjl} = Ric_{ij}` is
`paperRiemannComp_trace` below. -/
theorem lichnerowiczLaplacian_metric_eq_zero
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (Rm : Idx → Idx → Idx → Idx → ℝ) (ricci : Idx → Idx → ℝ)
    (hRic : ∀ i j : Idx, ricci i j = - ∑ k : Idx, Rm i k j k)
    (hRicSymm : ∀ i j : Idx, ricci i j = ricci j i) (i j : Idx) :
    lichnerowiczLaplacian Rm (fun a b => if a = b then (1 : ℝ) else 0) ricci
      (fun a b => if a = b then (1 : ℝ) else 0)
      (fun a b => if a = b then (1 : ℝ) else 0) (fun _ _ => 0) i j = 0 := by
  classical
  have hinner : ∀ a b : Idx,
      (∑ x : Idx, (if b = x then (1 : ℝ) else 0) * ricci a x) = ricci a b := by
    intro a b
    rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy
      have hby : ¬ b = y := fun h => hy h.symm
      simp [hby]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  have houter : ∀ a b : Idx,
      (∑ x : Idx, ricci a x * (if x = b then (1 : ℝ) else 0)) = ricci a b := by
    intro a b
    rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy
      simp [hy]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  have hRm : ∀ a b : Idx,
      (∑ x : Idx, ∑ y : Idx, Rm a x b y * (if x = y then (1 : ℝ) else 0)) =
        ∑ x : Idx, Rm a x b x := by
    intro a b
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  unfold lichnerowiczLaplacian curvatureContraction ricciCompositionLeft
    ricciCompositionRight tensorOneUp
  simp only [zero_sub]
  rw [hRm i j]
  have hRic' : (∑ x : Idx, Rm i x j x) = - ricci i j := by
    rw [hRic i j]
    ring
  rw [hRic']
  simp only [hinner, houter]
  rw [hRicSymm i j]
  ring

/-! ## The Lie derivative of the metric and Brendle's `Z` -/

/-- Brendle's `h := L_V g` (source line 1326), realised as DGprod's
`lieDerivMetric`; the Cartan formula below identifies it with `D_i V_j + D_j V_i`. -/
abbrev brendleH (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    pointwiseBilin (M := M) I :=
  lieDerivMetric (I := I) g V

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
/-- Cartan's formula in the form used by Brendle: `h_{ij} = D_i V_j + D_j V_i`. -/
theorem brendleH_apply (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (v w : TangentSpace I x) :
    brendleH (I := I) g V x v w =
      g.inner x ((leviCivitaConnection (I := I) g) (V : ∀ b : M, TangentSpace I b) x v) w +
        g.inner x v ((leviCivitaConnection (I := I) g)
          (V : ∀ b : M, TangentSpace I b) x w) :=
  cartan_formula_for_lie_deriv_metric (I := I) g V x v w

/-- Brendle's `Z := div h - (1/2) ∇(tr h)` (source line 1326), for a symmetric
`(0,2)`-tensor `h`, as a `(0,1)`-tensor.  The divergence is DGprod's
`covDiv0SField`, the trace is `metricTraceFirstTwoField`, and `∇` is `covStep`. -/
def brendleZForm (g : SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 :=
  covDiv0SField (I := I) g h -
    (1 / 2 : ℝ) • covStep (I := I) g 0 (metricTraceFirstTwoField (I := I) (M := M) g h)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [I.Boundaryless] in
/-- Evaluation of `brendleZForm` on a tangent vector, unwinding the definitions. -/
theorem brendleZForm_apply (g : SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) (x : M) (Y : TangentSpace I x) :
    brendleZForm (I := I) g h x (fun _ : Fin 1 => Y) =
      covDiv0SField (I := I) g h x (fun _ : Fin 1 => Y) -
        (1 / 2 : ℝ) * (covStep (I := I) g 0
          (metricTraceFirstTwoField (I := I) (M := M) g h) x) (fun _ : Fin 1 => Y) := by
  unfold brendleZForm
  rw [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul]

/-! ## The Bochner identity for an arbitrary smooth vector field -/

omit [SigmaCompactSpace M] in
/-- The pointwise Bochner identity
`Δ(|V|^2) = 2 <ΔV, V> + 2 |DV|^2` for an arbitrary smooth vector field `V`, where
`Δ` is the Laplace--Beltrami operator, `ΔV` is the connection Laplacian
`connLaplacianVector` and `|DV|^2` is `frobeniusSqGradVector`.  This is the general
form of DGprod's `leibnizTraceIdentity_holds`, which is stated there for gradient
fields only; the proof below uses `abstractHessian_innerSelf_apply` for a general `V`
and the same orthonormal-frame trace as in DGprod. -/
theorem laplacian_inner_self_eq_two_inner_connLaplacian_add_two_frobenius
    (g : SmoothRiemannianMetric I M)
    {V : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V))
    (hgVV : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun b : M => g.inner b (V b) (V b))) (x : M) :
    ΔG (I := I) g ⟨_, hgVV⟩ x =
      2 * g.inner x (connLaplacianVector (I := I) g V x) (V x) +
        2 * frobeniusSqGradVector (I := I) g V x := by
  classical
  rw [← sum_abstractHessian_smoothOrthoFrame_eq_laplacian (I := I) g hgVV x]
  rw [show ∑ i : Fin (Module.finrank ℝ E),
        abstractHessian (I := I) g
          (fun b : M => g.inner b (V b) (V b)) x
          (smoothOrthoFrame (I := I) g x i x)
          (smoothOrthoFrame (I := I) g x i x) =
      ∑ i : Fin (Module.finrank ℝ E),
        (2 * (g.inner x ((leviCivitaConnection (I := I) g).toFun
                (covApply (leviCivitaConnection (I := I) g)
                  (smoothOrthoFrame (I := I) g x i) V) x
                  (smoothOrthoFrame (I := I) g x i x)) (V x) -
              g.inner x ((leviCivitaConnection (I := I) g).toFun V x
                ((leviCivitaConnection (I := I) g).toFun
                  (smoothOrthoFrame (I := I) g x i) x
                  (smoothOrthoFrame (I := I) g x i x))) (V x)) +
          2 * g.inner x
            ((leviCivitaConnection (I := I) g).toFun V x
              (smoothOrthoFrame (I := I) g x i x))
            ((leviCivitaConnection (I := I) g).toFun V x
              (smoothOrthoFrame (I := I) g x i x))) from by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact abstractHessian_innerSelf_apply (I := I) g hV
      (smoothOrthoFrame_smooth (I := I) g x i) hgVV x]
  rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h_frob : ∑ i : Fin (Module.finrank ℝ E),
        g.inner x
            ((leviCivitaConnection (I := I) g).toFun V x
              (smoothOrthoFrame (I := I) g x i x))
            ((leviCivitaConnection (I := I) g).toFun V x
              (smoothOrthoFrame (I := I) g x i x)) =
      frobeniusSqGradVector (I := I) g V x := rfl
  rw [h_frob]
  have h_LCV : ∑ i : Fin (Module.finrank ℝ E),
        (g.inner x ((leviCivitaConnection (I := I) g).toFun
              (covApply (leviCivitaConnection (I := I) g)
                (smoothOrthoFrame (I := I) g x i) V) x
                (smoothOrthoFrame (I := I) g x i x)) (V x) -
            g.inner x ((leviCivitaConnection (I := I) g).toFun V x
              ((leviCivitaConnection (I := I) g).toFun
                (smoothOrthoFrame (I := I) g x i) x
                (smoothOrthoFrame (I := I) g x i x))) (V x)) =
      g.inner x (connLaplacianVector (I := I) g V x) (V x) := by
    rw [show g.inner x (connLaplacianVector (I := I) g V x) (V x) =
      g.inner x (∑ i : Fin (Module.finrank ℝ E),
        ((leviCivitaConnection (I := I) g).toFun
            (covApply (leviCivitaConnection (I := I) g)
              (smoothOrthoFrame (I := I) g x i) V) x
              (smoothOrthoFrame (I := I) g x i x) -
          (leviCivitaConnection (I := I) g).toFun V x
            ((leviCivitaConnection (I := I) g).toFun
              (smoothOrthoFrame (I := I) g x i) x
              (smoothOrthoFrame (I := I) g x i x)))) (V x) from rfl]
    rw [map_sum]
    rw [sum_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_sub]
    rw [sub_apply]
  rw [h_LCV]

/-! ## Differentiating the metric pairing with a moving vector -/

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] in
/-- Differentiate `r ↦ (g r).inner x (V r) (V r)` when the metric pairing has a
prescribed derivative `h` and `V` has derivative `V'`.  The proof expands `V r` in a
basis of the fixed tangent space `T_xM` and applies the product rule. -/
theorem hasDerivAt_inner_self_of_hasDerivAt
    {x : M} (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → TangentSpace I x) (V' : TangentSpace I x)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {t : ℝ}
    (hPDE : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y) (h X Y) t)
    (hV : HasDerivAt V V' t) :
    HasDerivAt (fun r : ℝ => (g r).inner x (V r) (V r))
      (h (V t) (V t) + 2 * (g t).inner x V' (V t)) t := by
  classical
  let basis := Module.finBasis ℝ (TangentSpace I x)
  let c : ℝ → Fin (Module.finrank ℝ (TangentSpace I x)) → ℝ := fun r p => basis.repr (V r) p
  let cp : Fin (Module.finrank ℝ (TangentSpace I x)) → ℝ := fun p => basis.repr V' p
  have hc : ∀ p : Fin (Module.finrank ℝ (TangentSpace I x)),
      HasDerivAt (fun r : ℝ => c r p) (cp p) t := by
    intro p
    have hL : HasDerivAt
        (fun r : ℝ => (LinearMap.toContinuousLinearMap (basis.coord p)) (V r))
        ((LinearMap.toContinuousLinearMap (basis.coord p)) V') t :=
      (LinearMap.toContinuousLinearMap (basis.coord p)).hasFDerivAt.comp_hasDerivAt t hV
    simpa [c, cp] using hL
  have hfun : (fun r : ℝ => (g r).inner x (V r) (V r)) =
      fun r : ℝ => ∑ q : Fin (Module.finrank ℝ (TangentSpace I x)),
        c r q * (g r).inner x (V r) (basis q) := by
    funext r
    conv_lhs => enter [2]
    rw [show V r = ∑ q : Fin (Module.finrank ℝ (TangentSpace I x)),
      c r q • basis q from (basis.sum_repr (V r)).symm]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hfun]
  have hterm : ∀ q : Fin (Module.finrank ℝ (TangentSpace I x)),
      HasDerivAt (fun r : ℝ => c r q * (g r).inner x (V r) (basis q))
        (cp q * (g t).inner x (V t) (basis q) +
          c t q * (h (V t) (basis q) + (g t).inner x V' (basis q))) t := by
    intro q
    exact (hc q).mul
      (DifferentialGeometry.Geometry.Metric.Family.hasDerivAt_inner_of_hasDerivAt
        g basis V V' h hPDE hV (basis q))
  have hderiv := HasDerivAt.fun_sum (u := Finset.univ)
    (fun q _ => hterm q)
  refine hderiv.congr_deriv ?_
  have hVexp : V t = ∑ q : Fin (Module.finrank ℝ (TangentSpace I x)), c t q • basis q :=
    (basis.sum_repr (V t)).symm
  have hV'exp : V' = ∑ q : Fin (Module.finrank ℝ (TangentSpace I x)), cp q • basis q :=
    (basis.sum_repr V').symm
  have hleft : h (V t) (V t) =
      ∑ q : Fin (Module.finrank ℝ (TangentSpace I x)), c t q * h (V t) (basis q) := by
    conv_lhs => enter [2]
    rw [hVexp]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hright1 : (g t).inner x (V t) V' =
      ∑ q : Fin (Module.finrank ℝ (TangentSpace I x)), cp q * (g t).inner x (V t) (basis q) := by
    conv_lhs => enter [2]
    rw [hV'exp]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hright2 : (g t).inner x V' (V t) =
      ∑ q : Fin (Module.finrank ℝ (TangentSpace I x)), c t q * (g t).inner x V' (basis q) := by
    conv_lhs => enter [2]
    rw [hVexp]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hsym : (g t).inner x (V t) V' = (g t).inner x V' (V t) :=
    (g t).symm x _ _
  rw [Finset.sum_add_distrib]
  have hA : (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        cp i * (g t).inner x (V t) (basis i)) =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        c t i * (g t).inner x V' (basis i) := by
    rw [← hright1, hsym, hright2]
  have hB : (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        c t i * (h (V t) (basis i) + (g t).inner x V' (basis i))) =
      (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        c t i * h (V t) (basis i)) +
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        c t i * (g t).inner x V' (basis i) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hA, hB, ← hleft]
  have htwo : 2 * (g t).inner x V' (V t) =
      2 * ∑ q : Fin (Module.finrank ℝ (TangentSpace I x)),
        c t q * (g t).inner x V' (basis q) := by
    rw [hright2]
  rw [htwo]
  ring


/-! ## Brendle Proposition 5.3: the evolution of `|V|^2` -/

omit [SigmaCompactSpace M] in
/-- Brendle, Proposition 5.3 (`estimate.for.norm.of.vector.field`), first identity:
along a Ricci flow `g(t)` and for a vector field `V(t)` satisfying
`∂_t V = ΔV + Ric^♯(V) + Q`, one has
`∂_t |V|^2 = Δ|V|^2 - 2 |DV|^2 + 2 <V,Q>`.
The hypotheses `hRF` and `hVderiv` are exactly the Ricci flow equation and the PDE for
`V` at the point `x` and time `t`; the conclusion is derived from the Bochner identity
`laplacian_inner_self_eq_two_inner_connLaplacian_add_two_frobenius` and bilinearity of
the metric, with no assumption of the conclusion. -/
theorem evolution_normSq
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b)
    (Q : ℝ → Π b : M, TangentSpace I b)
    {t : ℝ} (x : M)
    (hRF : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y)
        (-2 * ricciTensor (I := I) (g t) x X Y) t)
    (hVderiv : HasDerivAt (fun r : ℝ => V r x)
      (connLaplacianVector (I := I) (g t) (V t) x +
        ricciSharp (I := I) (g t) x (V t x) + Q t x) t)
    (hVsm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (V t)))
    (hgVV : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun b : M => (g t).inner b (V t b) (V t b))) :
    HasDerivAt (fun r : ℝ => (g r).inner x (V r x) (V r x))
      (ΔG (I := I) (g t) ⟨_, hgVV⟩ x
        - 2 * frobeniusSqGradVector (I := I) (g t) (V t) x
        + 2 * (g t).inner x (V t x) (Q t x)) t := by
  classical
  have h1 := hasDerivAt_inner_self_of_hasDerivAt (g := g) (V := fun r : ℝ => V r x)
    (V' := connLaplacianVector (I := I) (g t) (V t) x +
      ricciSharp (I := I) (g t) x (V t x) + Q t x)
    (h := (-2 : ℝ) • ricciTensor (I := I) (g t) x)
    (t := t) (fun X Y => hRF X Y) hVderiv
  have hRic : (g t).inner x (ricciSharp (I := I) (g t) x (V t x)) (V t x) =
      ricciTensor (I := I) (g t) x (V t x) (V t x) :=
    DifferentialGeometry.Geometry.Curvature.inner_ricciSharp (I := I) (g t) x
      (V t x) (V t x)
  have hderivEq :
      (((-2 : ℝ) • ricciTensor (I := I) (g t) x) (V t x) (V t x)) +
        2 * (g t).inner x
          (connLaplacianVector (I := I) (g t) (V t) x +
            ricciSharp (I := I) (g t) x (V t x) + Q t x) (V t x) =
      2 * (g t).inner x (connLaplacianVector (I := I) (g t) (V t) x) (V t x) +
        2 * (g t).inner x (Q t x) (V t x) := by
    simp only [smul_apply, smul_eq_mul]
    rw [map_add, add_apply, map_add, add_apply, hRic]
    ring
  have hB := laplacian_inner_self_eq_two_inner_connLaplacian_add_two_frobenius
    (g t) hVsm hgVV x
  have hfinal :
      (((-2 : ℝ) • ricciTensor (I := I) (g t) x) (V t x) (V t x)) +
        2 * (g t).inner x
          (connLaplacianVector (I := I) (g t) (V t) x +
            ricciSharp (I := I) (g t) x (V t x) + Q t x) (V t x) =
      ΔG (I := I) (g t) ⟨_, hgVV⟩ x
        - 2 * frobeniusSqGradVector (I := I) (g t) (V t) x
        + 2 * (g t).inner x (V t x) (Q t x) := by
    rw [hderivEq, (g t).symm x (Q t x) (V t x)]
    linarith
  exact h1.congr_deriv hfinal


/-! ## The parabolic maximum principle -/

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] in
/-- The constant function is a supersolution of the heat equation for every metric
connection family. -/
theorem isHeatSupersolutionOn_const
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (D : RealTimeInterval) (C : ℝ) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatSupersolutionOn D G (fun _ _ => C) where
  jointSmooth := contMDiffOn_const
  jointCont := continuousOn_const
  sliceSmooth := fun _ _ => contMDiff_const
  timeDiff := fun _ _ _ => differentiableAt_const C
  equation_ge := by
    intro t ht x
    rw [deriv_const]
    change laplacian (I := I) (G.connection t) (G.metric t) (fun _ : M => C) x + 0 * C ≤ 0
    rw [laplacian_const (I := I) (G.connection t) (G.metric t) C x]
    simp

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Comparison with a constant supersolution: a smooth subsolution of the heat equation
on a closed manifold stays below any constant that bounds it at the initial time. -/
theorem le_const_of_isHeatSubsolutionOn
    [CompactSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (u : ℝ → M → ℝ) (C : ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatSubsolutionOn
      (RealTimeInterval.closed 0 T hT) G u)
    (hinit : ∀ y : M, u 0 y ≤ C) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, u t x ≤ C := by
  have hv : DifferentialGeometry.Analysis.Parabolic.IsHeatSupersolutionOn
      (RealTimeInterval.closed 0 T hT) G (fun _ _ => C) :=
    isHeatSupersolutionOn_const (I := I) G (RealTimeInterval.closed 0 T hT) C
  exact DifferentialGeometry.Analysis.Parabolic.heat_subsolution_comparison
    (I := I) G hT u (fun _ _ => C) hu hv hinit


omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- The comparison theorem starting at an arbitrary time `t₀`: a smooth subsolution of
the heat equation on `[t₀,T]` stays below any constant that bounds it at `t₀`.  The
proof applies the `t₀ = 0` comparison to the time-shifted coefficient family and the
time-shifted function. -/
theorem le_const_of_isHeatSubsolutionOn_from
    [CompactSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {t₀ T : ℝ} (hT : t₀ ≤ T) (u : ℝ → M → ℝ) (C : ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatSubsolutionOn
      (RealTimeInterval.closed t₀ T hT) G u)
    (hinit : ∀ y : M, u t₀ y ≤ C) :
    ∀ t ∈ Set.Icc t₀ T, ∀ x : M, u t x ≤ C := by
  let G' : MetricConnectionFamily (I := I) (M := M) ℝ :=
    { metric := fun s => G.metric (t₀ + s)
      connection := fun s => G.connection (t₀ + s)
      metricCompatible := fun s => G.metricCompatible (t₀ + s) }
  let u' : ℝ → M → ℝ := fun s x => u (t₀ + s) x
  have hT' : (0 : ℝ) ≤ T - t₀ := by linarith
  have hu' : DifferentialGeometry.Analysis.Parabolic.IsHeatSubsolutionOn
      (RealTimeInterval.closed 0 (T - t₀) hT') G' u' := by
    refine
      { jointSmooth := ?_
        jointCont := ?_
        sliceSmooth := ?_
        timeDiff := ?_
        equation_le := ?_ }
    · have hshift : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          (fun q : ℝ × M => (t₀ + q.1, q.2)) :=
        ContMDiff.prodMk (contMDiff_const.add contMDiff_fst) contMDiff_snd
      refine hu.jointSmooth.comp hshift.contMDiffOn ?_
      intro q hq
      rw [Set.mem_preimage, Set.mem_prod]
      constructor
      · change t₀ < t₀ + q.1 ∧ t₀ + q.1 < T
        constructor <;> linarith [hq.1.1, hq.1.2]
      · simp
    · have hshift : Continuous (fun q : ℝ × M => (t₀ + q.1, q.2)) := by fun_prop
      refine hu.jointCont.comp hshift.continuousOn ?_
      intro q hq
      rw [Set.mem_prod]
      constructor
      · change t₀ ≤ t₀ + q.1 ∧ t₀ + q.1 ≤ T
        constructor <;> linarith [hq.1.1, hq.1.2]
      · simp
    · intro s hs
      exact hu.sliceSmooth (t₀ + s) (by
        change t₀ ≤ t₀ + s ∧ t₀ + s ≤ T
        constructor <;> linarith [hs.1, hs.2])
    · intro s hs x
      have hreg : t₀ + s ∈ (RealTimeInterval.closed t₀ T hT).regular := by
        change t₀ < t₀ + s ∧ t₀ + s < T
        constructor <;> linarith [hs.1, hs.2]
      have hd : DifferentiableAt ℝ (fun r : ℝ => u r x) (t₀ + s) :=
        hu.timeDiff (t₀ + s) hreg x
      have hd' : DifferentiableAt ℝ (fun r : ℝ => u (t₀ + r) x) (-t₀ + (t₀ + s)) :=
        (differentiableAt_iff_comp_const_add (f := fun r : ℝ => u r x)
          (b := t₀) (a := t₀ + s)).1 hd
      change DifferentiableAt ℝ (fun r : ℝ => u (t₀ + r) x) s
      simpa using hd'
    · intro s hs x
      have hreg : t₀ + s ∈ (RealTimeInterval.closed t₀ T hT).regular := by
        change t₀ < t₀ + s ∧ t₀ + s < T
        constructor <;> linarith [hs.1, hs.2]
      change deriv (fun r : ℝ => u (t₀ + r) x) s ≤
        laplacianAt (I := I) G (t₀ + s) (u (t₀ + s)) x + 0 * u (t₀ + s) x
      have hderiv : deriv (fun r : ℝ => u (t₀ + r) x) s =
          deriv (fun r : ℝ => u r x) (t₀ + s) := by
        simpa using deriv_comp_const_add (f := fun r : ℝ => u r x) (a := t₀) (x := s)
      rw [hderiv]
      simpa using hu.equation_le (t₀ + s) hreg x
  have hinit' : ∀ y : M, u' 0 y ≤ C := by
    simpa [u'] using hinit
  have h := le_const_of_isHeatSubsolutionOn (I := I) G' hT' u' C hu' hinit'
  intro t ht x
  have ht' : t - t₀ ∈ Set.Icc (0 : ℝ) (T - t₀) := by
    constructor <;> linarith [ht.1, ht.2]
  have hsub : t₀ + (t - t₀) = t := by ring
  simpa [u', hsub] using h (t - t₀) ht' x


omit [SigmaCompactSpace M] in
/-- Brendle, Proposition 5.3, maximum-principle conclusion: along a Ricci flow on a
closed manifold, if `V(t)` solves `∂_t V = ΔV + Ric^♯(V)` and `C` bounds `|V(0)|^2`,
then `|V(t)|^2 ≤ C` for all `t ≥ 0`.  The smoothness and Ricci-flow hypotheses are
explicit; the subsolution property is derived from `evolution_normSq`, not assumed. -/
theorem normSq_le_initial
    [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b)
    {T : ℝ} (hT : 0 ≤ T) (C : ℝ)
    (hRF : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y)
        (-2 * ricciTensor (I := I) (g t) x X Y) t)
    (hVderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      HasDerivAt (fun r : ℝ => V r x)
        (connLaplacianVector (I := I) (g t) (V t) x +
          ricciSharp (I := I) (g t) x (V t x)) t)
    (hVsm : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (V t)))
    (hUslice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => (g t).inner x (V t x) (V t x)))
    (hUjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    (hUcont : ContinuousOn
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    (hinit : ∀ x : M, (g 0).inner x (V 0 x) (V 0 x) ≤ C) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : M,
      (g t).inner x (V t x) (V t x) ≤ C := by
  classical
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    { metric := g
      connection := fun t => leviCivitaConnection (I := I) (g t)
      metricCompatible := fun t =>
        leviCivitaConnection_isMetricCompatible (I := I) (g t) }
  let u : ℝ → M → ℝ := fun t x => (g t).inner x (V t x) (V t x)
  have hu : DifferentialGeometry.Analysis.Parabolic.IsHeatSubsolutionOn
      (RealTimeInterval.closed 0 T hT) G u :=
    { jointSmooth := hUjoint
      jointCont := hUcont
      sliceSmooth := hUslice
      timeDiff := by
        intro t ht x
        have ht' : t ∈ Set.Ioo (0 : ℝ) T := ht
        have hV' : HasDerivAt (fun r : ℝ => V r x)
            (connLaplacianVector (I := I) (g t) (V t) x +
              ricciSharp (I := I) (g t) x (V t x) + 0) t := by
          simpa only [add_zero] using hVderiv t ht' x
        have h := evolution_normSq (I := I) g V (fun _ _ => 0) (t := t) x
          (hRF t ht' x) hV' (hVsm t ht')
          (hUslice t ((RealTimeInterval.closed 0 T hT).regular_subset ht))
        exact h.differentiableAt
      equation_le := by
        intro t ht x
        have ht' : t ∈ Set.Ioo (0 : ℝ) T := ht
        have hslice := hUslice t ((RealTimeInterval.closed 0 T hT).regular_subset ht)
        have hV' : HasDerivAt (fun r : ℝ => V r x)
            (connLaplacianVector (I := I) (g t) (V t) x +
              ricciSharp (I := I) (g t) x (V t x) + 0) t := by
          simpa only [add_zero] using hVderiv t ht' x
        have h := evolution_normSq (I := I) g V (fun _ _ => 0) (t := t) x
          (hRF t ht' x) hV' (hVsm t ht') hslice
        rw [h.deriv]
        have hlap : laplacianAt (I := I) G t (u t) x =
            ΔG (I := I) (g t) ⟨_, hslice⟩ x :=
          laplacianAt_eq_delta (I := I) G t hslice rfl x
        rw [hlap]
        have hnonneg := frobeniusSq_grad_vector_nonneg (I := I) (g t) (V t) x
        have hzero : (g t).inner x (V t x) (0 : TangentSpace I x) = 0 := by simp
        simp only [hzero, mul_zero, add_zero, zero_mul]
        linarith }
  exact le_const_of_isHeatSubsolutionOn (I := I) G hT u C hu hinit


omit [SigmaCompactSpace M] in
/-- The maximum-principle conclusion of Brendle, Proposition 5.3, started at an
arbitrary time `t₀`: if `V(t)` solves `∂_t V = ΔV + Ric^♯(V)` on `(t₀,T)` along a
Ricci flow and `C` bounds `|V(t₀)|^2`, then `|V(t)|^2 ≤ C` on `[t₀,T]`. -/
theorem normSq_le_initial_from
    [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b)
    {t₀ T : ℝ} (hT : t₀ ≤ T) (C : ℝ)
    (hRF : ∀ t ∈ Set.Ioo t₀ T, ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y)
        (-2 * ricciTensor (I := I) (g t) x X Y) t)
    (hVderiv : ∀ t ∈ Set.Ioo t₀ T, ∀ x : M,
      HasDerivAt (fun r : ℝ => V r x)
        (connLaplacianVector (I := I) (g t) (V t) x +
          ricciSharp (I := I) (g t) x (V t x)) t)
    (hVsm : ∀ t ∈ Set.Ioo t₀ T,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (V t)))
    (hUslice : ∀ t ∈ Set.Icc t₀ T,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => (g t).inner x (V t x) (V t x)))
    (hUjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Ioo t₀ T ×ˢ (Set.univ : Set M)))
    (hUcont : ContinuousOn
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Icc t₀ T ×ˢ (Set.univ : Set M)))
    (hinit : ∀ x : M, (g t₀).inner x (V t₀ x) (V t₀ x) ≤ C) :
    ∀ t ∈ Set.Icc t₀ T, ∀ x : M,
      (g t).inner x (V t x) (V t x) ≤ C := by
  classical
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    { metric := g
      connection := fun t => leviCivitaConnection (I := I) (g t)
      metricCompatible := fun t =>
        leviCivitaConnection_isMetricCompatible (I := I) (g t) }
  let u : ℝ → M → ℝ := fun t x => (g t).inner x (V t x) (V t x)
  have hu : DifferentialGeometry.Analysis.Parabolic.IsHeatSubsolutionOn
      (RealTimeInterval.closed t₀ T hT) G u :=
    { jointSmooth := hUjoint
      jointCont := hUcont
      sliceSmooth := hUslice
      timeDiff := by
        intro t ht x
        have ht' : t ∈ Set.Ioo t₀ T := ht
        have hV' : HasDerivAt (fun r : ℝ => V r x)
            (connLaplacianVector (I := I) (g t) (V t) x +
              ricciSharp (I := I) (g t) x (V t x) + 0) t := by
          simpa only [add_zero] using hVderiv t ht' x
        have h := evolution_normSq (I := I) g V (fun _ _ => 0) (t := t) x
          (hRF t ht' x) hV' (hVsm t ht')
          (hUslice t ((RealTimeInterval.closed t₀ T hT).regular_subset ht))
        exact h.differentiableAt
      equation_le := by
        intro t ht x
        have ht' : t ∈ Set.Ioo t₀ T := ht
        have hslice := hUslice t ((RealTimeInterval.closed t₀ T hT).regular_subset ht)
        have hV' : HasDerivAt (fun r : ℝ => V r x)
            (connLaplacianVector (I := I) (g t) (V t) x +
              ricciSharp (I := I) (g t) x (V t x) + 0) t := by
          simpa only [add_zero] using hVderiv t ht' x
        have h := evolution_normSq (I := I) g V (fun _ _ => 0) (t := t) x
          (hRF t ht' x) hV' (hVsm t ht') hslice
        rw [h.deriv]
        have hlap : laplacianAt (I := I) G t (u t) x =
            ΔG (I := I) (g t) ⟨_, hslice⟩ x :=
          laplacianAt_eq_delta (I := I) G t hslice rfl x
        rw [hlap]
        have hnonneg := frobeniusSq_grad_vector_nonneg (I := I) (g t) (V t) x
        have hzero : (g t).inner x (V t x) (0 : TangentSpace I x) = 0 := by simp
        simp only [hzero, mul_zero, add_zero, zero_mul]
        linarith }
  exact le_const_of_isHeatSubsolutionOn_from (I := I) G hT u C hu hinit


/-- The pointwise norm `|V(t)|_{g(t)}` used in Brendle's estimate. -/
def normAt (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt ((g t).inner x (V t x) (V t x))

omit [SigmaCompactSpace M] in
/-- The `L^∞` form of Brendle, Proposition 5.3: if `C ≥ 0` bounds `|V(0)|` and `V`
solves `∂_t V = ΔV + Ric^♯(V)` along a Ricci flow, then `|V(t)| ≤ C` for `t ≥ 0`. -/
theorem normAt_le_initial
    [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b)
    {T : ℝ} (hT : 0 ≤ T) (C : ℝ) (hC : 0 ≤ C)
    (hRF : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y)
        (-2 * ricciTensor (I := I) (g t) x X Y) t)
    (hVderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      HasDerivAt (fun r : ℝ => V r x)
        (connLaplacianVector (I := I) (g t) (V t) x +
          ricciSharp (I := I) (g t) x (V t x)) t)
    (hVsm : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (V t)))
    (hUslice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => (g t).inner x (V t x) (V t x)))
    (hUjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    (hUcont : ContinuousOn
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    (hinit : ∀ x : M, (g 0).inner x (V 0 x) (V 0 x) ≤ C ^ 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : M, normAt (I := I) g V t x ≤ C := by
  intro t ht x
  have hsq := normSq_le_initial (I := I) g V hT (C ^ 2) hRF hVderiv hVsm hUslice
    hUjoint hUcont hinit t ht x
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hC)


omit [SigmaCompactSpace M] in
/-- The `L^∞` form of Brendle, Proposition 5.3, started at an arbitrary time `t₀`:
if `C ≥ 0` bounds `|V(t₀)|` and `V` solves `∂_t V = ΔV + Ric^♯(V)` on `(t₀,T)` along
a Ricci flow, then `|V(t)| ≤ C` for all `t ∈ [t₀,T]`. -/
theorem normAt_le_initial_from
    [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b)
    {t₀ T : ℝ} (hT : t₀ ≤ T) (C : ℝ) (hC : 0 ≤ C)
    (hRF : ∀ t ∈ Set.Ioo t₀ T, ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y)
        (-2 * ricciTensor (I := I) (g t) x X Y) t)
    (hVderiv : ∀ t ∈ Set.Ioo t₀ T, ∀ x : M,
      HasDerivAt (fun r : ℝ => V r x)
        (connLaplacianVector (I := I) (g t) (V t) x +
          ricciSharp (I := I) (g t) x (V t x)) t)
    (hVsm : ∀ t ∈ Set.Ioo t₀ T,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (V t)))
    (hUslice : ∀ t ∈ Set.Icc t₀ T,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => (g t).inner x (V t x) (V t x)))
    (hUjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Ioo t₀ T ×ˢ (Set.univ : Set M)))
    (hUcont : ContinuousOn
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Icc t₀ T ×ˢ (Set.univ : Set M)))
    (hinit : ∀ x : M, (g t₀).inner x (V t₀ x) (V t₀ x) ≤ C ^ 2) :
    ∀ t ∈ Set.Icc t₀ T, ∀ x : M, normAt (I := I) g V t x ≤ C := by
  intro t ht x
  have hsq := normSq_le_initial_from (I := I) g V hT (C ^ 2) hRF hVderiv hVsm hUslice
    hUjoint hUcont hinit t ht x
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hC)


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- The metric pairing of a vector with itself is nonnegative. -/
theorem inner_self_nonneg (g : SmoothRiemannianMetric I M)
    (V : Π b : M, TangentSpace I b) (x : M) :
    0 ≤ g.inner x (V x) (V x) := by
  by_cases h : V x = 0
  · simp [h]
  · exact (g.pos x (V x) h).le

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- `normAt` squares back to the metric pairing. -/
theorem normAt_sq (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b) (t : ℝ) (x : M) :
    (normAt (I := I) g V t x) ^ 2 = (g t).inner x (V t x) (V t x) := by
  rw [normAt, Real.sq_sqrt (inner_self_nonneg (I := I) (g t) (V t) x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- The derivative of `|V|` at a point where `V ≠ 0`, obtained from the derivative of
`|V|^2` by the chain rule for `Real.sqrt`. -/
theorem hasDerivAt_normAt
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b)
    {t U' : ℝ} {x : M}
    (hU : HasDerivAt (fun r : ℝ => (g r).inner x (V r x) (V r x)) U' t)
    (hne : (g t).inner x (V t x) (V t x) ≠ 0) :
    HasDerivAt (fun r : ℝ => normAt (I := I) g V r x)
      (U' / (2 * Real.sqrt ((g t).inner x (V t x) (V t x)))) t := by
  simpa only [normAt] using hU.sqrt hne

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- The second derivative of `Real.sqrt` away from zero:
`(sqrt)'' x = -1 / (4 (sqrt x)^3)`. -/
lemma deriv_deriv_sqrt {x : ℝ} (hx : 0 < x) :
    deriv (deriv Real.sqrt) x = -1 / (4 * (Real.sqrt x) ^ 3) := by
  have hne : x ≠ 0 := ne_of_gt hx
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hne
  have h2 : HasDerivAt (fun z : ℝ => 2 * Real.sqrt z) (2 * (1 / (2 * Real.sqrt x))) x :=
    hsqrt.const_mul 2
  have hne2 : (2 * Real.sqrt x) ≠ 0 := by positivity
  have h3 : HasDerivAt (fun z : ℝ => (2 * Real.sqrt z)⁻¹)
      (-(2 * (1 / (2 * Real.sqrt x))) / (2 * Real.sqrt x) ^ 2) x :=
    h2.inv hne2
  have hfun : deriv Real.sqrt =ᶠ[nhds x] fun z : ℝ => (2 * Real.sqrt z)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    have h := deriv_sqrt (f := id) (x := z) differentiableAt_id (ne_of_gt hz)
    simpa [one_div] using h
  rw [hfun.deriv_eq, h3.deriv]
  field_simp
  ring

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] in
/-- The Laplacian chain rule for `Real.sqrt`:
`Δ(sqrt u) = (1/(2 sqrt u)) Δu - (1/(4 (sqrt u)^3)) |∇u|^2`
at a point where `u > 0`.  This is DGprod's `laplacian_comp_of_eventually_differentiable`
specialised to `φ = Real.sqrt`. -/
theorem laplacian_sqrt
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {x : M}
    (hpos : 0 < u x)
    (hu : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ, ℝ) u y)
    (hgrad : MDiffAt (T% fun y => gradientFun (I := I) g u y) x) :
    laplacian (I := I) (leviCivitaConnection (I := I) g) g
        (fun y => Real.sqrt (u y)) x =
      (1 / (2 * Real.sqrt (u x))) *
          laplacian (I := I) (leviCivitaConnection (I := I) g) g u x -
        (1 / (4 * (Real.sqrt (u x)) ^ 3)) *
          g.inner x (gradientFun (I := I) g u x) (gradientFun (I := I) g u x) := by
  have hne : u x ≠ 0 := ne_of_gt hpos
  have hphi : ∀ᶠ z in nhds (u x), DifferentiableAt ℝ Real.sqrt z := by
    filter_upwards [Ioi_mem_nhds hpos] with z hz
    exact (Real.hasDerivAt_sqrt (ne_of_gt hz)).differentiableAt
  have hphi' : DifferentiableAt ℝ (deriv Real.sqrt) (u x) := by
    have hfun : deriv Real.sqrt =ᶠ[nhds (u x)] fun z : ℝ => (2 * Real.sqrt z)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hpos] with z hz
      have h := deriv_sqrt (f := id) (x := z) differentiableAt_id (ne_of_gt hz)
      simpa [one_div] using h
    rw [hfun.differentiableAt_iff]
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (u x))) (u x) :=
      Real.hasDerivAt_sqrt hne
    exact ((hsqrt.const_mul 2).inv (by positivity)).differentiableAt
  have h := laplacian_comp_of_eventually_differentiable (I := I)
    (leviCivitaConnection (I := I) g) g (phi := Real.sqrt) (f := u) (x := x)
    hphi hphi' hu hgrad
  rw [h]
  have hderiv : deriv Real.sqrt (u x) = 1 / (2 * Real.sqrt (u x)) := by
    have h := deriv_sqrt (f := id) (x := u x) differentiableAt_id hne
    simpa [one_div] using h
  rw [hderiv, deriv_deriv_sqrt hpos]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] in
/-- The trace of the Hessian section is the Laplace--Beltrami operator:
`tr_g (Hess f) = Δ_g f`. -/
theorem hessianSec_trace_eq_laplacian
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    metricTraceFirstTwo0SAt (I := I) g
        (hessianSec (I := I) (metricCov g) (metricCov_smooth g) f f.contMDiff x)
        (Fin.elim0 : Fin 0 → TangentSpace I x) =
      laplacian (I := I) (metricCov g) g f x := by
  have hHess : ∀ y : M, HessianRealizesNablaDuAt (I := I) (metricCov g)
      (duSec (I := I) f f.contMDiff)
      (fun y => hessianSec (I := I) (metricCov g) (metricCov_smooth g) f f.contMDiff y) y :=
    fun y => hess_of_nabla (I := I) (metricCov g)
      (duSec (I := I) f f.contMDiff)
      (fun y => hessianSec (I := I) (metricCov g) (metricCov_smooth g) f f.contMDiff y) y
      (by
        simpa only [Tensor.RicciIdentity.NablaOneFormRealizes] using
          (hessianSec_nabla (I := I) (metricCov g) (metricCov_smooth g) f f.contMDiff) y)
  have h := lapTrace_nablaSec (I := I) (metricCov g) g
    (leviCivitaConnection_isMetricCompatible (I := I) g) f
    (duSec (I := I) f f.contMDiff)
    (fun y => hessianSec (I := I) (metricCov g) (metricCov_smooth g) f f.contMDiff y)
    (duSec_realizes (I := I) f f.contMDiff) hHess
    (fun y => gradientFun_mdiffAt (I := I) g f.contMDiff y) x
  rw [h]
  exact (scalarLapTraceAt_eq_firstTwo (I := I) g
    (hessianSec (I := I) (metricCov g) (metricCov_smooth g) f f.contMDiff x)).symm

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- The pointwise operator bound behind the sharp Kato inequality: for every tangent vector
`X`, the squared norm of `∇_X V` is at most the Frobenius square of `∇V` times `|X|^2`.
The proof expands `X` in the orthonormal basis `smoothOrthoFrameBasis` and applies
Cauchy--Schwarz in `ℝ^n`. -/
lemma inner_cov_le_frobenius_mul_inner_self
    (g : SmoothRiemannianMetric I M)
    {V : Π b : M, TangentSpace I b}
    (x : M)
    (X : TangentSpace I x) :
    g.inner x ((leviCivitaConnection (I := I) g).toFun V x X)
        ((leviCivitaConnection (I := I) g).toFun V x X) ≤
      frobeniusSqGradVector (I := I) g V x * g.inner x X X := by
  classical
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := smoothOrthoFrameBasis g x
  let c : Fin (Module.finrank ℝ E) → ℝ := fun i => b.repr X i
  let A : Fin (Module.finrank ℝ E) → TangentSpace I x := fun i =>
    (leviCivitaConnection (I := I) g).toFun V x (b i)
  let B : Fin (Module.finrank ℝ E) → ℝ := fun i => Real.sqrt (g.inner x (A i) (A i))
  have hX : X = ∑ i, c i • b i := (b.sum_repr X).symm
  have hA : (leviCivitaConnection (I := I) g).toFun V x X = ∑ i, c i • A i := by
    rw [hX, map_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp [A, c, map_smul])
  have hquad : g.inner x ((leviCivitaConnection (I := I) g).toFun V x X)
        ((leviCivitaConnection (I := I) g).toFun V x X) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        c i * c j * g.inner x (A i) (A j) := by
    rw [hA]
    simp only [map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [g.symm x (A j) (A i)]
    ring
  have hterm : ∀ i j : Fin (Module.finrank ℝ E),
      c i * c j * g.inner x (A i) (A j) ≤ |c i| * |c j| * (B i * B j) := by
    intro i j
    have h := DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt
      (I := I) g x (A i) (A j)
    have h1 : c i * c j * g.inner x (A i) (A j) ≤
        |c i * c j * g.inner x (A i) (A j)| := le_abs_self _
    have h2 : |c i * c j * g.inner x (A i) (A j)| =
        |c i| * |c j| * |g.inner x (A i) (A j)| := by
      rw [abs_mul, abs_mul]
    have h3 : |c i| * |c j| * |g.inner x (A i) (A j)| ≤
        |c i| * |c j| * (B i * B j) := by
      gcongr
    linarith
  have hsum_le : (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        c i * c j * g.inner x (A i) (A j)) ≤
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        |c i| * |c j| * (B i * B j) := by
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
  have hfactor : (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), |c i| * |c j| * (B i * B j)) =
      (∑ i : Fin (Module.finrank ℝ E), |c i| * B i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hcs : (∑ i : Fin (Module.finrank ℝ E), |c i| * B i) ^ 2 ≤
      (∑ i : Fin (Module.finrank ℝ E), c i ^ 2) * (∑ i : Fin (Module.finrank ℝ E), B i ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (fun i => |c i|) (fun i => B i)
    simpa [sq_abs] using h
  have hc2 : (∑ i : Fin (Module.finrank ℝ E), c i ^ 2) = g.inner x X X := by
    rw [hX]
    simp only [map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply,
      Finset.mul_sum]
    simp only [show ∀ j i : Fin (Module.finrank ℝ E),
        c j * (c i * g.inner x (b i) (b j)) =
          if i = j then c i ^ 2 else 0 from by
      intro j i
      dsimp [b]
      rw [smoothOrthoFrameBasis_apply, smoothOrthoFrameBasis_apply,
        smoothOrthoFrame_orthonormal_at_center]
      by_cases hij : i = j
      · simp [hij, sq]
      · simp [hij]]
    simp [sq]
  have hB2 : (∑ i : Fin (Module.finrank ℝ E), B i ^ 2) = frobeniusSqGradVector (I := I) g V x := by
    rw [frobeniusSq_grad_vector_def]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hnonneg : 0 ≤ g.inner x (A i) (A i) := by
      by_cases hzero : A i = 0
      · simp [hzero]
      · exact (g.pos x (A i) hzero).le
    rw [show B i = Real.sqrt (g.inner x (A i) (A i)) from rfl,
      Real.sq_sqrt hnonneg]
    simp only [A, b, smoothOrthoFrameBasis_apply]
  rw [hquad]
  calc
    (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        c i * c j * g.inner x (A i) (A j))
        ≤ ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          |c i| * |c j| * (B i * B j) := hsum_le
    _ = (∑ i : Fin (Module.finrank ℝ E), |c i| * B i) ^ 2 := hfactor
    _ ≤ (∑ i : Fin (Module.finrank ℝ E), c i ^ 2) *
        (∑ i : Fin (Module.finrank ℝ E), B i ^ 2) := hcs
    _ = g.inner x X X * frobeniusSqGradVector (I := I) g V x := by
      rw [hc2, hB2]
    _ = frobeniusSqGradVector (I := I) g V x * g.inner x X X := by ring


omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- The sharp Kato inequality for `u = |V|^2`:
`|∇u|^2 ≤ 4 |V|^2 |DV|^2`.  This is the form needed by the Laplacian chain rule
`laplacian_sqrt`; it is stronger than DGprod's `sqrt(finrank)`-loss Kato bound. -/
lemma kato_inner_self
    (g : SmoothRiemannianMetric I M)
    {V : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V)) (x : M) :
    g.inner x (gradientFun (I := I) g
        (fun y : M => g.inner y (V y) (V y)) x)
        (gradientFun (I := I) g
          (fun y : M => g.inner y (V y) (V y)) x) ≤
      4 * g.inner x (V x) (V x) * frobeniusSqGradVector (I := I) g V x := by
  let u : M → ℝ := fun y => g.inner y (V y) (V y)
  let G : TangentSpace I x := gradientFun (I := I) g u x
  let P : ℝ := g.inner x (V x) (V x)
  let T : ℝ := g.inner x
    ((leviCivitaConnection (I := I) g).toFun V x G)
    ((leviCivitaConnection (I := I) g).toFun V x G)
  let F : ℝ := frobeniusSqGradVector (I := I) g V x
  have hS_eq : g.inner x G G = 2 * g.inner x
      ((leviCivitaConnection (I := I) g).toFun V x G) (V x) := by
    rw [show g.inner x G G = mvfderiv (I := I) u x G from
      inner_gradientFun (I := I) g u x G]
    exact mvfderiv_inner_self (I := I) g hV x G
  have hCS : g.inner x
      ((leviCivitaConnection (I := I) g).toFun V x G) (V x) ≤
      Real.sqrt T * Real.sqrt P := by
    have h := DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt
      (I := I) g x ((leviCivitaConnection (I := I) g).toFun V x G) (V x)
    exact (le_abs_self _).trans (by simpa [T, P] using h)
  have hS_le : g.inner x G G ≤ 2 * Real.sqrt T * Real.sqrt P := by
    nlinarith [hS_eq, hCS]
  have hS_nonneg : 0 ≤ g.inner x G G := by
    by_cases hzero : G = 0
    · simp [hzero]
    · exact (g.pos x G hzero).le
  have hP_nonneg : 0 ≤ P := by
    by_cases hzero : V x = 0
    · simp [P, hzero]
    · exact (g.pos x (V x) hzero).le
  have hT_nonneg : 0 ≤ T := by
    by_cases hzero : (leviCivitaConnection (I := I) g).toFun V x G = 0
    · simp [T, hzero]
    · exact (g.pos x _ hzero).le
  have hsq : (g.inner x G G) ^ 2 ≤ 4 * T * P := by
    have hRHS_nonneg : 0 ≤ 2 * Real.sqrt T * Real.sqrt P := by positivity
    have h2 : g.inner x G G ≤ 2 * Real.sqrt T * Real.sqrt P := hS_le
    have hsq_le : (g.inner x G G) * (g.inner x G G) ≤
        (2 * Real.sqrt T * Real.sqrt P) * (2 * Real.sqrt T * Real.sqrt P) :=
      mul_self_le_mul_self hS_nonneg h2
    have hsqr : (2 * Real.sqrt T * Real.sqrt P) ^ 2 = 4 * T * P := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hT_nonneg, Real.sq_sqrt hP_nonneg]
      ring
    nlinarith [hsq_le, hsqr]
  have hT_le : T ≤ F * g.inner x G G := by
    simpa [T, F] using inner_cov_le_frobenius_mul_inner_self (I := I) g x G
  by_cases hS0 : g.inner x G G = 0
  · have hFnonneg : 0 ≤ F := by
      simpa [F] using frobeniusSq_grad_vector_nonneg (I := I) g V x
    nlinarith [hS0, hP_nonneg, hFnonneg]
  · have hSpos : 0 < g.inner x G G := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    have hmain : (g.inner x G G) ^ 2 ≤ 4 * F * P * g.inner x G G := by
      nlinarith [hsq, hT_le]
    have hgoal : g.inner x G G ≤ 4 * F * P := by
      nlinarith [hmain, hSpos]
    have hgoal' : g.inner x G G ≤ 4 * P * F := by nlinarith [hgoal]
    simpa [G, P, F, mul_comm, mul_left_comm, mul_assoc] using hgoal'


omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- The sharp Kato inequality in the literal norm form:
`g(∇|V|, ∇|V|) ≤ |DV|^2` at a point where `V ≠ 0`.  It follows from
`kato_inner_self` for `u = |V|^2` and the chain rule
`∇u = 2|V| ∇|V|` (`gradientFun_mul_self`). -/
lemma kato_normAt
    (g : SmoothRiemannianMetric I M)
    {V : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V))
    (hgVV : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => g.inner y (V y) (V y)))
    (x : M) (hne : V x ≠ 0) :
    g.inner x (gradientFun (I := I) g
        (fun y : M => Real.sqrt (g.inner y (V y) (V y))) x)
        (gradientFun (I := I) g
          (fun y : M => Real.sqrt (g.inner y (V y) (V y))) x) ≤
      frobeniusSqGradVector (I := I) g V x := by
  let u : M → ℝ := fun y => g.inner y (V y) (V y)
  let f : M → ℝ := fun y => Real.sqrt (u y)
  let P : ℝ := u x
  let N : ℝ := f x
  have hPpos : 0 < P := by
    have h := g.pos x (V x) hne
    simpa [P, u] using h
  have hNpos : 0 < N := by
    have h := Real.sqrt_pos.mpr hPpos
    simpa [N, f, P, u] using h
  have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
    have hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x :=
      hgVV.mdifferentiableAt (by simp)
    have hs : DifferentiableAt ℝ Real.sqrt (u x) :=
      (Real.hasDerivAt_sqrt (ne_of_gt hPpos)).differentiableAt
    exact hs.mdifferentiableAt.comp x hu
  have hmul := gradientFun_mul_self (I := I) g (f := f) hf
  have hff : (fun y : M => f y * f y) = u := by
    funext y
    exact Real.mul_self_sqrt (inner_self_nonneg (I := I) g V y)
  rw [hff] at hmul
  have hK := kato_inner_self (I := I) g (V := V) hV x
  have hinner : g.inner x (gradientFun (I := I) g f x)
      (gradientFun (I := I) g f x) =
      (1 / (2 * N) ^ 2) * g.inner x
        (gradientFun (I := I) g u x) (gradientFun (I := I) g u x) := by
    rw [hmul]
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hNpos]
    ring
  have hmain : g.inner x (gradientFun (I := I) g f x)
      (gradientFun (I := I) g f x) ≤
      (1 / (2 * N) ^ 2) * (4 * P * frobeniusSqGradVector (I := I) g V x) := by
    rw [hinner]
    gcongr
  have hPN : P = N ^ 2 := by
    simp only [P, N, f]
    rw [Real.sq_sqrt hPpos.le]
  have hfin : (1 / (2 * N) ^ 2) * (4 * P * frobeniusSqGradVector (I := I) g V x) =
      frobeniusSqGradVector (I := I) g V x := by
    rw [hPN]
    field_simp [ne_of_gt hNpos]
    ring
  simpa [f, u] using hmain.trans_eq hfin

omit [SigmaCompactSpace M] in
/-- Brendle, Proposition 5.3, pointwise norm inequality with the `Q` term.  If
`∂_t V = ΔV + Ric^♯(V) + Q` along a Ricci flow at `(t,x)` and `V(t,x) ≠ 0`, then
`∂_t |V| ≤ Δ|V| + |Q|` at `(t,x)`.  The derivative is exhibited explicitly; the
inequality is derived from `evolution_normSq`, `laplacian_sqrt`, the sharp Kato
inequality `kato_inner_self`, and Cauchy--Schwarz for the metric. -/
theorem evolution_normAt_le
    (g : ℝ → SmoothRiemannianMetric I M)
    (V Q : ℝ → Π b : M, TangentSpace I b)
    {t : ℝ} (x : M)
    (hRF : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y)
        (-2 * ricciTensor (I := I) (g t) x X Y) t)
    (hVderiv : HasDerivAt (fun r : ℝ => V r x)
      (connLaplacianVector (I := I) (g t) (V t) x +
        ricciSharp (I := I) (g t) x (V t x) + Q t x) t)
    (hVsm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (V t)))
    (hgVV : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => (g t).inner b (V t b) (V t b)))
    (hne : V t x ≠ 0) :
    ∃ U' : ℝ, HasDerivAt (fun r : ℝ => normAt (I := I) g V r x) U' t ∧
      U' ≤ laplacian (I := I) (leviCivitaConnection (I := I) (g t)) (g t)
          (fun y : M => normAt (I := I) g V t y) x +
        normAt (I := I) g Q t x := by
  let u : M → ℝ := fun y => (g t).inner y (V t y) (V t y)
  let A : ℝ := ΔG (I := I) (g t) ⟨u, hgVV⟩ x
  let F : ℝ := frobeniusSqGradVector (I := I) (g t) (V t) x
  let B : ℝ := (g t).inner x (V t x) (Q t x)
  let P : ℝ := (g t).inner x (V t x) (V t x)
  let N : ℝ := Real.sqrt P
  let Qn : ℝ := Real.sqrt ((g t).inner x (Q t x) (Q t x))
  let K : ℝ := (g t).inner x
    (gradientFun (I := I) (g t) u x)
    (gradientFun (I := I) (g t) u x)
  have hSpos : 0 < P := by
    have h := (g t).pos x (V t x) hne
    simpa [P] using h
  have hNpos : 0 < N := by
    change 0 < Real.sqrt P
    rw [Real.sqrt_pos]
    exact hSpos
  have hN_sq : N ^ 2 = P := by
    change (Real.sqrt P) ^ 2 = P
    rw [Real.sq_sqrt hSpos.le]
  have hU := evolution_normSq (I := I) g V Q (t := t) x hRF hVderiv hVsm hgVV
  have hNderiv : HasDerivAt (fun r : ℝ => normAt (I := I) g V r x)
      ((A - 2 * F + 2 * B) / (2 * N)) t := by
    have hne' : (g t).inner x (V t x) (V t x) ≠ 0 := ne_of_gt hSpos
    have h := hasDerivAt_normAt (I := I) g V hU hne'
    simpa [A, F, B, N, u, normAt] using h
  have hu_mdiff : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ, ℝ) u y := by
    filter_upwards with y
    exact hgVV.mdifferentiableAt (by simp)
  have hgrad_mdiff : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (g t) u y) x := by
    have h := gradFun_contMDiff_total (I := I) (g t) hgVV
    exact (h x).mdifferentiableAt (by simp)
  have hlap : laplacian (I := I) (leviCivitaConnection (I := I) (g t)) (g t)
        (fun y : M => Real.sqrt (u y)) x =
      A / (2 * N) - K / (4 * N ^ 3) := by
    have h := laplacian_sqrt (I := I) (g t) (u := u) (x := x) hSpos hu_mdiff hgrad_mdiff
    have hsqrt : Real.sqrt (u x) = N := by rfl
    rw [h, hsqrt, laplacian_levi_eq (I := I) (g t) hgVV x]
    simp only [A, K, P, N]
    ring
  have hKato : K ≤ 4 * P * F := by
    have h := kato_inner_self (I := I) (g t) (V := V t) hVsm x
    simpa [K, P, F, u] using h
  have hCS : B ≤ N * Qn := by
    have h := DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt
      (I := I) (g t) x (V t x) (Q t x)
    exact (le_abs_self _).trans (by simpa [B, N, Qn, P] using h)
  have hmain : (A - 2 * F + 2 * B) / (2 * N) ≤
      A / (2 * N) - K / (4 * N ^ 3) + Qn := by
    have hNne : N ≠ 0 := ne_of_gt hNpos
    have hFnonneg : 0 ≤ F := by
      simpa [F] using frobeniusSq_grad_vector_nonneg (I := I) (g t) (V t) x
    have hKato' : K ≤ 4 * N ^ 2 * F := by nlinarith [hKato, hN_sq]
    field_simp [hNne]
    nlinarith [hKato', hCS, hN_sq, hNpos, hFnonneg]
  refine ⟨(A - 2 * F + 2 * B) / (2 * N), hNderiv, ?_⟩
  rw [show (fun y : M => normAt (I := I) g V t y) = fun y => Real.sqrt (u y) from rfl]
  rw [hlap]
  exact hmain

/-- The `L^∞` norm of `V(t)` with respect to `g(t)`: the supremum of `|V(t)|`
over the closed manifold `M`. -/
noncomputable def linftyNormAt (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b) (t : ℝ) : ℝ :=
  sSup (Set.range (fun x : M => normAt (I := I) g V t x))

omit [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ E] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- On a compact manifold the supremum defining `linftyNormAt` is attained, hence
dominates every pointwise value. -/
theorem normAt_le_linftyNormAt
    [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b) (t : ℝ)
    (hcont : Continuous (fun x : M => normAt (I := I) g V t x)) (x : M) :
    normAt (I := I) g V t x ≤ linftyNormAt (I := I) g V t := by
  have hcomp : IsCompact (Set.range (fun x : M => normAt (I := I) g V t x)) :=
    isCompact_range hcont
  exact le_csSup hcomp.bddAbove (Set.mem_range_self x)

omit [SigmaCompactSpace M] in
/-- The `L^∞` form of the maximum principle, with the initial supremum as the
constant: `‖V(t)‖_{L^∞(g(t))} ≤ ‖V(0)‖_{L^∞(g(0))}` for all `t ∈ [0,T]`. -/
theorem normAt_le_initial_linfty
    [CompactSpace M] [Nonempty M]
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b)
    {T : ℝ} (hT : 0 ≤ T)
    (hRF : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y)
        (-2 * ricciTensor (I := I) (g t) x X Y) t)
    (hVderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      HasDerivAt (fun r : ℝ => V r x)
        (connLaplacianVector (I := I) (g t) (V t) x +
          ricciSharp (I := I) (g t) x (V t x)) t)
    (hVsm : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (V t)))
    (hUslice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => (g t).inner x (V t x) (V t x)))
    (hUjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    (hUcont : ContinuousOn
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    (hcont : Continuous (fun x : M => normAt (I := I) g V 0 x)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : M,
      normAt (I := I) g V t x ≤ linftyNormAt (I := I) g V 0 := by
  have hbdd : BddAbove (Set.range (fun x : M => normAt (I := I) g V 0 x)) :=
    (isCompact_range hcont).bddAbove
  have hC : 0 ≤ linftyNormAt (I := I) g V 0 := by
    have hx : normAt (I := I) g V 0 (Classical.arbitrary M) ≤
        linftyNormAt (I := I) g V 0 :=
      le_csSup hbdd (Set.mem_range_self (Classical.arbitrary M))
    exact le_trans (Real.sqrt_nonneg _) hx
  have hinit : ∀ x : M, (g 0).inner x (V 0 x) (V 0 x) ≤
      (linftyNormAt (I := I) g V 0) ^ 2 := by
    intro x
    have hx : normAt (I := I) g V 0 x ≤ linftyNormAt (I := I) g V 0 :=
      le_csSup hbdd (Set.mem_range_self x)
    rw [← normAt_sq (I := I) (g := g) (V := V) (t := 0) x]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  exact normAt_le_initial (I := I) g V hT (linftyNormAt (I := I) g V 0) hC
    hRF hVderiv hVsm hUslice hUjoint hUcont hinit


omit [SigmaCompactSpace M] in
/-- The `L^∞` form of the maximum principle, started at an arbitrary time `t₀`:
`‖V(t)‖_{L^∞(g(t))} ≤ ‖V(t₀)‖_{L^∞(g(t₀))}` for all `t ∈ [t₀,T]`. -/
theorem normAt_le_initial_linfty_from
    [CompactSpace M] [Nonempty M]
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b)
    {t₀ T : ℝ} (hT : t₀ ≤ T)
    (hRF : ∀ t ∈ Set.Ioo t₀ T, ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y)
        (-2 * ricciTensor (I := I) (g t) x X Y) t)
    (hVderiv : ∀ t ∈ Set.Ioo t₀ T, ∀ x : M,
      HasDerivAt (fun r : ℝ => V r x)
        (connLaplacianVector (I := I) (g t) (V t) x +
          ricciSharp (I := I) (g t) x (V t x)) t)
    (hVsm : ∀ t ∈ Set.Ioo t₀ T,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (V t)))
    (hUslice : ∀ t ∈ Set.Icc t₀ T,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => (g t).inner x (V t x) (V t x)))
    (hUjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Ioo t₀ T ×ˢ (Set.univ : Set M)))
    (hUcont : ContinuousOn
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Icc t₀ T ×ˢ (Set.univ : Set M)))
    (hcont : Continuous (fun x : M => normAt (I := I) g V t₀ x)) :
    ∀ t ∈ Set.Icc t₀ T, ∀ x : M,
      normAt (I := I) g V t x ≤ linftyNormAt (I := I) g V t₀ := by
  have hbdd : BddAbove (Set.range (fun x : M => normAt (I := I) g V t₀ x)) :=
    (isCompact_range hcont).bddAbove
  have hC : 0 ≤ linftyNormAt (I := I) g V t₀ := by
    have hx : normAt (I := I) g V t₀ (Classical.arbitrary M) ≤
        linftyNormAt (I := I) g V t₀ :=
      le_csSup hbdd (Set.mem_range_self (Classical.arbitrary M))
    exact le_trans (Real.sqrt_nonneg _) hx
  have hinit : ∀ x : M, (g t₀).inner x (V t₀ x) (V t₀ x) ≤
      (linftyNormAt (I := I) g V t₀) ^ 2 := by
    intro x
    have hx : normAt (I := I) g V t₀ x ≤ linftyNormAt (I := I) g V t₀ :=
      le_csSup hbdd (Set.mem_range_self x)
    rw [← normAt_sq (I := I) (g := g) (V := V) (t := t₀) x]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  exact normAt_le_initial_from (I := I) g V hT (linftyNormAt (I := I) g V t₀) hC
    hRF hVderiv hVsm hUslice hUjoint hUcont hinit


omit [SigmaCompactSpace M] in
/-- The `L^∞` comparison at the level of the supremum itself:
`‖V(t)‖_{L^∞(g(t))} ≤ ‖V(0)‖_{L^∞(g(0))}`.  This upgrades the pointwise bound
`normAt_le_initial_linfty` to an inequality of the `sSup` norms. -/
theorem linftyNormAt_le_initial_linfty
    [CompactSpace M] [Nonempty M]
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b)
    {T : ℝ} (hT : 0 ≤ T)
    (hRF : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y)
        (-2 * ricciTensor (I := I) (g t) x X Y) t)
    (hVderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      HasDerivAt (fun r : ℝ => V r x)
        (connLaplacianVector (I := I) (g t) (V t) x +
          ricciSharp (I := I) (g t) x (V t x)) t)
    (hVsm : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (V t)))
    (hUslice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => (g t).inner x (V t x) (V t x)))
    (hUjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    (hUcont : ContinuousOn
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    (hcont : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Continuous (fun x : M => normAt (I := I) g V t x)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      linftyNormAt (I := I) g V t ≤ linftyNormAt (I := I) g V 0 := by
  intro t ht
  have hpt : ∀ x : M, normAt (I := I) g V t x ≤ linftyNormAt (I := I) g V 0 :=
    normAt_le_initial_linfty (I := I) g V hT hRF hVderiv hVsm hUslice hUjoint hUcont
      (hcont 0 (Set.left_mem_Icc.mpr hT)) t ht
  exact csSup_le (s := Set.range (fun x : M => normAt (I := I) g V t x))
    ⟨normAt (I := I) g V t (Classical.arbitrary M), ⟨Classical.arbitrary M, rfl⟩⟩
    (fun y hy => by
      rcases hy with ⟨x, rfl⟩
      exact hpt x)

omit [SigmaCompactSpace M] in
/-- The `L^∞` comparison at the level of the supremum itself, started at an arbitrary
time `t₀`: `‖V(t)‖_{L^∞(g(t))} ≤ ‖V(t₀)‖_{L^∞(g(t₀))}` for all `t ∈ [t₀,T]`. -/
theorem linftyNormAt_le_initial_linfty_from
    [CompactSpace M] [Nonempty M]
    (g : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → Π b : M, TangentSpace I b)
    {t₀ T : ℝ} (hT : t₀ ≤ T)
    (hRF : ∀ t ∈ Set.Ioo t₀ T, ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y)
        (-2 * ricciTensor (I := I) (g t) x X Y) t)
    (hVderiv : ∀ t ∈ Set.Ioo t₀ T, ∀ x : M,
      HasDerivAt (fun r : ℝ => V r x)
        (connLaplacianVector (I := I) (g t) (V t) x +
          ricciSharp (I := I) (g t) x (V t x)) t)
    (hVsm : ∀ t ∈ Set.Ioo t₀ T,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (V t)))
    (hUslice : ∀ t ∈ Set.Icc t₀ T,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => (g t).inner x (V t x) (V t x)))
    (hUjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Ioo t₀ T ×ˢ (Set.univ : Set M)))
    (hUcont : ContinuousOn
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.1 q.2) (V q.1 q.2))
      (Set.Icc t₀ T ×ˢ (Set.univ : Set M)))
    (hcont : ∀ t ∈ Set.Icc t₀ T,
      Continuous (fun x : M => normAt (I := I) g V t x)) :
    ∀ t ∈ Set.Icc t₀ T,
      linftyNormAt (I := I) g V t ≤ linftyNormAt (I := I) g V t₀ := by
  intro t ht
  have hpt : ∀ x : M, normAt (I := I) g V t x ≤ linftyNormAt (I := I) g V t₀ :=
    normAt_le_initial_linfty_from (I := I) g V hT hRF hVderiv hVsm hUslice hUjoint hUcont
      (hcont t₀ (Set.left_mem_Icc.mpr hT)) t ht
  exact csSup_le (s := Set.range (fun x : M => normAt (I := I) g V t x))
    ⟨normAt (I := I) g V t (Classical.arbitrary M), ⟨Classical.arbitrary M, rfl⟩⟩
    (fun y hy => by
      rcases hy with ⟨x, rfl⟩
      exact hpt x)


/-! ## Concrete curvature sign instantiation -/

/-- The Riemann component array in the convention of the project paper
`paper/generic-type-i.tex:602`, where `g^{kl} R_{ikjl} = Ric_{ij}`.  It is the negative
of DGprod's `rm04Comp`, which is `g(e_l, riemannOp e_i e_j e_k)`.  The trace identity
`paperRiemannComp_trace` verifies the paper's relation in an orthonormal frame. -/
noncomputable def paperRiemannComp (g : SmoothRiemannianMetric I M)
    (frame : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x)
    (x : M) (i j k l : Fin (Module.finrank ℝ E)) : ℝ :=
  - rm04Comp (I := I) (metricRm04 (I := I) g) frame x i j k l

omit [SigmaCompactSpace M] in
/-- The paper's trace relation `g^{kl} R_{ikjl} = Ric_{ij}` for the component array
`paperRiemannComp`, in an orthonormal frame.  This is a concrete DGprod-instantiated
check: `rm04Comp = g(e_l, R(e_i,e_j)e_k)` and
`∑_k g(R(e_k,e_i)e_j,e_k) = Ric_{ij}`. -/
theorem paperRiemannComp_trace
    (g : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    (∑ k : Fin (Module.finrank ℝ E),
        paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x i k j k) =
      ricciTensor (I := I) g x (smoothOrthoFrame (I := I) g x i x)
        (smoothOrthoFrame (I := I) g x j x) := by
  have h := smoothOrthoFrame_riemannOp_trace_eq_ricci (I := I) g x
    (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x)
  rw [← h]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold paperRiemannComp rm04Comp
  rw [metricRm04_apply]
  change - metricRm04StandardAt (I := I) g x
      (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x k x)
      (smoothOrthoFrame (I := I) g x j x) (smoothOrthoFrame (I := I) g x k x) =
    g.inner x
      (riemannOp (leviCivitaConnection (I := I) g) x
        (smoothOrthoFrame (I := I) g x k x) (smoothOrthoFrame (I := I) g x i x)
        (smoothOrthoFrame (I := I) g x j x))
      (smoothOrthoFrame (I := I) g x k x)
  rw [DifferentialGeometry.eq_inner_riem (I := I) g x
    (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x k x)
    (smoothOrthoFrame (I := I) g x j x)]
  rw [g.symm x (smoothOrthoFrame (I := I) g x k x)
    (riemannOp (leviCivitaConnection (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
      (smoothOrthoFrame (I := I) g x k x) (smoothOrthoFrame (I := I) g x j x))]
  rw [riemannOp_swap (leviCivitaConnection (I := I) g) x
    (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x k x)
    (smoothOrthoFrame (I := I) g x j x)]
  simp only [map_neg, neg_apply, neg_neg]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
/-- The concrete instantiation of the sign comparison: DGprod's `lichnerowiczLaplacian`
with the `rm04Comp` components equals Brendle's displayed formula with the
`paperRiemannComp` components (the convention `g^{kl} R_{ikjl} = Ric_{ij}`), in an
orthonormal frame. -/
theorem lichnerowiczLaplacian_eq_paper
    (g : SmoothRiemannianMetric I M) (h : Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) (x : M)
    (roughLap : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
    (hSymm : ∀ a b : Fin (Module.finrank ℝ E),
      h x (vec2 (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x)) =
        h x (vec2 (smoothOrthoFrame (I := I) g x b x) (smoothOrthoFrame (I := I) g x a x)))
    (i j : Fin (Module.finrank ℝ E)) :
    brendleLichnerowiczLaplacian (paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x)
        (fun a b => if a = b then (1 : ℝ) else 0)
        (fun a b => ricciTensor (I := I) g x (smoothOrthoFrame (I := I) g x a x)
          (smoothOrthoFrame (I := I) g x b x))
        (fun a b => h x (vec2 (smoothOrthoFrame (I := I) g x a x)
          (smoothOrthoFrame (I := I) g x b x)))
        (fun a b => h x (vec2 (smoothOrthoFrame (I := I) g x a x)
          (smoothOrthoFrame (I := I) g x b x)))
        roughLap i j =
      lichnerowiczLaplacian
        (fun i k j l => rm04Comp (I := I) (metricRm04 (I := I) g) (smoothOrthoFrame (I := I) g x)
          x i k j l)
        (fun a b => if a = b then (1 : ℝ) else 0)
        (fun a b => ricciTensor (I := I) g x (smoothOrthoFrame (I := I) g x a x)
          (smoothOrthoFrame (I := I) g x b x))
        (fun a b => h x (vec2 (smoothOrthoFrame (I := I) g x a x)
          (smoothOrthoFrame (I := I) g x b x)))
        (fun a b => h x (vec2 (smoothOrthoFrame (I := I) g x a x)
          (smoothOrthoFrame (I := I) g x b x)))
        roughLap i j := by
  refine lichnerowiczLaplacian_eq_brendle _ _ _ _ _ _ _ ?_ hSymm i j
  intro a b c d
  simp [paperRiemannComp]

end Linearized
end RicciFlow
end DifferentialGeometry
