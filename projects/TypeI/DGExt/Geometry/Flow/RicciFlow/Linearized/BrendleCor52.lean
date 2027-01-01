/-
Copyright (c) 2026 GenericTypeI project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DGExt.Geometry.Flow.RicciFlow.Linearized.LieDerivative
public import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis
public import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Formula
public import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Pointwise
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.TensorField.Algebra.Contraction
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
public import Mathlib.Tactic

/-!
# Brendle, Proposition 5.1 and Corollary 5.2

This file formalises the component identities behind S. Brendle,
*Ancient solutions to the Ricci flow in dimension 3*, Acta Math. 225 (2020),
Proposition 5.1 and Corollary 5.2 (`sources/B/src-1811.02559v3/main.tex`,
lines 1316--1391).

The paper uses an orthonormal frame at a point and the component arrays
`Rm i j k l`, `Ric i j`, `V i`, the first three covariant derivatives of `V`,
and the first derivatives of `Rm` and `Ric`.  All Laplacians here are the
positive-trace Laplacians `ΔV_i = ∑ k, D2V i k k` and
`Δh_{ij} = ∑ k, (D3V i j k k + D3V j i k k)`, matching the paper's
`Z = ΔV + Ric(V)` display.  The file isolates the local
identities in the structure `BrendleJetData`: the Ricci trace of `Rm`, the
Ricci commutation identities for `V` and `DV`, the derivative of the latter,
the trace derivative of `DRic`, the contracted second Bianchi identity, the
algebraic first Bianchi identity for `DRm`, and the full differential second
Bianchi identity for `DRm`.

The main *algebraic* statements are proved for an arbitrary finite index type:

* `static_identity`: `Δ_L (L_V g) = L_{ΔV + Ric(V)} g - 2 L_V Ric`;
* `prop51_algebra_of_chainRule` (conditional):
  `∂_t (L_V g) - Δ_L (L_V g) = L_{∂_t V - ΔV - Ric(V)} g`, taking the chain
  rule as the explicit hypothesis `hchain`;
* `cor52_algebra_of_chainRule` (conditional): if the chain rule holds with
  `∂_t V = ΔV + Ric(V)`, then `∂_t (L_V g) = Δ_L (L_V g)`.

The file also contains a geometric wrapper.  For a Riemannian metric `g`, a
smooth vector field `V`, and a point `x`, it defines the component projections
`brendleRmComp`, `brendleVComp`, `brendleDVComp`, `brendleHComp`, and
`brendleZComp` using DGprod's `paperRiemannComp`, the orthonormal frame
`smoothOrthoFrame`, the Levi-Civita connection, `connLaplacianVector`, and
`ricciTensor`.  The structure `GeometricJetData` records a `BrendleJetData`
whose `Rm`, `Ric`, `V`, `DV`, and `Z` components agree with these geometric
projections.  For such a realization it is proved that `J.h` is the
`lieDerivMetric` of `V` in the orthonormal frame (`h_eq_lieDeriv`,
`h_eq_lieDerivMetric`) and that `J.lich` is DGprod's geometric
`lichnerowiczLaplacian` (`lich_eq_lichnerowiczLaplacian`,
`lichnerowicz_identity`).  The Euclidean metric with the zero vector field
provides a concrete realization (`euclideanZeroJet`).

What is **not** proved here is the geometric construction of the full jet:
the Ricci commutation and Bianchi fields of `BrendleJetData`, the identification
`Z = ΔV + Ric(V)` with `brendleZForm`, and the time chain rule for a family of
metrics and vector fields.  Those remain explicit hypotheses or fields; see
`the project notes`.  The flat case (`flat_static`) and the zero jet (`zeroJet_static`)
are consistency checks.  The full differential second Bianchi identity is a
true identity of a Riemannian curvature jet; it is needed for the cancellation
of the `V`-coefficient in dimensions at least four.  In dimension three it is
equivalent to the contracted second Bianchi identity already present in
`BrendleJetData`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry
namespace RicciFlow
namespace Linearized

variable {Idx : Type*} [Fintype Idx]

/-- The local jet data used in Brendle, Proposition 5.1.  All arrays are
components in an orthonormal frame at a point; `D2V i j k` is `D_k D_j V_i`,
`D3V i j k l` is `D_l D_k D_j V_i`, `DRic i j k` is `D_k Ric i j`, and
`DRm i j k l m` is `D_m Rm i j k l`.  The field `second_bianchi` is the
algebraic first Bianchi identity for `DRm` (the derivative of the first
Bianchi identity of `Rm`), and `second_bianchi_diff` is the differential
second Bianchi identity
`∇_e Rm_{abcd} + ∇_c Rm_{abde} + ∇_d Rm_{abec} = 0`. -/
structure BrendleJetData (Idx : Type*) [Fintype Idx] where
  Rm : Idx → Idx → Idx → Idx → ℝ
  Ric : Idx → Idx → ℝ
  V : Idx → ℝ
  DV : Idx → Idx → ℝ
  D2V : Idx → Idx → Idx → ℝ
  D3V : Idx → Idx → Idx → Idx → ℝ
  DRic : Idx → Idx → Idx → ℝ
  DRm : Idx → Idx → Idx → Idx → Idx → ℝ
  ricci_trace : ∀ i j : Idx, Ric i j = ∑ k : Idx, Rm i k j k
  ricci_symm : ∀ i j : Idx, Ric i j = Ric j i
  rm_antisym_first : ∀ i j k l : Idx, Rm i j k l = - Rm j i k l
  rm_antisym_second : ∀ i j k l : Idx, Rm i j k l = - Rm i j l k
  rm_pair_symm : ∀ i j k l : Idx, Rm i j k l = Rm k l i j
  drm_antisym_first : ∀ i j k l m : Idx, DRm i j k l m = - DRm j i k l m
  drm_antisym_second : ∀ i j k l m : Idx, DRm i j k l m = - DRm i j l k m
  drm_pair_symm : ∀ i j k l m : Idx, DRm i j k l m = DRm k l i j m
  ricci_comm_V : ∀ i j k : Idx,
    D2V i j k - D2V i k j = -∑ m : Idx, Rm j k i m * V m
  ricci_comm_DV : ∀ i j k l : Idx,
    D3V i j k l - D3V i j l k =
      (∑ m : Idx, Rm k l i m * DV m j) +
        ∑ m : Idx, Rm k l j m * DV i m
  ricci_comm_D2V : ∀ i j k : Idx,
    D3V i k k j - D3V i j k k =
      -(2 * (∑ m : Idx, Rm k j i m * DV m k) +
        (∑ m : Idx, Rm k j k m * DV i m) +
          ∑ m : Idx, DRm k j i m k * V m)
  ricci_trace_deriv : ∀ i j k : Idx,
    DRic i j k = ∑ m : Idx, DRm i m j m k
  contracted_bianchi : ∀ j : Idx,
    (∑ k : Idx, DRic k j k) = (1 / 2 : ℝ) * ∑ a : Idx, DRic a a j
  second_bianchi : ∀ a b c d e : Idx,
    DRm a b c d e + DRm b c a d e + DRm c a b d e = 0
  second_bianchi_diff : ∀ a b c d e : Idx,
    DRm a b c d e + DRm a b d e c + DRm a b e c d = 0

namespace BrendleJetData

variable (J : BrendleJetData Idx)

/-- `h = L_V g`, componentwise `h_{ij} = D_j V_i + D_i V_j` (source line 1326). -/
def h (i j : Idx) : ℝ := J.DV i j + J.DV j i

/-- The rough Laplacian `Δ h_{ij} = ∑_k D_k D_k h_{ij}` (positive trace,
source line 1321). -/
def roughLapH (i j : Idx) : ℝ :=
  ∑ k : Idx, (J.D3V i j k k + J.D3V j i k k)

/-- `ΔV_i = ∑_k D_k D_k V_i` (positive trace, source lines 1326 and 1330). -/
def lapV (i : Idx) : ℝ := ∑ k : Idx, J.D2V i k k

/-- Brendle's `Z = ΔV + Ric(V)` (source lines 1326 and 1330--1332). -/
def Z (i : Idx) : ℝ := J.lapV i + ∑ k : Idx, J.Ric i k * J.V k

/-- `L_Z g`, componentwise `D_j Z_i + D_i Z_j` (source line 1327). -/
def lzG (i j : Idx) : ℝ :=
  ((∑ k : Idx, J.D3V i k k j) + (∑ k : Idx, J.DRic i k j * J.V k) +
      ∑ k : Idx, J.Ric i k * J.DV k j) +
    ((∑ k : Idx, J.D3V j k k i) + (∑ k : Idx, J.DRic j k i * J.V k) +
      ∑ k : Idx, J.Ric j k * J.DV k i)

/-- The Lichnerowicz Laplacian of `h = L_V g` (source line 1321). -/
def lich (i j : Idx) : ℝ :=
  J.roughLapH i j +
    2 * (∑ k : Idx, ∑ l : Idx, J.Rm i k j l * J.h k l) -
      (∑ k : Idx, J.Ric i k * J.h k j) -
        ∑ k : Idx, J.Ric j k * J.h k i

/-- The Lie derivative of `Ric` along `V`, componentwise (source line 1327). -/
def lvRic (i j : Idx) : ℝ :=
  (∑ k : Idx, J.V k * J.DRic i j k) +
    (∑ k : Idx, J.Ric k j * J.DV k i) +
      ∑ k : Idx, J.Ric i k * J.DV k j

/-- The static identity of Brendle, Proposition 5.1 (second display, source
line 1327), in components: `Δ_L (L_V g) = L_Z g - 2 L_V Ric`, `Z = ΔV + Ric(V)`. -/
def StaticIdentity : Prop :=
  ∀ i j : Idx, J.lich i j = J.lzG i j - 2 * J.lvRic i j

/-- The Ricci trace in the orientation needed below: `∑ k, Rm k j k m = Ric j m`,
obtained from `ricci_trace` by the antisymmetries of `Rm`. -/
theorem sum_rm_kjkm (j m : Idx) : (∑ k : Idx, J.Rm k j k m) = J.Ric j m := by
  rw [J.ricci_trace j m]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [J.rm_antisym_first k j k m, J.rm_antisym_second j k k m]
  ring

/-- The trace commutation identity for `D²V`, solved for `D3V i j k k`:
`D_k D_k D_j V_i = D_j D_k D_k V_i` plus the Ricci commutation terms.  This is
`ricci_comm_D2V` rearranged. -/
theorem D3_trace_ij (i j k : Idx) :
    J.D3V i j k k =
      J.D3V i k k j +
        (2 * (∑ m : Idx, J.Rm k j i m * J.DV m k) +
          (∑ m : Idx, J.Rm k j k m * J.DV i m) +
            ∑ m : Idx, J.DRm k j i m k * J.V m) := by
  have h := J.ricci_comm_D2V i j k
  linarith

/-- A symmetry of `Rm` used in the Bianchi cancellation:
`Rm k j k i = Rm i k j k`. -/
theorem rm_kjki (i j k : Idx) : J.Rm k j k i = J.Rm i k j k := by
  have h1 : J.Rm k j k i = - J.Rm j k k i := by rw [J.rm_antisym_first]
  have h2 : J.Rm j k k i = - J.Rm j k i k := by rw [J.rm_antisym_second]
  have h3 : J.Rm j k i k = J.Rm i k j k := by rw [J.rm_pair_symm]
  linarith

/-- A symmetry of `Rm` used in the Bianchi cancellation:
`Rm k i k j = Rm i k j k`. -/
theorem rm_kikj (i j k : Idx) : J.Rm k i k j = J.Rm i k j k := by
  have h1 : J.Rm k i k j = - J.Rm i k k j := by rw [J.rm_antisym_first]
  have h2 : J.Rm i k k j = - J.Rm i k j k := by rw [J.rm_antisym_second]
  linarith

/-- The analogue of `rm_kjki` for the derivative of `Rm`, with an arbitrary
derivative direction. -/
theorem drm_kjki (i j k e : Idx) : J.DRm k j k i e = J.DRm i k j k e := by
  have h1 : J.DRm k j k i e = - J.DRm j k k i e := by rw [J.drm_antisym_first]
  have h2 : J.DRm j k k i e = - J.DRm j k i k e := by rw [J.drm_antisym_second]
  have h3 : J.DRm j k i k e = J.DRm i k j k e := by rw [J.drm_pair_symm]
  linarith

/-- The analogue of `rm_kikj` for the derivative of `Rm`. -/
theorem drm_kikj (i j k e : Idx) : J.DRm k i k j e = J.DRm i k j k e := by
  have h1 : J.DRm k i k j e = - J.DRm i k k j e := by rw [J.drm_antisym_first]
  have h2 : J.DRm i k k j e = - J.DRm i k j k e := by rw [J.drm_antisym_second]
  linarith

/-- The coefficient of `V m` in the residual vanishes by the differential
second Bianchi identity.  Each summand is a combination of the two Bianchi
identities `B k j k i m` and `B k i k j m`, and the remaining terms cancel by
the symmetries of `Rm`. -/
theorem V_coefficient_zero (i j m : Idx) :
    (∑ k : Idx, (J.DRm k j i m k + J.DRm k i j m k -
      J.DRm i k m k j - J.DRm j k m k i + 2 * J.DRm i k j k m)) = 0 := by
  refine Finset.sum_eq_zero (fun k _ => ?_)
  have h1 := J.second_bianchi_diff k j k i m
  have h2 := J.second_bianchi_diff k i k j m
  have h1' : J.DRm k j i m k = -J.DRm k j k i m - J.DRm k j m k i := by
    linarith
  have h2' : J.DRm k i j m k = -J.DRm k i k j m - J.DRm k i m k j := by
    linarith
  rw [h1', h2']
  rw [J.drm_kjki i j k, J.drm_kikj i j k]
  rw [J.drm_antisym_first j k m k i, J.drm_antisym_first i k m k j]
  ring

/-- The `DV` part of the residual with both curvature indices free:
`∑ Rm x j i y DV y x * 2 + ∑ Rm x i j y DV y x * 2
 + ∑ Rm i x j y DV x y * 2 + ∑ Rm i x j y DV y x * 2`
vanishes by the antisymmetries and pair symmetry of `Rm`. -/
theorem DV_group_zero (i j : Idx) :
    (∑ x : Idx, ∑ x_1 : Idx, J.Rm x j i x_1 * J.DV x_1 x * 2) +
      (∑ x : Idx, ∑ x_1 : Idx, J.Rm x i j x_1 * J.DV x_1 x * 2) +
        (∑ x : Idx, ∑ x_1 : Idx, J.Rm i x j x_1 * J.DV x x_1 * 2) +
          (∑ x : Idx, ∑ x_1 : Idx, J.Rm i x j x_1 * J.DV x_1 x * 2) = 0 := by
  have h1 : (∑ x : Idx, ∑ x_1 : Idx, J.Rm x j i x_1 * J.DV x_1 x * 2) =
      ∑ p : Idx, ∑ q : Idx, J.Rm q j i p * J.DV p q * 2 := by
    rw [Finset.sum_comm]
  have h2 : (∑ x : Idx, ∑ x_1 : Idx, J.Rm x i j x_1 * J.DV x_1 x * 2) =
      ∑ p : Idx, ∑ q : Idx, J.Rm q i j p * J.DV p q * 2 := by
    rw [Finset.sum_comm]
  have h3 : (∑ x : Idx, ∑ x_1 : Idx, J.Rm i x j x_1 * J.DV x x_1 * 2) =
      ∑ p : Idx, ∑ q : Idx, J.Rm i p j q * J.DV p q * 2 := rfl
  have h4 : (∑ x : Idx, ∑ x_1 : Idx, J.Rm i x j x_1 * J.DV x_1 x * 2) =
      ∑ p : Idx, ∑ q : Idx, J.Rm i q j p * J.DV p q * 2 := by
    rw [Finset.sum_comm]
  have h13 : (∑ p : Idx, ∑ q : Idx, J.Rm q j i p * J.DV p q * 2) +
      (∑ p : Idx, ∑ q : Idx, J.Rm i p j q * J.DV p q * 2) = 0 := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro q _
    have h : J.Rm i p j q = J.Rm j q i p := by rw [J.rm_pair_symm]
    have h' : J.Rm q j i p + J.Rm j q i p = 0 := by
      have hh := J.rm_antisym_first q j i p
      linarith
    rw [h]
    linear_combination (J.DV p q * 2) * h'
  have h24 : (∑ p : Idx, ∑ q : Idx, J.Rm q i j p * J.DV p q * 2) +
      (∑ p : Idx, ∑ q : Idx, J.Rm i q j p * J.DV p q * 2) = 0 := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro q _
    have h : J.Rm i q j p = - J.Rm q i j p := by rw [J.rm_antisym_first]
    rw [h]
    ring
  rw [h1, h2, h3, h4]
  linear_combination h13 + h24

/-- The `V` part of the residual vanishes by the differential second Bianchi
identity, after rewriting the Ricci derivatives by their `DRm` traces. -/
theorem V_group_zero (i j : Idx) :
    (∑ x : Idx, ∑ y : Idx, J.DRm x j i y x * J.V y) +
      (∑ x : Idx, ∑ y : Idx, J.DRm x i j y x * J.V y) -
        (∑ x : Idx, ∑ y : Idx, J.DRm i y x y j * J.V x) -
          (∑ x : Idx, ∑ y : Idx, J.DRm j y x y i * J.V x) +
            (∑ x : Idx, ∑ y : Idx, J.V x * J.DRm i y j y x * 2) = 0 := by
  have h1 : (∑ x : Idx, ∑ y : Idx, J.DRm x j i y x * J.V y) =
      ∑ y : Idx, J.V y * ∑ x : Idx, J.DRm x j i y x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  have h2 : (∑ x : Idx, ∑ y : Idx, J.DRm x i j y x * J.V y) =
      ∑ y : Idx, J.V y * ∑ x : Idx, J.DRm x i j y x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  have h3 : (∑ x : Idx, ∑ y : Idx, J.DRm i y x y j * J.V x) =
      ∑ x : Idx, J.V x * ∑ y : Idx, J.DRm i y x y j := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  have h4 : (∑ x : Idx, ∑ y : Idx, J.DRm j y x y i * J.V x) =
      ∑ x : Idx, J.V x * ∑ y : Idx, J.DRm j y x y i := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  have h5 : (∑ x : Idx, ∑ y : Idx, J.V x * J.DRm i y j y x * 2) =
      ∑ x : Idx, J.V x * ∑ y : Idx, J.DRm i y j y x * 2 := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  rw [h1, h2, h3, h4, h5]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro y _
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  trans J.V y * (∑ x : Idx, (J.DRm x j i y x + J.DRm x i j y x -
      J.DRm i x y x j - J.DRm j x y x i + 2 * J.DRm i x j x y))
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  · rw [J.V_coefficient_zero i j y]
    ring

/-- **Brendle, Proposition 5.1** (static part): the Lichnerowicz Laplacian of
`L_V g` is `L_Z g - 2 L_V Ric`, where `Z = ΔV + Ric(V)`.  This is the component
form of `Δ_L (L_V g) = L_{ΔV + Ric(V)} g - 2 L_V Ric`. -/
theorem static_identity : J.StaticIdentity := by
  intro i j
  unfold lich lzG lvRic roughLapH h
  simp only [J.D3_trace_ij i j, J.D3_trace_ij j i]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf
  have hsum_j : (∑ x : Idx, ∑ x_1 : Idx, J.Rm x j x x_1 * J.DV i x_1) =
      ∑ x_1 : Idx, J.Ric j x_1 * J.DV i x_1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.sum_mul, J.sum_rm_kjkm j m]
  have hsum_i : (∑ x : Idx, ∑ x_1 : Idx, J.Rm x i x x_1 * J.DV j x_1) =
      ∑ x_1 : Idx, J.Ric i x_1 * J.DV j x_1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.sum_mul, J.sum_rm_kjkm i m]
  rw [hsum_j, hsum_i]
  rw [← sub_eq_zero]
  ring_nf
  have hRicSwap : (∑ x : Idx, J.Ric x j * J.DV x i) =
      ∑ x : Idx, J.Ric j x * J.DV x i := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [J.ricci_symm x j]
  rw [hRicSwap]
  simp only [Finset.sum_add_distrib]
  ring_nf
  simp only [J.ricci_trace_deriv, Finset.sum_mul, Finset.mul_sum]
  ring_nf
  linear_combination J.DV_group_zero i j + J.V_group_zero i j

/-- Explicit sign reconciliation for the packet's `+2 L_V Ric` typo.  The
paper-convention identity proved below has `-2 L_V Ric`; the packet's plus form
is a different statement and holds exactly when `L_V Ric` vanishes. -/
theorem static_identity_packet_plus_iff (J : BrendleJetData Idx) :
    (∀ i j : Idx, J.lich i j = J.lzG i j + 2 * J.lvRic i j) ↔
      ∀ i j : Idx, J.lvRic i j = 0 := by
  constructor
  · intro h i j
    have h1 := J.static_identity i j
    have h2 := h i j
    linarith
  · intro h i j
    rw [J.static_identity i j, h i j]
    ring

/-- The contracted second Bianchi identity written entirely in terms of `DRm`:
`∑ k, ∑ m, DRm k m j m k = (1/2) ∑ a, ∑ m, DRm a m a m j`.  It is the `DRm`
form of `contracted_bianchi`, obtained by substituting `ricci_trace_deriv`. -/
theorem contracted_bianchi_drm (j : Idx) :
    (∑ k : Idx, ∑ m : Idx, J.DRm k m j m k) =
      (1 / 2 : ℝ) * ∑ a : Idx, ∑ m : Idx, J.DRm a m a m j := by
  have h := J.contracted_bianchi j
  simpa only [J.ricci_trace_deriv] using h

/-- `h` is symmetric. -/
theorem h_symm (i j : Idx) : J.h i j = J.h j i := by
  unfold h
  ring

/-- The component definition `lich` is exactly Brendle's Lichnerowicz
Laplacian `brendleLichnerowiczLaplacian` from
`DGExt/Geometry/Flow/RicciFlow/Linearized/LieDerivative.lean`, evaluated with
the identity inverse metric of an orthonormal frame (`gInv = δ`) and with
`h` as both `h` and `hRaised`.  This records that the sign and index
conventions of this file agree with the DG component API. -/
theorem lich_eq_brendleLichnerowiczLaplacian [DecidableEq Idx] (i j : Idx) :
    J.lich i j =
      brendleLichnerowiczLaplacian J.Rm (fun a b => if a = b then (1 : ℝ) else 0)
        J.Ric J.h J.h J.roughLapH i j := by
  classical
  unfold lich brendleLichnerowiczLaplacian
  have hg : ∀ (a b : Idx),
      (∑ x : Idx, (if b = x then (1 : ℝ) else 0) * J.Ric a x) = J.Ric a b := by
    intro a b
    rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy
      have hby : ¬ b = y := fun h => hy h.symm
      simp [hby]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  simp only [hg]
  have h1 : (∑ l : Idx, J.Ric i l * J.h j l) = ∑ k : Idx, J.Ric i k * J.h k j := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [J.h_symm]
  have h2 : (∑ l : Idx, J.Ric j l * J.h i l) = ∑ k : Idx, J.Ric j k * J.h k i := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [J.h_symm]
  rw [h1, h2]

/-- `L_V Ric` is symmetric when `Ric` and `DRic` are. -/
theorem lvRic_symm (hRic : ∀ i j : Idx, J.Ric i j = J.Ric j i)
    (hDRic : ∀ i j k : Idx, J.DRic i j k = J.DRic j i k) (i j : Idx) :
    J.lvRic i j = J.lvRic j i := by
  unfold lvRic
  simp_rw [hDRic i j]
  have h1 : (∑ k : Idx, J.Ric k j * J.DV k i) =
      ∑ k : Idx, J.Ric j k * J.DV k i := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hRic k j]
  have h2 : (∑ k : Idx, J.Ric i k * J.DV k j) =
      ∑ k : Idx, J.Ric k i * J.DV k j := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hRic i k]
  rw [h1, h2]
  ring

/-- In a flat jet the static identity holds: all curvature and Ricci terms
vanish, and the two rough-Laplacian contractions agree by symmetry of the
third covariant derivative of `V`. -/
theorem flat_static
    (hRm : ∀ i j k l : Idx, J.Rm i j k l = 0)
    (hRic : ∀ i j : Idx, J.Ric i j = 0)
    (hDRic : ∀ i j k : Idx, J.DRic i j k = 0)
    (hD3swap12 : ∀ i j k l : Idx, J.D3V i j k l = J.D3V i k j l)
    (hD3swap23 : ∀ i j k l : Idx, J.D3V i j k l = J.D3V i j l k) :
    J.StaticIdentity := by
  intro i j
  have hsum : (∑ k : Idx, J.D3V i j k k) =
      ∑ k : Idx, J.D3V i k k j := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hD3swap12 i j k k, hD3swap23 i k j k]
  have hsum' : (∑ k : Idx, J.D3V j i k k) =
      ∑ k : Idx, J.D3V j k k i := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hD3swap12 j i k k, hD3swap23 j k i k]
  unfold lich lzG lvRic roughLapH h
  simp only [hRm, hRic, hDRic, zero_mul, Finset.sum_const_zero, mul_zero,
    add_zero, sub_zero]
  rw [Finset.sum_add_distrib, hsum, hsum']

/-- The zero jet: a concrete inhabitant of `BrendleJetData`, showing that the
flat-case theorem is not vacuous. -/
def zeroJet (Idx : Type*) [Fintype Idx] : BrendleJetData Idx where
  Rm := fun _ _ _ _ => 0
  Ric := fun _ _ => 0
  V := fun _ => 0
  DV := fun _ _ => 0
  D2V := fun _ _ _ => 0
  D3V := fun _ _ _ _ => 0
  DRic := fun _ _ _ => 0
  DRm := fun _ _ _ _ _ => 0
  ricci_trace := by intro i j; simp
  ricci_symm := by intro i j; simp
  rm_antisym_first := by intro i j k l; simp
  rm_antisym_second := by intro i j k l; simp
  rm_pair_symm := by intro i j k l; simp
  drm_antisym_first := by intro i j k l m; simp
  drm_antisym_second := by intro i j k l m; simp
  drm_pair_symm := by intro i j k l m; simp
  ricci_comm_V := by intro i j k; simp
  ricci_comm_DV := by intro i j k l; simp
  ricci_comm_D2V := by intro i j k; simp
  ricci_trace_deriv := by intro i j k; simp
  contracted_bianchi := by intro j; simp
  second_bianchi := by intro a b c d e; simp
  second_bianchi_diff := by intro a b c d e; simp

/-- The zero jet satisfies the static identity, by the flat-case theorem. -/
theorem zeroJet_static (Idx : Type*) [Fintype Idx] :
    (zeroJet Idx).StaticIdentity :=
  (zeroJet Idx).flat_static (by intro i j k l; rfl) (by intro i j; rfl)
    (by intro i j k; rfl) (by intro i j k l; rfl) (by intro i j k l; rfl)

end BrendleJetData

/-- **Conditional algebraic form of Brendle, Proposition 5.1** (not the paper
proposition).  `hDot` and
`DVdot` are arbitrary component arrays, and `hchain` is the *assumed* chain rule
`∂_t h = L_{∂_t V} g - 2 L_V Ric` along a Ricci flow.  The theorem performs only
the algebraic cancellation with `static_identity`; it does not construct
`hDot`/`DVdot` from a metric flow and does not derive `hchain`. -/
theorem prop51_algebra_of_chainRule (J : BrendleJetData Idx)
    (hDot DVdot : Idx → Idx → ℝ)
    (hchain : ∀ i j : Idx,
      hDot i j = (DVdot i j + DVdot j i) - 2 * J.lvRic i j)
    (i j : Idx) :
    hDot i j - J.lich i j = (DVdot i j + DVdot j i) - J.lzG i j := by
  rw [hchain i j, J.static_identity i j]
  ring

/-- **Conditional algebraic form of Brendle, Corollary 5.2** (not the paper
corollary).  `hDot` is an
arbitrary component array and `hchain` is the *assumed* chain rule with
`∂_t V = Z = ΔV + Ric(V)` substituted.  The PDE is not stated as a hypothesis on
an actual vector field here. -/
theorem cor52_algebra_of_chainRule (J : BrendleJetData Idx)
    (hDot : Idx → Idx → ℝ)
    (hchain : ∀ i j : Idx, hDot i j = J.lzG i j - 2 * J.lvRic i j)
    (i j : Idx) : hDot i j = J.lich i j := by
  rw [hchain i j, J.static_identity i j]

/-- The flat-case sanity check for `cor52_algebra_of_chainRule`: the flat hypotheses make the static
identity immediate, but the chain rule remains an explicit hypothesis. -/
theorem cor52_flat_algebra_of_chainRule (J : BrendleJetData Idx)
    (hDot : Idx → Idx → ℝ)
    (hchain : ∀ i j : Idx, hDot i j = J.lzG i j - 2 * J.lvRic i j)
    (hRm : ∀ i j k l : Idx, J.Rm i j k l = 0)
    (hRic : ∀ i j : Idx, J.Ric i j = 0)
    (hDRic : ∀ i j k : Idx, J.DRic i j k = 0)
    (hD3swap12 : ∀ i j k l : Idx, J.D3V i j k l = J.D3V i k j l)
    (hD3swap23 : ∀ i j k l : Idx, J.D3V i j k l = J.D3V i j l k)
    (i j : Idx) : hDot i j = J.lich i j := by
  rw [hchain i j,
    J.flat_static hRm hRic hDRic hD3swap12 hD3swap23 i j]

section Geometric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

/-- The component `R_{ijkl}` of Brendle's curvature tensor in the convention
`∑_k R_{ikjl} = Ric_{ij}`.  It is DGprod's `paperRiemannComp`, i.e. the negative
of `rm04Comp`, evaluated in the orthonormal frame `smoothOrthoFrame` at `x`.
This is the geometric meaning of `BrendleJetData.Rm` (source line 1321). -/
noncomputable def brendleRmComp (g : SmoothRiemannianMetric I M) (x : M)
    (i j k l : Fin (Module.finrank ℝ E)) : ℝ :=
  paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x i j k l

omit [I.Boundaryless] in
/-- The paper-convention curvature components are antisymmetric in the first
pair of indices.  This is the geometric form of `BrendleJetData.rm_antisym_first`
for `paperRiemannComp` (source line 1321). -/
theorem paperRm_antisym_first (g : SmoothRiemannianMetric I M) (x : M)
    (i j k l : Fin (Module.finrank ℝ E)) :
    paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x i j k l =
      -paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x j i k l := by
  unfold paperRiemannComp rm04Comp
  rw [metricRm04_apply, metricRm04At_inner, metricRm04At_inner]
  rw [riemannOp_swap (metricCov (I := I) g)]
  simp

omit [I.Boundaryless] in
/-- The paper-convention curvature components are antisymmetric in the second
pair of indices.  This is the geometric form of
`BrendleJetData.rm_antisym_second` (source line 1321). -/
theorem paperRm_antisym_second (g : SmoothRiemannianMetric I M) (x : M)
    (i j k l : Fin (Module.finrank ℝ E)) :
    paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x i j k l =
      -paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x i j l k := by
  unfold paperRiemannComp rm04Comp
  rw [metricRm04_apply, metricRm04At_inner, metricRm04At_inner]
  simp only [metricCov]
  have h := riemannOp_metric_skew (I := I) g x
    (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x)
    (smoothOrthoFrame (I := I) g x k x) (smoothOrthoFrame (I := I) g x l x)
  rw [g.symm x
    (((riemannOp (leviCivitaConnection (I := I) g) x)
      (smoothOrthoFrame (I := I) g x i x))
      (smoothOrthoFrame (I := I) g x j x)
      (smoothOrthoFrame (I := I) g x l x))
    (smoothOrthoFrame (I := I) g x k x)]
  ring_nf at h ⊢
  linarith

omit [I.Boundaryless] in
/-- The paper-convention curvature components have the pair symmetry
`R_{ijkl} = R_{klij}`.  This is the geometric form of
`BrendleJetData.rm_pair_symm` (source line 1321). -/
theorem paperRm_pair_symm (g : SmoothRiemannianMetric I M) (x : M)
    (i j k l : Fin (Module.finrank ℝ E)) :
    paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x i j k l =
      paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x k l i j := by
  unfold paperRiemannComp rm04Comp
  rw [metricRm04_apply, metricRm04At_inner, metricRm04At_inner]
  simp only [metricCov]
  rw [riemannOp_inner_pair_symm (I := I) g x]

/-- The Ricci trace of the paper-convention curvature components is the
geometric Ricci tensor.  This is the geometric form of
`BrendleJetData.ricci_trace` (source line 1321). -/
theorem paperRicciComp_trace [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    (∑ k : Fin (Module.finrank ℝ E),
        paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x i k j k) =
      ricciTensor (I := I) g x (smoothOrthoFrame (I := I) g x i x)
        (smoothOrthoFrame (I := I) g x j x) :=
  paperRiemannComp_trace (I := I) g x i j

omit [I.Boundaryless] in
/-- The geometric Ricci tensor is symmetric.  This is the geometric form of
`BrendleJetData.ricci_symm` (source line 1321). -/
theorem paperRicciComp_symm (g : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ricciTensor (I := I) g x (smoothOrthoFrame (I := I) g x i x)
        (smoothOrthoFrame (I := I) g x j x) =
      ricciTensor (I := I) g x (smoothOrthoFrame (I := I) g x j x)
        (smoothOrthoFrame (I := I) g x i x) :=
  ricciTensor_symm (I := I) g x _ _

/-- The covector component `V_i = g(V, e_i)` of a smooth vector field `V` in
the orthonormal frame at `x`; this is the geometric meaning of `BrendleJetData.V`
(source line 1326). -/
noncomputable def brendleVComp (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i : Fin (Module.finrank ℝ E)) : ℝ :=
  g.inner x (V x) (smoothOrthoFrame (I := I) g x i x)

/-- The one-form `V♭ = g(V, ·)` as a rank-one tensor field, obtained by
contracting the metric tensor field with the vector field `V`.  This is the
bridge needed to apply DGprod's one-form Ricci identity to `V`; it is the
geometric source of the components `BrendleJetData.V` and `DV` (source line
1326). -/
noncomputable def flatOneForm (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 :=
  contractTensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞)) 1 (metricTensorField (I := I) g) V

omit [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- Evaluation of `flatOneForm`: `V♭(W) = g(V, W)`. -/
theorem flatOneForm_apply (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (W : TangentSpace I x) :
    flatOneForm (I := I) g V x (fun _ : Fin 1 => W) = g.inner x (V x) W := by
  unfold flatOneForm contractTensor0SField contractTensor0SFieldFun
  change interiorProduct 1 x (V x) (metricTensorField (I := I) g x)
    (fun _ : Fin 1 => W) = g.inner x (V x) W
  rw [interior_product_apply, metricTensorField_apply]
  simp

namespace MetricJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity

/-- The covariant derivative of the one-form `V♭` as a rank-two tensor
field. -/
noncomputable def nabla (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
  totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 1
    (metricCov (I := I) g) (flatOneForm (I := I) g V)
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M) 1
      (metricCov (I := I) g) (metricCov_smooth (I := I) g)
      (flatOneForm (I := I) g V))

/-- The second covariant derivative components of `V♭`, in the orthonormal
frame: `D2 g V x i j k = (∇_k ∇_j V♭)(e_i)`. -/
noncomputable def D2 (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) : ℝ :=
  totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
    (metricCov (I := I) g) (nabla (I := I) g V) x
    (vec3 (smoothOrthoFrame (I := I) g x k x)
      (smoothOrthoFrame (I := I) g x j x)
      (smoothOrthoFrame (I := I) g x i x))

/- DGprod's one-form Ricci identity for `V♭`, written in the orthonormal
frame. -/
omit [I.Boundaryless] in
theorem ricci_identity_D2 (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    D2 (I := I) g V x i j k - D2 (I := I) g V x i k j =
      DifferentialGeometry.Tensor.RSTensor.curvatureAction0SAt (I := I)
        (metricRm13 (I := I) g)
        (flatOneForm (I := I) g V x)
        (smoothOrthoFrame (I := I) g x k x)
        (smoothOrthoFrame (I := I) g x j x)
        (fun _ : Fin 1 => smoothOrthoFrame (I := I) g x i x) := by
  have hsecond : SecondNablaRealizesAt (I := I) 1 (metricCov (I := I) g)
      (flatOneForm (I := I) g V) (nabla (I := I) g V) x
      (totalNabla0SFun (I := I) 2 (metricCov (I := I) g)
        (nabla (I := I) g V) x) := by
    refine ⟨?_, ?_⟩
    · intro y X slots
      simpa [nabla, totalNabla0S_apply] using
        totalNabla0SFun_apply_section (I := I) 1 (metricCov (I := I) g) X
          (flatOneForm (I := I) g V) y slots
    · intro X slots
      exact totalNabla0SFun_eval_section (I := I) 2 (metricCov (I := I) g) X
        (nabla (I := I) g V) x slots
  have hRm : rm13RealizesConnection (I := I) (metricCov (I := I) g)
      (metricRm13 (I := I) g) := by
    simpa [metricRm13] using rm13Section_realizes (I := I) (M := M)
      (cov := metricCov (I := I) g) (hcov := metricCov_smooth (I := I) g)
  have hcov1 : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (metricCov (I := I) g) (1 : WithTop ℕ∞) := by
    simpa [metricCov] using
      leviCivitaConnection_contMDiffCovariantDerivativeLocally_one (I := I) g
  have h := tensor0S_ricciIdentity_of_torsionFree (I := I)
    (metricCov (I := I) g) hcov1 (metricRm13 (I := I) g)
    (flatOneForm (I := I) g V) (nabla (I := I) g V)
    (flatOneForm (I := I) g V x) (nabla (I := I) g V x) _
    hRm rfl rfl hsecond
    (show (metricCov (I := I) g).torsion x = 0 from by
      simpa [metricCov] using
        congrFun (leviCivitaConnection_torsion_eq_zero (I := I) g) x)
    (smoothOrthoFrame (I := I) g x k x)
    (smoothOrthoFrame (I := I) g x j x)
    (fun _ : Fin 1 => smoothOrthoFrame (I := I) g x i x)
  have hinput (a b : TangentSpace I x) :
      DifferentialGeometry.Geometry.Operator.metricTraceInput a b
        (fun _ : Fin 1 => smoothOrthoFrame (I := I) g x i x) =
      vec3 a b (smoothOrthoFrame (I := I) g x i x) := by
    funext q
    fin_cases q <;> rfl
  rw [hinput (smoothOrthoFrame (I := I) g x k x) (smoothOrthoFrame (I := I) g x j x),
    hinput (smoothOrthoFrame (I := I) g x j x) (smoothOrthoFrame (I := I) g x k x)] at h
  simpa [D2] using h

omit [I.Boundaryless] in
theorem curvatureAction0SAt_flatOneForm [NeZero (Module.finrank ℝ E)]
    [CompleteSpace E] (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    curvatureAction0SAt (I := I) (metricRm13 (I := I) g)
      (flatOneForm (I := I) g V x)
      (smoothOrthoFrame (I := I) g x k x)
      (smoothOrthoFrame (I := I) g x j x)
      (fun _ : Fin 1 => smoothOrthoFrame (I := I) g x i x) =
    -∑ m : Fin (Module.finrank ℝ E),
      paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x j k i m *
        flatOneForm (I := I) g V x (fun _ : Fin 1 => smoothOrthoFrame (I := I) g x m x) := by
  unfold curvatureAction0SAt
  rw [Fin.sum_univ_one]
  rw [oneFormAtSlot0S_fin1_eq]
  rw [metricRm13_apply, metricRm13At]
  simp only
  rw [DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvatureAt_apply_const]
  simp only [cotangentToDual_apply]
  rw [flatOneForm_apply]
  have : CovariantDerivative.ContMDiffCovariantDerivative
      (metricCov (I := I) g) (∞ : WithTop ℕ∞) :=
    leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  rw [connectionRiemannCurvatureField_tangentConst_eq_riemannOp (metricCov (I := I) g)
      (metricCov_smooth (I := I) g) x
      (smoothOrthoFrame (I := I) g x k x)
      (smoothOrthoFrame (I := I) g x j x)
      (smoothOrthoFrame (I := I) g x i x)]
  rw [g.symm x (V x)
    (riemannOp (metricCov (I := I) g) x
      (smoothOrthoFrame (I := I) g x k x)
      (smoothOrthoFrame (I := I) g x j x)
      (smoothOrthoFrame (I := I) g x i x))]
  rw [← metricRm04At_inner]
  let b := smoothOrthoFrameBasis (I := I) g x
  have hON : ∀ a c : Fin (Module.finrank ℝ E),
      g.inner x (b a) (b c) = if a = c then (1 : ℝ) else 0 := by
    intro a c
    simpa [b] using smoothOrthoFrame_orthonormal_at_center (I := I) g x a c
  have hinv : MetricInverseInBasis (I := I) g x b (fun a c => if a = c then 1 else 0) :=
    metricInverseInBasis_of_orthonormal (I := I) g b hON
  have hb (m : Fin (Module.finrank ℝ E)) :
      b m = smoothOrthoFrame (I := I) g x m x := by
    simp [b]
  have hcoord (m : Fin (Module.finrank ℝ E)) :
      b.repr (V x) m =
        flatOneForm (I := I) g V x (fun _ : Fin 1 => b m) := by
    change (b.coord m) (V x) =
      flatOneForm (I := I) g V x (fun _ : Fin 1 => b m)
    have h := DifferentialGeometry.CheegerGromovCompactness.coord_eq_inner_id
      (I := I) g b hinv m (V x)
    rw [h, flatOneForm_apply]
    exact (g.symm x (V x) (b m)).symm
  have hRm (m : Fin (Module.finrank ℝ E)) :
      metricRm04At (I := I) g x
        (vec4 (smoothOrthoFrame (I := I) g x k x)
          (smoothOrthoFrame (I := I) g x j x)
          (smoothOrthoFrame (I := I) g x i x) (b m)) =
      paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x j k i m := by
    unfold paperRiemannComp rm04Comp
    rw [metricRm04_apply, metricRm04At_inner, metricRm04At_inner]
    rw [riemannOp_swap (metricCov (I := I) g)]
    simp [b]
  conv_lhs => rw [← b.sum_repr (V x)]
  let c : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun m => b.repr (V x) m • b m
  have hvec :
      vec4 (smoothOrthoFrame (I := I) g x k x)
        (smoothOrthoFrame (I := I) g x j x)
        (smoothOrthoFrame (I := I) g x i x)
        (∑ m, c m) =
      Function.update
        (vec4 (smoothOrthoFrame (I := I) g x k x)
          (smoothOrthoFrame (I := I) g x j x)
          (smoothOrthoFrame (I := I) g x i x) (0 : TangentSpace I x))
        (3 : Fin 4) (∑ m, c m) := by
    funext q
    fin_cases q <;> rfl
  rw [hvec]
  let v0 : Fin 4 → TangentSpace I x :=
    vec4 (smoothOrthoFrame (I := I) g x k x)
      (smoothOrthoFrame (I := I) g x j x)
      (smoothOrthoFrame (I := I) g x i x) (0 : TangentSpace I x)
  have hto : metricRm04At (I := I) g x (Function.update v0 3 (∑ m, c m)) =
      (metricRm04At (I := I) g x).toMultilinearMap
        (Function.update v0 3 (∑ m, c m)) := rfl
  rw [hto]
  rw [MultilinearMap.map_update_sum (f := (metricRm04At (I := I) g x).toMultilinearMap)
    (t := Finset.univ) (i := (3 : Fin 4)) (g := c) (m := v0)]
  rw [Finset.sum_congr rfl (fun m _ => show
    (metricRm04At (I := I) g x).toMultilinearMap
        (Function.update v0 3 (c m)) =
      metricRm04At (I := I) g x (Function.update v0 3 (c m)) from rfl)]
  congr 1
  refine Finset.sum_congr rfl (fun m _ => ?_)
  change metricRm04At (I := I) g x
      (Function.update v0 3 (b.repr (V x) m • b m)) =
    paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x j k i m *
      flatOneForm (I := I) g V x (fun _ : Fin 1 => smoothOrthoFrame (I := I) g x m x)
  have hsm := ContinuousMultilinearMap.map_update_smul
    (f := metricRm04At (I := I) g x) (m := v0) (i := (3 : Fin 4))
    (c := b.repr (V x) m) (x := b m)
  have hupd : Function.update v0 3 (b m) =
      vec4 (smoothOrthoFrame (I := I) g x k x)
        (smoothOrthoFrame (I := I) g x j x)
        (smoothOrthoFrame (I := I) g x i x) (b m) := by
    funext q
    fin_cases q <;> rfl
  calc
    metricRm04At (I := I) g x
        (Function.update v0 3 (b.repr (V x) m • b m))
        = b.repr (V x) m * metricRm04At (I := I) g x
            (Function.update v0 3 (b m)) := by
          rw [smul_eq_mul] at hsm
          exact hsm
    _ = paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x j k i m *
          flatOneForm (I := I) g V x
            (fun _ : Fin 1 => smoothOrthoFrame (I := I) g x m x) := by
          rw [hupd, hRm m, hcoord m, hb m]
          ring


omit [I.Boundaryless] in
/-- The geometric Ricci commutation identity for `V♭`: the component
`D2 g V x i j k - D2 g V x i k j` is the negative of the paper-convention
curvature contraction.  This is the geometric form of
`BrendleJetData.ricci_comm_V` for the one-form `V♭`. -/
theorem ricci_comm_V_ofMetric [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    D2 (I := I) g V x i j k - D2 (I := I) g V x i k j =
      -∑ m : Fin (Module.finrank ℝ E),
        paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x j k i m *
          flatOneForm (I := I) g V x
            (fun _ : Fin 1 => smoothOrthoFrame (I := I) g x m x) := by
  rw [ricci_identity_D2, curvatureAction0SAt_flatOneForm]

omit [I.Boundaryless] in
/-- The paper-convention form of `ricci_comm_V`: with
`D2V i j k = ∇_i ∇_j V_k = D2 k j i`, the Ricci commutation reads
`D2V i j k - D2V j i k = -∑ Rm j i k m V_m`.  This is the first field of
`PaperJetData`, proved for the actual metric and vector field. -/
theorem paper_ricci_comm_V_ofMetric [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    D2 (I := I) g V x k j i - D2 (I := I) g V x k i j =
      -(∑ m : Fin (Module.finrank ℝ E),
        (paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x j i k m *
          brendleVComp (I := I) g V x m : ℝ)) := by
  rw [ricci_comm_V_ofMetric (I := I) g V x k j i]
  rw [neg_inj]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [flatOneForm_apply]
  rfl

/-- The second covariant derivative of `V♭` as a rank-three tensor field. -/
noncomputable def nabla2 (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3 :=
  totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
    (metricCov (I := I) g) (nabla (I := I) g V)
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M) 2
      (metricCov (I := I) g) (metricCov_smooth (I := I) g)
      (nabla (I := I) g V))

/-- The component `D_j V_i = (∇_j V♭)(e_i)`, the geometric meaning of
`BrendleJetData.DV`. -/
noncomputable def DV (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j : Fin (Module.finrank ℝ E)) : ℝ :=
  nabla (I := I) g V x
    (vec2 (smoothOrthoFrame (I := I) g x j x) (smoothOrthoFrame (I := I) g x i x))

/-- The third covariant derivative components of `V♭`. -/
noncomputable def D3 (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j k l : Fin (Module.finrank ℝ E)) : ℝ :=
  totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
    (metricCov (I := I) g) (nabla2 (I := I) g V) x
    (vec4 (smoothOrthoFrame (I := I) g x l x)
      (smoothOrthoFrame (I := I) g x k x)
      (smoothOrthoFrame (I := I) g x j x)
      (smoothOrthoFrame (I := I) g x i x))

omit [I.Boundaryless] in
theorem ricci_identity_D3 [CompleteSpace E]
    (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j k l : Fin (Module.finrank ℝ E)) :
    D3 (I := I) g V x i j k l - D3 (I := I) g V x i j l k =
      curvatureAction0SAt (I := I) (metricRm13 (I := I) g)
        (nabla (I := I) g V x)
        (smoothOrthoFrame (I := I) g x l x)
        (smoothOrthoFrame (I := I) g x k x)
        (vec2 (smoothOrthoFrame (I := I) g x j x)
          (smoothOrthoFrame (I := I) g x i x)) := by
  have hsecond : SecondNablaRealizesAt (I := I) 2 (metricCov (I := I) g)
      (nabla (I := I) g V) (nabla2 (I := I) g V) x
      (totalNabla0SFun (I := I) 3 (metricCov (I := I) g)
        (nabla2 (I := I) g V) x) := by
    refine ⟨?_, ?_⟩
    · intro y X slots
      simpa [nabla2, totalNabla0S_apply] using
        totalNabla0SFun_apply_section (I := I) 2 (metricCov (I := I) g) X
          (nabla (I := I) g V) y slots
    · intro X slots
      exact totalNabla0SFun_eval_section (I := I) 3 (metricCov (I := I) g) X
        (nabla2 (I := I) g V) x slots
  have hRm : rm13RealizesConnection (I := I) (metricCov (I := I) g)
      (metricRm13 (I := I) g) := by
    simpa [metricRm13] using rm13Section_realizes (I := I) (M := M)
      (cov := metricCov (I := I) g) (hcov := metricCov_smooth (I := I) g)
  have hcov1 : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (metricCov (I := I) g) (1 : WithTop ℕ∞) := by
    simpa [metricCov] using
      leviCivitaConnection_contMDiffCovariantDerivativeLocally_one (I := I) g
  have h := tensor0S_ricciIdentity_of_torsionFree (I := I)
    (metricCov (I := I) g) hcov1 (metricRm13 (I := I) g)
    (nabla (I := I) g V) (nabla2 (I := I) g V)
    (nabla (I := I) g V x) (nabla2 (I := I) g V x) _
    hRm rfl rfl hsecond
    (show (metricCov (I := I) g).torsion x = 0 from by
      simpa [metricCov] using
        congrFun (leviCivitaConnection_torsion_eq_zero (I := I) g) x)
    (smoothOrthoFrame (I := I) g x l x)
    (smoothOrthoFrame (I := I) g x k x)
    (vec2 (smoothOrthoFrame (I := I) g x j x)
      (smoothOrthoFrame (I := I) g x i x))
  have hinput (a b : TangentSpace I x) :
      DifferentialGeometry.Geometry.Operator.metricTraceInput a b
        (vec2 (smoothOrthoFrame (I := I) g x j x)
          (smoothOrthoFrame (I := I) g x i x)) =
      vec4 a b (smoothOrthoFrame (I := I) g x j x)
        (smoothOrthoFrame (I := I) g x i x) := by
    funext q
    fin_cases q <;> rfl
  rw [hinput (smoothOrthoFrame (I := I) g x l x)
    (smoothOrthoFrame (I := I) g x k x),
    hinput (smoothOrthoFrame (I := I) g x k x)
    (smoothOrthoFrame (I := I) g x l x)] at h
  simpa [D3] using h

/-- A non-flat `BrendleJetData` with `V = 0` and zero derivative arrays.
The curvature and Ricci arrays are the actual geometric ones, so this checks the
`ricci_trace`, `ricci_symm`, and `rm_*` fields on a non-zero curvature example;
the derivative/Bianchi fields are the trivial zero case.  It is not a full
metric jet. -/
noncomputable def curvatureOnlyJet [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (x : M) :
    BrendleJetData (Fin (Module.finrank ℝ E)) where
  Rm := fun i j k l =>
    paperRiemannComp (I := I) g (smoothOrthoFrame (I := I) g x) x i j k l
  Ric := fun i j =>
    ricciTensor (I := I) g x (smoothOrthoFrame (I := I) g x i x)
      (smoothOrthoFrame (I := I) g x j x)
  V := fun _ => 0
  DV := fun _ _ => 0
  D2V := fun _ _ _ => 0
  D3V := fun _ _ _ _ => 0
  DRic := fun _ _ _ => 0
  DRm := fun _ _ _ _ _ => 0
  ricci_trace := by
    intro i j
    exact (paperRicciComp_trace (I := I) g x i j).symm
  ricci_symm := by
    intro i j
    exact paperRicciComp_symm (I := I) g x i j
  rm_antisym_first := by
    intro i j k l
    exact paperRm_antisym_first (I := I) g x i j k l
  rm_antisym_second := by
    intro i j k l
    exact paperRm_antisym_second (I := I) g x i j k l
  rm_pair_symm := by
    intro i j k l
    exact paperRm_pair_symm (I := I) g x i j k l
  drm_antisym_first := by intro i j k l m; simp
  drm_antisym_second := by intro i j k l m; simp
  drm_pair_symm := by intro i j k l m; simp
  ricci_comm_V := by intro i j k; simp
  ricci_comm_DV := by intro i j k l; simp
  ricci_comm_D2V := by intro i j k; simp
  ricci_trace_deriv := by intro i j k; simp
  contracted_bianchi := by intro j; simp
  second_bianchi := by intro a b c d e; simp
  second_bianchi_diff := by intro a b c d e; simp

/-- The curvature-only example satisfies the static identity. -/
theorem curvatureOnlyJet_static [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (x : M) :
    (curvatureOnlyJet (I := I) g x).StaticIdentity :=
  (curvatureOnlyJet (I := I) g x).static_identity

end MetricJet

/-- The covariant derivative component `D_j V_i = g(∇_{e_j} V, e_i)`, the
geometric meaning of `BrendleJetData.DV` (source line 1326). -/
noncomputable def brendleDVComp (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j : Fin (Module.finrank ℝ E)) : ℝ :=
  g.inner x ((leviCivitaConnection (I := I) g) (V : ∀ b : M, TangentSpace I b) x
    (smoothOrthoFrame (I := I) g x j x)) (smoothOrthoFrame (I := I) g x i x)

/-- The component `h_{ij} = (L_V g)(e_i, e_j)` of DGprod's Lie derivative of
the metric `brendleH = lieDerivMetric` (source line 1326). -/
noncomputable def brendleHComp (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j : Fin (Module.finrank ℝ E)) : ℝ :=
  brendleH (I := I) g V x (smoothOrthoFrame (I := I) g x i x)
    (smoothOrthoFrame (I := I) g x j x)

/- Cartan's formula in components: `h_{ij} = D_j V_i + D_i V_j`, matching
the definition `BrendleJetData.h` (source line 1326). -/
omit [I.Boundaryless] in
theorem brendleHComp_eq_DV (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    brendleHComp (I := I) g V x i j =
      brendleDVComp (I := I) g V x i j + brendleDVComp (I := I) g V x j i := by
  unfold brendleHComp brendleDVComp
  rw [brendleH_apply (I := I) g V x]
  rw [g.symm x (smoothOrthoFrame (I := I) g x i x)
    ((leviCivitaConnection (I := I) g) (V : ∀ b : M, TangentSpace I b) x
      (smoothOrthoFrame (I := I) g x j x))]
  ring

/- The component `h_{ij}` is symmetric, as the Lie derivative of a metric. -/
omit [I.Boundaryless] in
theorem brendleHComp_symm (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    brendleHComp (I := I) g V x i j = brendleHComp (I := I) g V x j i := by
  rw [brendleHComp_eq_DV (I := I) g V x i j,
    brendleHComp_eq_DV (I := I) g V x j i]
  ring

/-- Brendle's vector field `Z = ΔV + Ric(V)` (source lines 1326 and 1330),
written in components against the orthonormal frame: `g(ΔV, e_i) + Ric(V, e_i)`,
where `ΔV` is DGprod's `connLaplacianVector` (positive trace) and `Ric` is
viewed as a `(1,1)`-tensor through `ricciTensor`. -/
noncomputable def brendleZComp (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (i : Fin (Module.finrank ℝ E)) : ℝ :=
  g.inner x (connLaplacianVector (I := I) g (V : ∀ b : M, TangentSpace I b) x)
      (smoothOrthoFrame (I := I) g x i x) +
    ricciTensor (I := I) g x (V x) (smoothOrthoFrame (I := I) g x i x)

/- The connection Laplacian of the zero vector field is zero.  This is used
for the Euclidean non-vacuity check below. -/
omit [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem connLaplacianVector_zero (g : SmoothRiemannianMetric I M) (x : M) :
    connLaplacianVector (I := I) g (0 : ∀ b : M, TangentSpace I b) x = 0 := by
  rw [connLaplacianVector, localConnLapVector]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hsec : covApply (leviCivitaConnection (I := I) g)
      (smoothOrthoFrame (I := I) g x i) (0 : ∀ b : M, TangentSpace I b) = 0 := by
    funext b
    rw [covApply_apply]
    have h : (leviCivitaConnection (I := I) g) (0 : ∀ b : M, TangentSpace I b) b = 0 :=
      (leviCivitaConnection (I := I) g).isCovariantDerivativeOnUniv.zero (x := b)
    rw [h]
    simp
  rw [hsec]
  have h1 : (leviCivitaConnection (I := I) g) (0 : ∀ b : M, TangentSpace I b) x = 0 :=
    (leviCivitaConnection (I := I) g).isCovariantDerivativeOnUniv.zero (x := x)
  rw [h1]
  simp

/-- A geometric realization of a Brendle jet at a point: a `BrendleJetData`
whose curvature, Ricci, one-form, covariant derivative, and `Z` components
agree with the corresponding geometric projections of `(g, V)` at `x`.  The
remaining fields of `BrendleJetData` (the Ricci commutation and Bianchi
identities and the derivatives `D2V`, `D3V`, `DRic`, `DRm`) are still carried
as structure fields, not derived from the metric here. -/
structure GeometricJetData (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) where
  J : BrendleJetData (Fin (Module.finrank ℝ E))
  Rm_eq : ∀ i j k l, J.Rm i j k l = brendleRmComp (I := I) g x i j k l
  Ric_eq : ∀ i j, J.Ric i j = ricciTensor (I := I) g x
    (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x)
  V_eq : ∀ i, J.V i = brendleVComp (I := I) g V x i
  DV_eq : ∀ i j, J.DV i j = brendleDVComp (I := I) g V x i j
  Z_eq : ∀ i, J.Z i = brendleZComp (I := I) g V x i

namespace GeometricJetData

variable {g : SmoothRiemannianMetric I M}
  {V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {x : M}
  (G : GeometricJetData (I := I) g V x)

/- The abstract component `J.h` is the Lie derivative of the metric in the
orthonormal frame. -/
omit [I.Boundaryless] in
theorem h_eq_lieDeriv (i j : Fin (Module.finrank ℝ E)) :
    G.J.h i j = brendleHComp (I := I) g V x i j := by
  unfold BrendleJetData.h
  rw [G.DV_eq i j, G.DV_eq j i]
  exact (brendleHComp_eq_DV (I := I) g V x i j).symm

/- The same statement with DGprod's `lieDerivMetric` made explicit. -/
omit [I.Boundaryless] in
theorem h_eq_lieDerivMetric (i j : Fin (Module.finrank ℝ E)) :
    G.J.h i j = (DifferentialGeometry.RicciFlow.DeTurck.lieDerivMetric
      (I := I) g V x) (smoothOrthoFrame (I := I) g x i x)
        (smoothOrthoFrame (I := I) g x j x) := by
  simpa [brendleH, brendleHComp] using G.h_eq_lieDeriv i j

/- The abstract component `J.lich` rewrites as DGprod's component
`lichnerowiczLaplacian` with `roughLapH` supplied as an argument. -/
omit [I.Boundaryless] in
theorem lich_eq_lichnerowiczLaplacian (i j : Fin (Module.finrank ℝ E)) :
    G.J.lich i j =
      DifferentialGeometry.Geometry.Lichnerowicz.lichnerowiczLaplacian
        (fun a b c d => rm04Comp (I := I) (metricRm04 (I := I) g)
          (smoothOrthoFrame (I := I) g x) x a b c d)
        (fun a b => if a = b then (1 : ℝ) else 0)
        (fun a b => ricciTensor (I := I) g x (smoothOrthoFrame (I := I) g x a x)
          (smoothOrthoFrame (I := I) g x b x))
        (fun a b => G.J.h a b) (fun a b => G.J.h a b)
        (fun a b => G.J.roughLapH a b) i j := by
  rw [G.J.lich_eq_brendleLichnerowiczLaplacian]
  have hRic : G.J.Ric = fun a b => ricciTensor (I := I) g x
      (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x) := by
    funext a b
    exact G.Ric_eq a b
  rw [hRic]
  refine lichnerowiczLaplacian_eq_brendle
    (RmDG := fun a b c d => rm04Comp (I := I) (metricRm04 (I := I) g)
      (smoothOrthoFrame (I := I) g x) x a b c d)
    (RmB := G.J.Rm) _ _ _ _ _ ?_ G.J.h_symm i j
  intro a b c d
  rw [G.Rm_eq a b c d]
  simp [brendleRmComp, paperRiemannComp]

/- The component form of Brendle's static identity
`Δ_L (L_V g) = L_Z g - 2 L_V Ric`, conditional on the jet realization. -/
omit [I.Boundaryless] in
theorem lichnerowicz_identity (i j : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Lichnerowicz.lichnerowiczLaplacian
        (fun a b c d => rm04Comp (I := I) (metricRm04 (I := I) g)
          (smoothOrthoFrame (I := I) g x) x a b c d)
        (fun a b => if a = b then (1 : ℝ) else 0)
        (fun a b => ricciTensor (I := I) g x (smoothOrthoFrame (I := I) g x a x)
          (smoothOrthoFrame (I := I) g x b x))
        (fun a b => G.J.h a b) (fun a b => G.J.h a b)
        (fun a b => G.J.roughLapH a b) i j = G.J.lzG i j - 2 * G.J.lvRic i j := by
  rw [← G.lich_eq_lichnerowiczLaplacian i j]
  exact G.J.static_identity i j

/- A geometric realization satisfies the abstract static identity. -/
omit [I.Boundaryless] in
theorem static_identity : G.J.StaticIdentity := G.J.static_identity

/- Component form of Brendle, Proposition 5.1, for a geometric realization,
with the chain rule still an explicit hypothesis. -/
omit [I.Boundaryless] in
theorem prop51_algebra_of_chainRule
    (hDot DVdot : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
    (hchain : ∀ i j, hDot i j = (DVdot i j + DVdot j i) - 2 * G.J.lvRic i j)
    (i j : Fin (Module.finrank ℝ E)) :
    hDot i j - G.J.lich i j = (DVdot i j + DVdot j i) - G.J.lzG i j :=
  DifferentialGeometry.RicciFlow.Linearized.prop51_algebra_of_chainRule G.J hDot DVdot hchain i j

/- Component form of Brendle, Corollary 5.2, for a geometric realization,
with the chain rule (with `∂_t V = Z`) still an explicit hypothesis. -/
omit [I.Boundaryless] in
theorem cor52_algebra_of_chainRule
    (hDot : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
    (hchain : ∀ i j, hDot i j = G.J.lzG i j - 2 * G.J.lvRic i j)
    (i j : Fin (Module.finrank ℝ E)) : hDot i j = G.J.lich i j :=
  DifferentialGeometry.RicciFlow.Linearized.cor52_algebra_of_chainRule G.J hDot hchain i j

/-- A non-flat `GeometricJetData` with `V = 0`: the curvature and Ricci arrays
are actual geometric projections and the jet is `MetricJet.curvatureOnlyJet`.
The vector field and its derivatives are zero, so this is a curvature-only
non-vacuous instance, not a general metric jet. -/
noncomputable def curvatureOnly [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (x : M) :
    GeometricJetData g 0 x where
  J := MetricJet.curvatureOnlyJet (I := I) g x
  Rm_eq := by
    intro i j k l
    simp [MetricJet.curvatureOnlyJet, brendleRmComp]
  Ric_eq := by
    intro i j
    rfl
  V_eq := by
    intro i
    simp [MetricJet.curvatureOnlyJet, brendleVComp]
  DV_eq := by
    intro i j
    simp [MetricJet.curvatureOnlyJet, brendleDVComp]
  Z_eq := by
    intro i
    unfold brendleZComp
    simp only [ContMDiffSection.coe_zero]
    rw [connLaplacianVector_zero]
    simp [MetricJet.curvatureOnlyJet, BrendleJetData.Z, BrendleJetData.lapV]

end GeometricJetData

end Geometric

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open DifferentialGeometry.Geometry

/-- A concrete geometric realization: the Euclidean metric with the zero
vector field.  All jet arrays are zero, so this is the zero jet; it shows that
the geometric wrapper is not vacuous. -/
noncomputable def euclideanZeroJet (x : E) :
    GeometricJetData (I := 𝓘(ℝ, E)) (euclideanMetric (E := E))
      (0 : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯) x where
  J := BrendleJetData.zeroJet (Fin (Module.finrank ℝ E))
  Rm_eq := by
    intro i j k l
    simp [brendleRmComp, paperRiemannComp, BrendleJetData.zeroJet,
      euclideanMetric_metricRm04At_eq_zero]
  Ric_eq := by
    intro i j
    simp [BrendleJetData.zeroJet, euclideanMetric_ricciTensor]
  V_eq := by
    intro i
    simp [BrendleJetData.zeroJet, brendleVComp]
  DV_eq := by
    intro i j
    simp [BrendleJetData.zeroJet, brendleDVComp]
  Z_eq := by
    intro i
    unfold brendleZComp
    simp only [ContMDiffSection.coe_zero]
    rw [connLaplacianVector_zero]
    simp [BrendleJetData.zeroJet, BrendleJetData.Z, BrendleJetData.lapV]

end Euclidean


/-! ## Paper-convention jet

Brendle writes `D²_{i,j} V_k = ∇_i ∇_j V_k`, with the derivative indices first
and the vector index last.  The structure `BrendleJetData` above uses the
tensor-first order `D2V i j k = ∇_k ∇_j V_i`, which is convenient for the
one-form calculus but is not the paper's array order.  This section records the
paper-convention structure and proves that the component algebra of
`BrendleJetData` transports to it; it is the order in which a metric-level
`ofMetric` must be built. -/

/-- The component jet in Brendle's derivative-first index order:
`DV i j = ∇_i V_j`, `D2V i j k = ∇_i ∇_j V_k`, and
`D3V i j k l = ∇_i ∇_j ∇_k V_l`.  The curvature arrays keep the paper's
`Rm i j k l`, `Ric i j`, `DRic i j k = ∇_k Ric i j`, and
`DRm i j k l m = ∇_m Rm i j k l`. -/
structure PaperJetData (Idx : Type*) [Fintype Idx] where
  Rm : Idx → Idx → Idx → Idx → ℝ
  Ric : Idx → Idx → ℝ
  V : Idx → ℝ
  DV : Idx → Idx → ℝ
  D2V : Idx → Idx → Idx → ℝ
  D3V : Idx → Idx → Idx → Idx → ℝ
  DRic : Idx → Idx → Idx → ℝ
  DRm : Idx → Idx → Idx → Idx → Idx → ℝ
  ricci_trace : ∀ i j, Ric i j = ∑ k, Rm i k j k
  ricci_symm : ∀ i j, Ric i j = Ric j i
  rm_antisym_first : ∀ i j k l, Rm i j k l = -Rm j i k l
  rm_antisym_second : ∀ i j k l, Rm i j k l = -Rm i j l k
  rm_pair_symm : ∀ i j k l, Rm i j k l = Rm k l i j
  drm_antisym_first : ∀ i j k l m, DRm i j k l m = -DRm j i k l m
  drm_antisym_second : ∀ i j k l m, DRm i j k l m = -DRm i j l k m
  drm_pair_symm : ∀ i j k l m, DRm i j k l m = DRm k l i j m
  ricci_comm_V : ∀ i j k,
    D2V i j k - D2V j i k = -∑ m, Rm j i k m * V m
  ricci_comm_DV : ∀ i j k l,
    D3V i j k l - D3V j i k l =
      (∑ m, Rm j i l m * DV k m) + ∑ m, Rm j i k m * DV m l
  ricci_comm_D2V : ∀ i j k,
    D3V i j j k - D3V j j i k =
      -(2 * (∑ m, Rm j i k m * DV j m) +
        (∑ m, Rm j i j m * DV m k) +
          ∑ m, DRm j i k m j * V m)
  ricci_trace_deriv : ∀ i j k, DRic i j k = ∑ m, DRm i m j m k
  contracted_bianchi : ∀ j,
    (∑ k, DRic k j k) = (1 / 2 : ℝ) * ∑ a, DRic a a j
  second_bianchi : ∀ a b c d e,
    DRm a b c d e + DRm b c a d e + DRm c a b d e = 0
  second_bianchi_diff : ∀ a b c d e,
    DRm a b c d e + DRm a b d e c + DRm a b e c d = 0

namespace PaperJetData

variable (J : PaperJetData Idx)

/-- `h = L_V g`, in derivative-first order. -/
def h (i j : Idx) : ℝ := J.DV j i + J.DV i j

/-- `Δh_{ij} = ∑_k ∇_k∇_k h_{ij}`, expanded with derivative-first `D3V`. -/
def roughLapH (i j : Idx) : ℝ :=
  ∑ k : Idx, (J.D3V k k j i + J.D3V k k i j)

/-- `ΔV_i = ∑_k ∇_k∇_k V_i`. -/
def lapV (i : Idx) : ℝ := ∑ k : Idx, J.D2V k k i

/-- Brendle's `Z = ΔV + Ric(V)`. -/
def Z (i : Idx) : ℝ := J.lapV i + ∑ k : Idx, J.Ric i k * J.V k

/-- `L_Z g`, with `D_j Z_i = ∇_j Z_i`. -/
def lzG (i j : Idx) : ℝ :=
  ((∑ k : Idx, J.D3V j k k i) + (∑ k : Idx, J.DRic i k j * J.V k) +
      ∑ k : Idx, J.Ric i k * J.DV j k) +
    ((∑ k : Idx, J.D3V i k k j) + (∑ k : Idx, J.DRic j k i * J.V k) +
      ∑ k : Idx, J.Ric j k * J.DV i k)

/-- The Lichnerowicz Laplacian of `h = L_V g`. -/
def lich (i j : Idx) : ℝ :=
  J.roughLapH i j +
    2 * (∑ k : Idx, ∑ l : Idx, J.Rm i k j l * J.h k l) -
      (∑ k : Idx, J.Ric i k * J.h k j) -
        ∑ k : Idx, J.Ric j k * J.h k i

/-- `L_V Ric`. -/
def lvRic (i j : Idx) : ℝ :=
  (∑ k : Idx, J.V k * J.DRic i j k) +
    (∑ k : Idx, J.Ric k j * J.DV i k) +
      ∑ k : Idx, J.Ric i k * J.DV j k

/-- The static identity in the paper's index order. -/
def StaticIdentity : Prop :=
  ∀ i j : Idx, J.lich i j = J.lzG i j - 2 * J.lvRic i j

/-- Forget the index order: a paper-convention jet is a `BrendleJetData` after
transposing the three derivative arrays. -/
def toBrendle : BrendleJetData Idx where
  Rm := J.Rm
  Ric := J.Ric
  V := J.V
  DV := fun i j => J.DV j i
  D2V := fun i j k => J.D2V k j i
  D3V := fun i j k l => J.D3V l k j i
  DRic := J.DRic
  DRm := J.DRm
  ricci_trace := J.ricci_trace
  ricci_symm := J.ricci_symm
  rm_antisym_first := J.rm_antisym_first
  rm_antisym_second := J.rm_antisym_second
  rm_pair_symm := J.rm_pair_symm
  drm_antisym_first := J.drm_antisym_first
  drm_antisym_second := J.drm_antisym_second
  drm_pair_symm := J.drm_pair_symm
  ricci_comm_V := by
    intro i j k
    simpa using J.ricci_comm_V k j i
  ricci_comm_DV := by
    intro i j k l
    simpa using J.ricci_comm_DV l k j i
  ricci_comm_D2V := by
    intro i j k
    simpa using J.ricci_comm_D2V j k i
  ricci_trace_deriv := J.ricci_trace_deriv
  contracted_bianchi := J.contracted_bianchi
  second_bianchi := J.second_bianchi
  second_bianchi_diff := J.second_bianchi_diff

/-- The transported algebra proves the static identity in the paper's
derivative-first index order. -/
theorem static_identity : J.StaticIdentity := by
  intro i j
  exact J.toBrendle.static_identity i j

end PaperJetData

end Linearized
end RicciFlow
end DifferentialGeometry
