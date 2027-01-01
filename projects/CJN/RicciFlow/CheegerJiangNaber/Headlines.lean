/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Inputs
import RicciFlow.CheegerJiangNaber.Strata.Definitions
import RicciFlow.MeasureTheory.Rectifiable.Assembly
import Mathlib.Topology.MetricSpace.Thickening

/-!+# Open headline contracts for CJN

These are definitions of propositions, not proofs or axioms. They specify the
normalized positive-dimensional, positive-noncollapse problem. A theorem proving
one of them must supply `0 < n`, `0 < v` and, for quantitative results, `0 < ε`.

The constant precedes the rank, target space and smooth presentation. The volume
on the limit is Hausdorff measure in Mathlib's normalization. Numerical constants
absorb the dimensional conversion from the Riemannian normalization. The
completed-open-ball interpretation of compact closed-ball GH symmetry is
proved separately in `Strata/BallConvention.lean` for these geodesic limits.
-/

noncomputable section
open Set MeasureTheory Metric
open scoped MeasureTheory ENNReal NNReal
universe u

namespace Metric

/-- Every proper pointed tangent limit at `x` has a `k`-symmetric underlying metric
space. Proper targets are the standard pointed GH tangent spaces; the bare
`IsTangentCone` relation alone does not impose completeness. This is universal
over tangents and does not assert uniqueness or existence. -/
def AllTangentConesKSymmetric {X : Type u} [MetricSpace X] (k : ℕ) (x : X) : Prop :=
  ∀ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
    IsTangentCone x y → IsKSymmetric k Y

end Metric

namespace CheegerJiangNaber

/-- Open Theorem 1.7 (`t:main_quant_strat_stationary`): the sharp finite-scale
tube bound. The radius is positive and at most one; `k ≤ n` prevents truncated
subtraction from changing the intended codimension. -/
def SharpQuantitativeTubeBound (n : ℕ) (v ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ), k ≤ n →
    ∀ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (p : X),
      IsNoncollapsedRicciLimit n v p →
      ∀ r : ℝ≥0, 0 < r → r ≤ 1 →
        μH[(n : ℝ)] (thickening (r : ℝ) (localQuantitativeStratum k ε r 1 p) ∩ ball p 1) ≤
          ENNReal.ofReal (C * (r : ℝ) ^ (n - k))

/-- Open Theorem 1.9 (`t:main_eps_stationary`), with all four conclusions retained:
sharp tube growth, finite Hausdorff measure, rectifiability, and almost-everywhere
symmetry of every tangent cone. -/
def QuantitativeStratification (n : ℕ) (v ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ), k ≤ n →
    ∀ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (p : X),
      IsNoncollapsedRicciLimit n v p →
      (∀ r : ℝ≥0, 0 < r → r ≤ 1 →
        μH[(n : ℝ)] (thickening (r : ℝ) (localQuantitativeStratum k ε 0 1 p) ∩ ball p 1) ≤
          ENNReal.ofReal (C * (r : ℝ) ^ (n - k))) ∧
      μH[(k : ℝ)] (localQuantitativeStratum k ε 0 1 p) ≤ ENNReal.ofReal C ∧
      CountablyRectifiable k (localQuantitativeStratum k ε 0 1 p) ∧
      (∀ᵐ x ∂(μH[(k : ℝ)]).restrict (localQuantitativeStratum k ε 0 1 p),
        AllTangentConesKSymmetric k x)

/-- An optional ambient-measurability strengthening of Theorem 1.12. The literal
intrinsic rectifiability contract is `ClassicalStratification` below. -/
def AmbientClassicalStratification (n : ℕ) (v : ℝ) : Prop :=
  ∀ (k : ℕ), k ≤ n →
  ∀ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X)
    (_ : MeasurableSpace X) (_ : BorelSpace X) (p : X),
    IsNoncollapsedRicciLimit n v p →
    CountablyRectifiable k (singularStratum k X) ∧
    (∀ᵐ x ∂(μH[(k : ℝ)]).restrict (singularStratum k X),
      AllTangentConesKSymmetric k x)

/-- Open Theorem 1.12 with the paper's intrinsic Definition 1.8 of rectifiability.
No ambient measurability of the arbitrary global stratum and no finite total
Hausdorff-measure assertion are added. -/
def ClassicalStratification (n : ℕ) (v : ℝ) : Prop :=
  ∀ (k : ℕ), k ≤ n →
  ∀ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X)
    (_ : MeasurableSpace X) (_ : BorelSpace X) (p : X),
    IsNoncollapsedRicciLimit n v p →
    IsCountablyRectifiableSpace k (singularStratum k X) ∧
    (∀ᵐ x ∂(μH[(k : ℝ)]).restrict (singularStratum k X),
      AllTangentConesKSymmetric k x)

end CheegerJiangNaber
