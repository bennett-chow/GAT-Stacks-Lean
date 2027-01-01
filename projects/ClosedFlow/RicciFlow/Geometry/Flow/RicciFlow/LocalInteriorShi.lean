/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.InitialRescaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalLocalBounds

/-! # Shi's local interior derivative estimates on a parabolic ball

Shi, *Deforming the metric on complete Riemannian manifolds*, J. Differential Geom. 30
(1989); local form: Chow–Lu–Ni, *Hamilton's Ricci flow*, Theorem 14.16.

Let `g(t)` be a Ricci flow, in any dimension `n`, which is regular on an open time interval
`(a, b)` containing the window `[t₀ - T, t₀]`. Let `B` be the closed `g(t₀ - T)`-ball of
radius `r` about `p`, assumed compact (so `M` may be an open domain, or incomplete). If
`|Rm| ≤ K` on the parabolic ball `B × [t₀ - T, t₀]`, then for every `m`,
`|∇^m Rm| ≤ C(n, m, K, r, T)` on the half parabolic ball
`B(p, r/2) × [t₀ - T/2, t₀]` (balls in the initial metric `g(t₀ - T)`, as in Chow–Lu–Ni).

The constant `localInteriorShiConst n m K r T` is explicit: it is the uniform constant of
`shi_local_all_orders_curvature_scale_of_solution_uniform` (DifferentialGeometry,
`Estimates/Shi/LaplacianInputRegularWindow.lean`) for the window of length `T` and the
curvature-scaled radius `r √K`, times `K / (T/2)^{m/2}`.

This is proved here, by restricting and time-shifting the solution to a `closedOpen`
window starting at `t₀ - T` and applying the DifferentialGeometry local Shi estimate there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Pseudolocality
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Geometry.Flow.LocalInteriorShi

/-- The explicit constant `C(n, m, K, r, T)` of the local interior Shi estimate. -/
def localInteriorShiConst (n m : ℕ) (K r T : ℝ) : ℝ :=
  shiLocalUniformBound n m (K * T) (r * Real.sqrt K) * K / Real.sqrt (T / 2) ^ m

theorem localInteriorShiConst_nonneg (n m : ℕ) {K r T : ℝ} (hK : 0 ≤ K) :
    0 ≤ localInteriorShiConst n m K r T := by
  unfold localInteriorShiConst
  exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]

local instance localInteriorShiC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
local instance localInteriorShiC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

/-- **Local interior Shi estimate** (Chow–Lu–Ni, Thm 14.16, interior form). A Ricci flow
regular on `(a, b) ⊇ [t₀ - T, t₀]` with `|Rm| ≤ K` on `B_{g(t₀-T)}(p, r) × [t₀ - T, t₀]`,
the ball compact, has `|∇^m Rm| ≤ C(n, m, K, r, T)` on
`B_{g(t₀-T)}(p, r/2) × [t₀ - T/2, t₀]`, where `n = dim M`. -/
def LocalInteriorShiStatement : Prop :=
  ∀ {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ {a b t₀ K r T : ℝ}, 0 < K → 0 < r → 0 < T → a < t₀ - T → t₀ < b →
    Icc a b ⊆ D.carrier → Ioo a b ⊆ D.regular → ∀ p : M,
    IsCompact {y : M | riemannianEDistOf (I := I) (S.base.metric (t₀ - T)) p y ≤
      ENNReal.ofReal r} →
    (∀ s ∈ Icc (t₀ - T) t₀, ∀ y : M,
      riemannianEDistOf (I := I) (S.base.metric (t₀ - T)) p y ≤ ENNReal.ofReal r →
        curvatureNorm (S.base.metric s) y ≤ K) →
    ∀ m : ℕ, ∀ s ∈ Icc (t₀ - T / 2) t₀, ∀ x : M,
      riemannianEDistOf (I := I) (S.base.metric (t₀ - T)) p x ≤ ENNReal.ofReal (r / 2) →
        Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m s x) ≤
          localInteriorShiConst (Module.finrank ℝ E) m K r T

/-- **Shi's local interior estimate**, from the DifferentialGeometry local Shi theorem. -/
theorem localInteriorShi : LocalInteriorShiStatement I M := by
  intro D S hS a b t₀ K r T hK hr hT ha hb hslab hreg p hball hcurv m s hs x hx
  have hab : a < b := by linarith
  let Sco := S.timeRestrict (RealTimeInterval.closedOpen a b hab)
  have hSco : IsSolutionOn (I := I) Sco := isSolutionOn_timeRestrict hS
    (fun s hs => hslab ⟨hs.1, hs.2.le⟩) hreg
  let F := timeShiftSolution (I := I) Sco (t₀ - T)
  have hF : IsSolutionOn (I := I) F := isSolutionOn_timeShiftSolution hSco (t₀ - T)
  have hleft : a - (t₀ - T) < 0 := by linarith
  have hright : T < b - (t₀ - T) := by linarith
  have h0 : (0 : ℝ) ∈
      (RealTimeInterval.closedOpen (a - (t₀ - T)) (b - (t₀ - T))
        (sub_lt_sub_right hab (t₀ - T))).carrier := ⟨hleft.le, hT.trans hright⟩
  have hmetric : F.base.metric 0 = S.base.metric (t₀ - T) := by
    change S.base.metric (0 + (t₀ - T)) = _
    rw [zero_add]
  have hnorm (k : ℕ) (σ : ℝ) (y : M) :
      nablaKRm04NormSqIntrinsic (I := I) F k σ y =
        nablaKRm04NormSqIntrinsic (I := I) S k (σ + (t₀ - T)) y := by
    dsimp only [F]
    rw [nablaKRm04NormSqIntrinsic_timeShiftSolution]
    simp only [nablaKRm04NormSqIntrinsic, nablaKRm_eq_iterCov, SolutionOn.timeRestrict, Sco]
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hR : r * Real.sqrt K / Real.sqrt K = r := by field_simp
  have hR2 : r * Real.sqrt K / (2 * Real.sqrt K) = r / 2 := by field_simp
  have hball' : IsCompact {y : M | riemannianEDistOf (I := I) (F.base.metric 0) p y ≤
      ENNReal.ofReal (r * Real.sqrt K / Real.sqrt K)} := by
    rw [hR, hmetric]
    exact hball
  have hcurv' : ∀ σ ∈ Icc (0 : ℝ) T, ∀ y : M,
      riemannianEDistOf (I := I) (F.base.metric 0) p y ≤
        ENNReal.ofReal (r * Real.sqrt K / Real.sqrt K) →
      nablaKRm04NormSqIntrinsic (I := I) F 0 σ y ≤ K ^ 2 := by
    intro σ hσ y hy
    rw [hR, hmetric] at hy
    rw [hnorm, ← curvatureNorm_sq_solution]
    have h1 := hcurv (σ + (t₀ - T)) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y hy
    have h2 : 0 ≤ curvatureNorm (S.base.metric (σ + (t₀ - T))) y := Real.sqrt_nonneg _
    exact pow_le_pow_left₀ h2 h1 2
  have hτ : s - (t₀ - T) ∈ Ioc (0 : ℝ) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hh := (shi_local_all_orders_curvature_scale_of_solution_uniform (I := I) F hF p
    hleft hK hT hright (by positivity) h0 hball' hcurv' m _ hτ x
      (by rw [hR2, hmetric]; exact hx)).2
  rw [hnorm, show s - (t₀ - T) + (t₀ - T) = s by ring] at hh
  refine hh.trans ?_
  unfold localInteriorShiConst
  apply div_le_div_of_nonneg_left
    (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK.le) (by positivity)
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith [hs.1])) m

end RicciFlow.Geometry.Flow.LocalInteriorShi
